"""dnarender.py - the word-DNA pictures (v2.3), drawn with Pillow from a DNA summary (dna.py). One theme: the dark
background of Discord. Everything at 2x (layout in base units, drawn through a scaling proxy), DejaVu Sans from
bot/fonts/ (the same file everywhere, so the bytes do not depend on the machine's fonts). Deterministic: the same
summary and arguments give the same PNG bytes (no time, no randomness, no metadata, fixed zlib level) with the same
Pillow and zlib (the Docker image pins both).

  strip_png(S, above=None)      4160 x 820   two bands, thin tracks, seams, the histogram (1 .. 5, 6+)
  waste_png(S)                  4160 x ...   the waste map: levels x position, on the strip's x axis
  hist_png(S)                   1600 x 880   the histogram alone (not posted)
  diff_png(C, P)                4160 x 600   child and parent strips on one log scale + the exact ledger deltas
  weave_png(S, panels, width)   ...          one cell per letter: the start, the busiest window and a seam
  rings_png(S, steps_path)      3200 x 1880  n <= 10: pieces of every level as rings + chords between 1-cycle blocks
  tree_png(dot_text)                         the lineage tree through graphviz `dot` (lineage.py writes the DOT text)

every colour is explained by a drawn legend or colour bar in the picture, never by colour names in text.

Ported from the prototype of the word DNA pictures (v2, Nov 2026).
"""
import bisect
import colorsys
import io
import math
import os
import struct
import subprocess

PICTURES_VERSION = 4               # the weave in three windows at n^2, drawn legends, labels without overlap
HERE = os.path.dirname(os.path.abspath(__file__))
FONT_DIR = os.path.join(HERE, "fonts")
SC = 2
SEP = "   "
T = dict(bg=(30, 31, 34), fg=(242, 243, 245), muted=(181, 186, 193), grid=(63, 65, 71), track=(43, 45, 49),
         neutral=(70, 72, 78))
VIRIDIS = [(68, 1, 84), (71, 45, 123), (59, 82, 139), (44, 114, 142), (33, 145, 140), (40, 174, 128), (94, 201, 98),
           (173, 220, 48), (253, 231, 37)]
BLUE, ORANGE = (37, 99, 235), (234, 120, 20)
HOW_TO_READ = ("Band 1: letters in weight-4 links and joins per million windows (log). Band 2: extra letters per 1,000 "
               "steps. Thin tracks: weight-4 steps, joins and repeats, coloured by rank. White lines: units of at least "
               "1 % of the word. Left is the start of the word.")
_fonts = {}


def F(size, bold=False):
    from PIL import ImageFont
    k = (int(round(size * SC)), bold)
    if k not in _fonts:
        _fonts[k] = ImageFont.truetype(os.path.join(FONT_DIR, "DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf"), k[0])
    return _fonts[k]


def lerp(a, b, t):
    return tuple(int(round(x + (y - x) * t)) for x, y in zip(a, b))


def cmap(t):
    t = min(1.0, max(0.0, t))
    x = t * (len(VIRIDIS) - 1)
    i = min(len(VIRIDIS) - 2, int(x))
    return lerp(VIRIDIS[i], VIRIDIS[i + 1], x - i)


def fmt(x):
    return "{:,}".format(int(x))


def compact(x):
    x = float(x)
    for d, s in ((1e12, " T"), (1e9, " G"), (1e6, " M"), (1e3, " k")):
        if x >= d:
            return ("%.3g" % (x / d)) + s
    return "%d" % x


def resample(vals, npx):
    """area-weighted resampling of per-bin sums to npx pixel columns (sums, not means)."""
    nb = len(vals)
    out = [0.0] * npx
    if not nb:
        return out
    for p in range(npx):
        a, b = p * nb / npx, (p + 1) * nb / npx
        i = int(a)
        s = 0.0
        while i < b and i < nb:
            lo, hi = max(a, i), min(b, i + 1)
            s += vals[i] * (hi - lo)
            i += 1
        out[p] = s
    return out


def pct(v, q):
    s = sorted(v)
    if not s:
        return 0.0
    return s[min(len(s) - 1, max(0, int(round(q * (len(s) - 1)))))]


def png_bytes(img):
    buf = io.BytesIO()
    img.save(buf, format="PNG", optimize=False, compress_level=9)
    return buf.getvalue()


class D2:
    """ImageDraw with coordinates in base units (x SC)."""

    def __init__(self, img):
        from PIL import ImageDraw
        self.d = ImageDraw.Draw(img)

    @staticmethod
    def _xy(xy):
        if xy and isinstance(xy[0], (tuple, list)):
            return [(x * SC, y * SC) for x, y in xy]
        return [v * SC for v in xy]

    def line(self, xy, fill, width=1):
        self.d.line(self._xy(xy), fill=fill, width=width * SC)

    def rectangle(self, xy, fill):
        x0, y0, x1, y1 = xy
        self.d.rectangle([x0 * SC, y0 * SC, x1 * SC + SC - 1, y1 * SC + SC - 1], fill=fill)

    def text(self, xy, s, font, fill, anchor=None):
        self.d.text((xy[0] * SC, xy[1] * SC), s, font=font, fill=fill, anchor=anchor)

    def textlength(self, s, font):
        return self.d.textlength(s, font=font) / SC

    def col(self, xp, y0, y1, fill):
        """one physical pixel column at physical x = xp, from base y0 to y1 inclusive"""
        self.d.line([(xp, y0 * SC), (xp, y1 * SC + SC - 1)], fill=fill)


def canvas(w, h):
    from PIL import Image
    img = Image.new("RGB", (w * SC, h * SC), T["bg"])
    return img, D2(img)


def title_text(S):
    parts = ([S["id"]] if S.get("id") else []) + ["n = %d" % S["n"], fmt(S["length"])]
    return SEP.join(parts)


def quantile_colours(v, ramp):
    """per-track quantile map: a value -> its rank among the positive values -> ramp; zero -> the track colour"""
    pos = sorted(x for x in v if x > 0)
    if not pos:
        return [T["track"]] * len(v)
    out = []
    for x in v:
        if x <= 0:
            out.append(T["track"])
        else:
            q = bisect.bisect_left(pos, x) / max(1, len(pos) - 1)
            out.append(ramp(0.12 + 0.88 * q))
    return out


def grey_ramp():
    lo = lerp(T["track"], T["fg"], 0.18)
    return lambda t: lerp(lo, T["fg"], t)


def steps6(S):
    """steps by weight as 1, 2, 3, 4, 5, 6+."""
    w = list(S["steps_by_weight"]) + [0] * 6
    return [w[0], w[1], w[2], w[3], w[4], sum(w[5:])]


def hist_panel(d, S, x0, y0, w, h, fs=20):
    labs = ["1", "2", "3", "4", "5", "6+"]
    vals = steps6(S)
    top = math.log10(max(vals) + 1) or 1.0
    rowh = h / len(labs)
    lw = d.textlength("6+", font=F(fs, True)) + 10
    cw = d.textlength("88.8 G", font=F(fs)) + 8
    bw = w - lw - cw
    cols = [cmap(0.10), cmap(0.28), cmap(0.46), cmap(0.64), cmap(0.82), cmap(1.0)]
    for i, (lab, v) in enumerate(zip(labs, vals)):
        y = y0 + i * rowh
        d.text((x0, y + rowh / 2), lab, font=F(fs, True), fill=T["fg"], anchor="lm")
        L = bw * (math.log10(v + 1) / top) if v else 0
        d.rectangle([x0 + lw, y + rowh * 0.18, x0 + lw + bw, y + rowh * 0.82], fill=T["track"])
        if L > 0:
            d.rectangle([x0 + lw, y + rowh * 0.18, x0 + lw + max(2, L), y + rowh * 0.82], fill=cols[i])
        d.text((x0 + lw + bw + 6, y + rowh / 2), compact(v), font=F(fs), fill=T["fg"], anchor="lm")


def heavy_per_px(S, K):
    """letters spent in weight-4 links and joins (w - 3 per join) per million windows, resampled to K columns"""
    hv = [b[3] + (b[5] - 3 * b[4]) for b in S["bins"]]
    st = [sum(b[:5]) for b in S["bins"]]
    H, W = resample(hv, K), resample(st, K)
    return [1e6 * h / w if w else 0.0 for h, w in zip(H, W)]


def seams_of(S):
    L = S["length"]
    big = [u for u in (S.get("units") or {}).get("biggest") or [] if u["span"] >= 0.01 * L]
    return sorted({u["start"] for u in big} | {u["start"] + u["span"] for u in big})


# the strip and the waste map share this x axis (one axis, 3,200 pixel columns)
SW, X0, PW = 2080, 20, 1600
SEAM = (255, 79, 216)               # magenta: outside viridis and the grey ramp
SEAM_LABEL = "borders of the word's big building blocks (rings, walks; each at least 1 % of the word)"
FLAT = 0.01                         # a band whose p2..p98 range is under 1 % of its mean is drawn in one colour


def draw_seams(d, S, y0, y1):
    L = S["length"]
    for s in seams_of(S):
        x = X0 + PW * s / L
        if X0 < x < X0 + PW - 1:
            d.line([(x, y0), (x, y1)], fill=SEAM, width=1)


def seam_legend(d, x, y):
    """a drawn sample of a seam line and what it marks (no colour names in text)."""
    d.line([(x, y - 8), (x, y + 8)], fill=SEAM, width=1)
    d.line([(x + 5, y - 8), (x + 5, y + 8)], fill=SEAM, width=1)
    d.text((x + 14, y), SEAM_LABEL, font=F(16), fill=T["muted"], anchor="lm")


def note_and_seams(d, x, y, text):
    d.text((x, y), text, font=F(16), fill=T["muted"], anchor="lm")
    seam_legend(d, x + d.textlength(text, font=F(16)) + 28, y)


def ramp_legend(d, x, y, lo_text, hi_text, flat=None):
    """a small viridis ramp with its two ends, or one colour with the words 'almost constant'."""
    f = F(17)
    d.text((x, y), lo_text, font=f, fill=T["muted"], anchor="lm")
    sx = x + d.textlength(lo_text, font=f) + 8
    if flat is not None:
        d.rectangle([sx, y - 7, sx + 30, y + 7], fill=flat)
        d.text((sx + 38, y), hi_text, font=f, fill=T["muted"], anchor="lm")
        return
    for i in range(90 * SC):
        d.d.line([(sx * SC + i, (y - 7) * SC), (sx * SC + i, (y + 7) * SC)], fill=cmap(i / (90 * SC - 1)))
    d.text((sx + 98, y), hi_text, font=f, fill=T["muted"], anchor="lm")


def strip_png(S, above=None):
    """the DNA strip of one word (4160 x 820): band 1, letters in weight-4 links and joins per million windows (log);
    band 2, extra letters per 1,000 steps (p2..p98; one colour when that range is under 1 % of the mean); thin tracks
    (weight 4, joins, repeats) by rank; magenta seams; the histogram of steps by weight (1 .. 5, 6+).
    above: letters above the best lower bound (the title's right side)."""
    W, H = SW, 410
    NP = PW * SC
    bins = S["bins"]
    letters = [b[0] + 2 * b[1] + 3 * b[2] + 4 * b[3] + b[5] for b in bins]
    steps = [sum(b[:5]) for b in bins]
    Lp, Sp = resample(letters, NP), resample(steps, NP)
    ex = [1000 * (l / s - 1) if s else 0.0 for l, s in zip(Lp, Sp)]
    elo, ehi = pct(ex, 0.02), pct(ex, 0.98)
    mean = sum(ex) / len(ex) if ex else 0.0
    flat = (ehi - elo) <= FLAT * max(abs(mean), 1e-9)
    if ehi - elo < 1e-9:
        ehi = elo + 1e-9
    hv = heavy_per_px(S, NP)
    hpos = [x for x in hv if x > 0]
    hhi = (math.log10(1 + pct(hpos, 0.99)) if hpos else 1.0) or 1.0
    tracks = [("weight 4", resample([b[3] for b in bins], NP)), ("joins", resample([b[4] for b in bins], NP))]
    if S.get("has_new"):
        tracks.append(("repeats", resample([sum(b[:5]) - b[6] for b in bins], NP)))
    img, d = canvas(W, H)
    d.text((20, 12), title_text(S), font=F(34, True), fill=T["fg"])
    if above is not None:
        extra = "+%s above the lower bound" % fmt(above)
        w = d.textlength(extra, font=F(23))
        d.text((W - 20 - w, 21), extra, font=F(23), fill=T["muted"])
    flat_col = cmap(0.5)
    bands = [("links + joins", "per M windows", [T["track"] if x <= 0 else cmap(math.log10(1 + x) / hhi) for x in hv]),
             ("extra letters", "per 1,000 steps", [flat_col] * NP if flat else [cmap((x - elo) / (ehi - elo)) for x in ex])]
    y = 64
    ytop = y
    for l1, l2, cols in bands:
        bh = 72
        for p in range(NP):
            d.col(X0 * SC + p, y, y + bh - 1, cols[p])
        d.text((X0 + PW + 10, y + bh / 2 - 13), l1, font=F(19), fill=T["fg"], anchor="lm")
        d.text((X0 + PW + 10, y + bh / 2 + 13), l2, font=F(17), fill=T["muted"], anchor="lm")
        y += bh + 8
    y += 2
    for name, v in tracks:
        cols = quantile_colours(v, cmap if name == "repeats" else grey_ramp())
        for p in range(NP):
            d.col(X0 * SC + p, y, y + 19, cols[p])
        d.text((X0 + PW + 10, y + 10), name, font=F(18), fill=T["muted"], anchor="lm")
        y += 25
    if not S.get("has_new"):                       # n >= 14: the first-occurrence table is not built (12.5 GB)
        d.text((X0, y + 10), "repeats: not computed for n = %d" % S["n"], font=F(16), fill=T["muted"], anchor="lm")
        d.text((X0 + PW + 10, y + 10), "repeats", font=F(18), fill=T["muted"], anchor="lm")
        y += 25
    draw_seams(d, S, ytop - 3, y - 4)
    note_and_seams(d, X0, y + 14, "thin tracks: shade by rank within the track")
    ly1, ly2 = H - 46, H - 18
    d.text((X0, ly1), "start", font=F(17), fill=T["muted"], anchor="lm")
    e = d.textlength("end", font=F(17))
    d.text((X0 + PW - e, ly1), "end", font=F(17), fill=T["muted"], anchor="lm")
    ramp_legend(d, X0 + 80, ly1, "links + joins per M windows (log scale): 0", compact(10 ** hhi - 1))
    if flat:
        ramp_legend(d, X0 + 80, ly2, "extra letters per 1,000 steps:", "almost constant, %.2f to %.2f" % (elo, ehi),
                    flat=flat_col)
    else:
        ramp_legend(d, X0 + 80, ly2, "extra letters per 1,000 steps: %.1f" % elo, "%.1f" % ehi)
    hx = X0 + PW + 200
    hist_panel(d, S, hx, 64, W - 20 - hx, 250, fs=18)
    d.text((hx, 330), "steps by weight", font=F(16), fill=T["muted"], anchor="lm")
    return png_bytes(img)


def waste_png(S):
    """the waste map, on the strip's x axis: one row per level k = 1 (top) .. n-1, colour = extra letters
    per step of the level-k pieces in that stretch (steps heavier than k cut the pieces), by rank within the word
    (quantiles over every cell of levels >= 2) so that variation shows; the legend gives the absolute values."""
    m = S.get("waste_map") or {}
    levels = m.get("levels") or []
    n = S["n"]
    rowh = max(10, min(28, 320 // max(1, len(levels))))
    gap = 2 if rowh >= 14 else 1                     # a thin margin between the level rows
    H = 64 + rowh * len(levels) + 30 + 92
    img, d = canvas(SW, H)
    d.text((20, 12), "%s   waste map" % title_text(S), font=F(34, True), fill=T["fg"])
    cells = sorted(v for row in levels[1:] for v in row if v is not None)
    NP = PW * SC
    ncol = m.get("cols") or 1

    def colour(v):
        if v is None:
            return T["track"]
        if not cells or cells[-1] - cells[0] < 1e-12:
            return cmap(0.0)
        q = bisect.bisect_left(cells, v) / max(1, len(cells) - 1)
        return cmap(q)
    y = 64
    for k, row in enumerate(levels, start=1):
        cols = [colour(v) for v in row]
        for p in range(NP):
            c = cols[min(len(cols) - 1, int(p * ncol / NP))] if cols else T["track"]
            d.d.line([(X0 * SC + p, y * SC), (X0 * SC + p, (y + rowh - gap) * SC - 1)], fill=c)
        d.text((X0 + PW + 10, y + (rowh - gap) / 2), "level %d" % k, font=F(min(17, rowh - gap)), fill=T["muted"],
               anchor="lm")
        y += rowh
    draw_seams(d, S, 61, y + 2)
    d.text((X0, y + 14), "start", font=F(17), fill=T["muted"], anchor="lm")     # as on the strip
    d.text((X0 + PW, y + 14), "end", font=F(17), fill=T["muted"], anchor="rm")
    ly = y + 30 + 26
    if cells:
        lo, med, hi = cells[0], cells[len(cells) // 2], cells[-1]
        ramp_legend(d, X0, ly, "extra letters per step, by rank in this word: %.3g" % lo,
                    "%.3g (median %.3g)" % (hi, med))
    note_and_seams(d, X0, ly + 28, "row k: the pieces of level k (steps heavier than k cut them), level 1 at the top")
    d.text((X0 + PW + 10, ly), "n = %d" % n, font=F(17), fill=T["muted"], anchor="lm")
    return png_bytes(img)


def hist_png(S):
    img, d = canvas(800, 440)
    d.text((24, 16), "%s steps by weight" % (S.get("id") or "n = %d" % S["n"]), font=F(30, True), fill=T["fg"])
    d.text((24, 56), "n = %d, log scale" % S["n"], font=F(22), fill=T["muted"])
    hist_panel(d, S, 24, 100, 752, 320, fs=26)
    return png_bytes(img)


def ledger_parts(C, P):
    """where the letters of the length difference went, in plain words: repeated windows, weight-4 links,
    joins, and the rest as "other" (the trail-end term, and anything a summary of another version counts differently;
    the picture is never dropped because the parts do not add up). The parts sum to the difference."""
    lc, lp = C["ledger"], P["ledger"]
    tot = int(C["length"]) - int(P["length"])
    parts = [("repeated windows", lc["R"] - lp["R"]), ("weight-4 links", lc["c4"] - lp["c4"]),
             ("joins", lc["J"] - lp["J"])]
    rest = tot - sum(v for _, v in parts)
    return parts + ([("other", rest)] if rest else [])


def diff_png(C, P):
    """child vs parent: both strips (letters in weight-4 links and joins per million windows, one log scale, the
    strip's x axis) and where the letters went (ledger_parts: they add up to the length difference; same n only)."""
    W, H = SW, 300
    K = PW
    NP = K * SC
    hc, hp = heavy_per_px(C, NP), heavy_per_px(P, NP)
    allv = [x for x in hc + hp if x > 0]
    hi = (math.log10(1 + pct(allv, 0.99)) if allv else 1.0) or 1.0
    tot = C["length"] - P["length"]
    parts = ledger_parts(C, P)
    img, d = canvas(W, H)
    name = lambda S: S.get("id") or "n = %d word" % S["n"]
    d.text((20, 12), "%s vs %s" % (name(C), name(P)), font=F(34, True), fill=T["fg"])
    s = "%s%s letter%s" % ("−" if tot < 0 else "+", fmt(abs(tot)), "" if abs(tot) == 1 else "s")
    w = d.textlength(s, font=F(28, True))
    d.text((W - 20 - w, 16), s, font=F(28, True), fill=BLUE if tot < 0 else ORANGE)
    for row, (S, h) in enumerate(((C, hc), (P, hp))):
        y = 64 + row * 52
        for p in range(NP):
            d.col(X0 * SC + p, y, y + 44, T["track"] if h[p] <= 0 else cmap(math.log10(1 + h[p]) / hi))
        draw_seams(d, S, y - 3, y + 47)
        d.text((X0 + K + 10, y + 22), name(S) + (" child" if row == 0 else " parent"), font=F(19), fill=T["fg"],
               anchor="lm")
    gy = 184
    d.text((X0, gy), "where the letters went (the parts add up to the length difference)", font=F(18),
           fill=T["muted"], anchor="lm")
    mx = max(abs(v) for _, v in parts) or 1
    colw = (W - 20 - X0) / 4
    for i, (nm, v) in enumerate(parts):
        cx = X0 + i * colw
        col = BLUE if v < 0 else (ORANGE if v > 0 else T["muted"])
        d.text((cx, gy + 31), ("−" if v < 0 else "+") + fmt(abs(v)), font=F(25, True), fill=col, anchor="lm")
        d.text((cx, gy + 59), nm, font=F(18), fill=T["muted"], anchor="lm")
        d.rectangle([cx, gy + 75, cx + (colw - 30) * abs(v) / mx, gy + 82], fill=col)
    note_and_seams(d, X0, H - 12, "strips: letters in weight-4 links and joins per million windows (log scale)")
    return png_bytes(img)


WEAVE_MAX_W = 5000                  # /dna width: at most 5,000 letters a row
BLOCK_DOT = (40, 168, 110)          # the chords: one dot per block of 1-cycles (in the legend)
TAIL = (110, 118, 130)              # superperm-studio's colour of a letter no step added (lib/colors.ts TAIL_RGB)


def weave_width_range(n=None):
    """the widths /dna width: accepts (letters a row)."""
    return 2, WEAVE_MAX_W


def weight_rgb(w, n, dim=False):
    """superperm-studio's step-weight ramp (lib/colors.ts weightRgb): weight 1 blue to weight n red; 0 = TAIL.
    dim (the weave): weights 1 and 2 in dark tones near the background, so that 3 and more stand out."""
    if w <= 0:
        return TAIL
    t = min(1.0, (w - 1) / max(1, n - 1))
    c = hsl(200 - 200 * t, 0.75, 0.52 - 0.04 * t)
    return lerp(T["bg"], c, 0.3) if dim and w <= 2 else c


def wrap_lines(d, text, font, width):
    """text broken into lines of at most `width` pixels (ImageDraw d)."""
    lines, cur = [], ""
    for w in text.split(" "):
        t = (cur + " " + w) if cur else w
        if cur and d.textlength(t, font=font) > width:
            lines.append(cur)
            cur = w
        else:
            cur = t
    if cur:
        lines.append(cur)
    return lines


WIN_ROWS = 56                       # rows of each window of the weave
WIN_TEXT = {"start": "the word's first letters", "busiest": "the most letters of steps of weight 4 or more",
            "seam": "around a border between two big building blocks",
            "second busiest": "the next most letters of steps of weight 4 or more", "at": "the letter asked for"}


def weave_png(S, panels, width=None, rows=WIN_ROWS):
    """the weave (superperm-studio's Wrap view): windows of the word (panels: [(label, first letter, step
    weights from there)]: the start, the busiest window, a seam) in rows of `width` letters (default n^2, the 2-cycle
    period: steps of weight 3 line up), one cell per letter coloured by the weight of the step that added it, weights
    1 and 2 dimmed (0: no step, the tail colour). Round 5: side by side, `rows` rows each, only while the cells stay
    5 px or more within ~1,400 px (n = 9); otherwise one below the other, full width, cells of 4 to 10 px, 24 to 40
    rows each so that the picture is at most ~1,600 px wide and between 1:1 and 3:4. Never clipped: the canvas is as
    wide as its title and captions and the text is wrapped inside. The legend is drawn inside."""
    from PIL import Image, ImageDraw
    if isinstance(panels, (bytes, bytearray)):
        panels = [("start", 0, panels)]
    n, L = int(S["n"]), int(S["length"])
    default = n * n
    W = int(width) if width else default
    if not 2 <= W <= WEAVE_MAX_W:
        raise ValueError("width %d is outside 2 .. %d" % (W, WEAVE_MAX_W))
    panels = [(label, int(a), data) for label, a, data in panels if min(len(data), L - int(a)) >= 1]
    if not panels:
        raise ValueError("no letters")
    m = len(panels)
    probe = ImageDraw.Draw(Image.new("RGB", (8, 8)))
    fl, fc, ft, fh = F(16, True), F(14), F(14), F(20, True)
    title = "%s   weave" % title_text(S)
    c_across = min(6, (1400 - 40 - 40 * (m - 1)) // (m * W))
    across = m > 1 and c_across >= 5
    if across:                                       # the n = 9 look: three windows side by side
        cell, nrows = c_across, int(rows)
    else:                                            # one below the other, full width
        cell = max(1, min(10, 1560 // W))
        nrows = None
    gap = 1 if cell >= 4 else 0
    caps = [["letters %s" % fmt(a + 1), "to %s" % fmt(a + min(len(d), L - a))] if across else
            ["letters %s to %s" % (fmt(a + 1), fmt(a + min(len(d), L - a)))] for _, a, d in panels]
    capw = max(probe.textlength(c, font=fc) for cs in caps for c in cs)
    labw = max(probe.textlength(lab, font=fl) for lab, _, _ in panels)
    colw = int(max(W * cell, capw, labw))
    content = colw * m + 40 * (m - 1) if across else colw
    Wd = int(max(content + 40, probe.textlength(title, font=fh) + 40, 900))
    kinds = [lab for lab, _, _ in panels if lab in WIN_TEXT]
    text = ("One cell per letter, read row by row; its colour is the weight of the step that added it (1 and 2 "
            "dimmed). %s. " % ("Width n² = %s: steps of weight 3 line up" % fmt(W) if W == default else
                                "Rows of %s letters" % fmt(W)) +
            "; ".join("%s: %s" % (k, WIN_TEXT[k]) for k in kinds) + ".")
    intro = wrap_lines(probe, text, ft, Wd - 40)
    items = [(weight_rgb(w, n, True), str(w)) for w in range(1, n + 1)] + [(TAIL, "no step (the first window, the end)")]
    rows_l, cur, x = [], [], 20
    for col, lab in items:
        iw = 30 + 10 + probe.textlength(lab, font=ft) + 26
        if cur and x + iw > Wd - 20:
            rows_l.append(cur)
            cur, x = [], 20
        cur.append((x, col, lab))
        x += iw
    rows_l.append(cur)
    head = 30 + 30 * len(caps[0]) + 10              # the label and the caption lines above a window
    top = 60 + 30 * len(intro) + 14
    legend_h = 20 + 34 + 40 * len(rows_l) + 10
    if nrows is None:                                # stacked: 24 .. 40 rows, the picture near 4:5 (1:1 .. 3:4)
        spare = 1.25 * Wd - top - legend_h - m * head - 30 * (m - 1)
        nrows = max(24, min(40, int(spare // (m * cell))))
    pal = [TAIL] + [weight_rgb(w, n, True) for w in range(1, 255)] + [T["bg"]]
    bodies = []
    for (label, a, data), cap in zip(panels, caps):
        X = min(len(data), W * nrows, L - a)
        R = -(-X // W)
        if not across:                               # the caption names the letters shown
            cap = ["letters %s to %s" % (fmt(a + 1), fmt(a + X))]
        else:
            cap = ["letters %s" % fmt(a + 1), "to %s" % fmt(a + X)]
        body = Image.frombytes("P", (W, R), bytes(data[:X]) + bytes([255]) * (R * W - X))
        body.putpalette([c for rgb in pal for c in rgb])
        body = body.resize((W * cell, R * cell), Image.NEAREST).convert("RGB")
        if gap:
            bd = ImageDraw.Draw(body)
            for x in range(cell - 1, W * cell, cell):
                bd.line([(x, 0), (x, R * cell - 1)], fill=T["bg"])
            for y in range(cell - 1, R * cell, cell):
                bd.line([(0, y), (W * cell - 1, y)], fill=T["bg"])
        bodies.append((label, cap, body))
    if across:
        bh = head + max(b[2].size[1] for b in bodies)
    else:
        bh = sum(head + b[2].size[1] for b in bodies) + 30 * (m - 1)
    H = top + bh + legend_h
    img = Image.new("RGB", (Wd, H), T["bg"])
    d = ImageDraw.Draw(img)
    d.text((20, 12), title, font=fh, fill=T["fg"])
    for i, line in enumerate(intro):
        d.text((20, 60 + 30 * i), line, font=ft, fill=T["muted"])
    x, y = 20, top
    for label, cap, body in bodies:
        d.text((x, y), label, font=fl, fill=T["fg"])
        for i, c in enumerate(cap):
            d.text((x, y + 30 + 30 * i), c, font=fc, fill=T["muted"])
        img.paste(body, (x, y + head))
        if across:
            x += colw + 40
        else:
            y += head + body.size[1] + 30
    y = top + bh + 20
    d.text((20, y), "step weight", font=ft, fill=T["muted"])
    y += 34
    for row in rows_l:
        for x, col, lab in row:
            d.rectangle([x, y, x + 30, y + 30], fill=col)
            d.text((x + 40, y + 15), lab, font=ft, fill=T["muted"], anchor="lm")
        y += 40
    return png_bytes(img)


def read_steps(path):
    with open(path, "rb") as f:
        data = f.read()
    w, cyc = [], []
    for i in range(0, len(data), 7):
        w.append(data[i])
        cyc.append(struct.unpack_from("<I", data, i + 2)[0])
    return w, cyc


def hsl(h, s, l):
    r, g, b = colorsys.hls_to_rgb(h / 360.0, l, s)
    return (int(round(r * 255)), int(round(g * 255)), int(round(b * 255)))


def level_ranges(levels):
    """[1, 3, 4, 5, 8] -> '1, 3–5, 8'."""
    out, run = [], []
    for k in sorted(levels):
        if run and k == run[-1] + 1:
            run.append(k)
            continue
        if run:
            out.append(str(run[0]) if len(run) == 1 else "%d–%d" % (run[0], run[-1]))
        run = [k]
    if run:
        out.append(str(run[0]) if len(run) == 1 else "%d–%d" % (run[0], run[-1]))
    return ", ".join(out)


def rings_png(S, steps_path):
    """n <= 10 (decoration): left, the pieces of every level k (cut at steps heavier than k) as rings,
    outermost k = 1, angle = window index, colour = waste of the piece; right, chords between blocks of 1-cycles
    (weight 2, 3, 4+; drawn swatches). Start at the top (12 o'clock) with the direction of reading, end
    just before it, 25 / 50 / 75 % marks on both circles (on the chords' circle: where the word is at that point), a
    colour bar for the waste. 3200 x 1880."""
    from PIL import Image, ImageDraw
    n = S["n"]
    w, cyc = read_steps(steps_path)
    w[0] = n
    cnt = len(w)
    SS, sc = 2, SC
    size = 800 * SS * sc
    shown = n - 1

    def ang(i):
        return -math.pi / 2 + 2 * math.pi * i / cnt

    def ring_layer():
        img = Image.new("RGB", (size, size), T["bg"])
        d = ImageDraw.Draw(img)
        c = size / 2
        R = size / 2 - 8 * SS
        dr = R / (shown + 0.6)
        minarc = 0.5 / R * SS
        arcs = {}                                     # level -> [(a, b, waste per step, one piece)]
        for level in range(1, shown + 1):
            starts = [0] + [j for j in range(1, cnt) if w[j] > level] + [cnt]
            p, out = 0, []
            while p < len(starts) - 1:
                q = p + 1
                while q < len(starts) - 1 and ang(starts[q + 1]) - ang(starts[p]) < minarc:
                    q += 1
                a, b = starts[p], starts[q]
                out.append((a, b, sum(w[j] - 1 for j in range(a + 1, b)) / max(1, b - a), q == p + 1))
                p = q
            arcs[level] = out
        vals = [v for lv in arcs for _, _, v, _ in arcs[lv]]
        lo, hi = min(vals), max(vals)
        rng = hi - lo
        flat = [lv for lv in range(1, shown + 1) if arcs[lv] and          # spread under 1 % of the word's range
                max(v for _, _, v, _ in arcs[lv]) - min(v for _, _, v, _ in arcs[lv]) < 0.01 * rng] if rng > 0 else \
            list(range(1, shown + 1))
        for level in range(1, shown + 1):            # the true waste, linear over this word's range
            outer = R - (level - 1) * dr
            inner = outer - 0.92 * dr
            for a, b, v, one in arcs[level]:
                x = (v - lo) / rng if rng > 0 else 0.0
                col = hsl(120 - 120 * x, 0.70, 0.48)
                t0, t1 = ang(a), ang(b)
                k = max(2, int((t1 - t0) * outer / (3 * SS)) + 1)
                pts = [(c + outer * math.cos(t0 + (t1 - t0) * i / k), c + outer * math.sin(t0 + (t1 - t0) * i / k))
                       for i in range(k + 1)]
                pts += [(c + inner * math.cos(t1 - (t1 - t0) * i / k), c + inner * math.sin(t1 - (t1 - t0) * i / k))
                        for i in range(k + 1)]
                d.polygon(pts, fill=col)
                if one and (t1 - t0) > 3 * minarc:
                    d.line(pts + [pts[0]], fill=T["bg"], width=1)
        return img, lo, hi, flat

    def chord_layer():
        tot = math.factorial(n - 1)
        bs = 1 if n <= 8 else math.ceil(tot / 2000)
        M = math.ceil(tot / bs)
        edges = {}
        for j in range(1, cnt):
            if cyc[j] == cyc[j - 1]:
                continue
            a, b = cyc[j - 1] // bs, cyc[j] // bs
            if a == b:
                continue
            e = edges.get((a, b))
            ww = min(4, w[j])
            if e:
                e[0] = max(e[0], ww)
                e[1] += 1
            else:
                edges[(a, b)] = [ww, 1]
        base = Image.new("RGBA", (size, size), T["bg"] + (255,))
        c = size / 2
        R = size / 2 - 12 * SS

        def pt(i):
            a = -math.pi / 2 + 2 * math.pi * i / M
            return (c + R * math.cos(a), c + R * math.sin(a))

        cols = {2: (40, 120, 230), 3: (240, 150, 20), 4: (225, 40, 40)}
        base_alpha = {2: 0.35, 3: 0.75, 4: 0.9}
        widths = {2: 1, 3: 2, 4: 3}
        for pas in (2, 3, 4):
            buckets = {}
            for (a, b), (ww, cn) in sorted(edges.items()):
                if ww != pas:
                    continue
                al = 1.0 if bs == 1 else min(1.0, 0.15 + math.log(cn) / 8)
                buckets.setdefault(round(al * 8) / 8, []).append((a, b))
            for al in sorted(buckets):
                lay = Image.new("RGBA", (size, size), (0, 0, 0, 0))
                d = ImageDraw.Draw(lay)
                rgba = cols[pas] + (int(255 * base_alpha[pas] * al),)
                for a, b in buckets[al]:
                    (x1, y1), (x2, y2) = pt(a), pt(b)
                    cx, cy = c + (x1 + x2 - 2 * c) * 0.15, c + (y1 + y2 - 2 * c) * 0.15
                    pts = [((1 - t) ** 2 * x1 + 2 * (1 - t) * t * cx + t * t * x2,
                            (1 - t) ** 2 * y1 + 2 * (1 - t) * t * cy + t * t * y2) for t in [i / 16 for i in range(17)]]
                    d.line(pts, fill=rgba, width=widths[pas] * SS * sc)
                base = Image.alpha_composite(base, lay)
        d = ImageDraw.Draw(base)
        r = (1 * SS if M > 1000 else 2 * SS) * sc
        for i in range(M):
            x, y = pt(i)
            d.ellipse([x - r, y - r, x + r, y + r], fill=BLOCK_DOT + (255,))
        return base.convert("RGB"), M, bs, cols, widths

    img = Image.new("RGB", (1600 * sc, 940 * sc), T["bg"])
    d = ImageDraw.Draw(img)
    P = lambda x, y: (x * sc, y * sc)
    d.text(P(20, 12), title_text(S), font=F(32), fill=T["fg"])
    rl, wlo, whi, flat = ring_layer()
    d.text(P(20, 62), "waste per piece (letters above 1 per step)", font=F(18), fill=T["fg"])   # the rings' colour bar
    for i in range(300 * sc):
        x = i / (300 * sc - 1)
        d.line([(20 * sc + i, 88 * sc), (20 * sc + i, 104 * sc)], fill=hsl(120 - 120 * x, 0.70, 0.48))
    d.text(P(20, 110), "%.3g" % wlo, font=F(16), fill=T["muted"], anchor="lt")
    d.text(P(320, 110), "%.3g" % whi, font=F(16), fill=T["muted"], anchor="rt")
    if flat:                                        # levels whose spread is under 1 % of the range
        d.text(P(20, 142), "almost constant (spread under 1 %% of the range): level%s %s" % (
            "" if len(flat) == 1 else "s", level_ranges(flat)), font=F(14), fill=T["muted"], anchor="lm")
    d.text(P(345, 96), "rings: the pieces of levels 1 (outside) to %d" % shown, font=F(18), fill=T["muted"], anchor="lm")
    ch, M, bs, ccols, cw = chord_layer()
    d.text(P(810, 62), "chords between %s blocks of %d 1-cycles" % (fmt(M), bs), font=F(18), fill=T["fg"])
    x = 810
    for k, lab in ((2, "weight 2"), (3, "weight 3"), (4, "weight 4+")):     # the chords' swatches
        d.line([P(x, 96), P(x + 40, 96)], fill=ccols[k], width=cw[k] * 2 * sc)
        d.text(P(x + 50, 96), lab, font=F(16), fill=T["muted"], anchor="lm")
        x += 50 + d.textlength(lab, font=F(16)) / sc + 36
    d.ellipse([P(816, 120), P(828, 132)], fill=BLOCK_DOT)       # what the green rim is
    d.text(P(840, 126), "one dot per block of 1-cycles (%s blocks, numbered clockwise from the top)" % fmt(M),
           font=F(15), fill=T["muted"], anchor="lm")
    d.text(P(810, 150), "angle = block number, not the position in the word; the % marks show where the word is at "
           "that point", font=F(13), fill=T["muted"], anchor="lm")
    D, CY = 620, 530                              # the circles: diameter, centre height (labels stay inside)
    RA = D / 2
    img.paste(rl.resize((D * sc, D * sc), Image.LANCZOS), P(410 - D // 2, CY - D // 2))
    img.paste(ch.resize((D * sc, D * sc), Image.LANCZOS), P(1190 - D // 2, CY - D // 2))
    f16 = F(16)
    boxes = []                                     # the labels placed so far (base units): never two on one another

    def box_of(x, y, lab, anchor):
        b = d.textbbox(P(x, y), lab, font=f16, anchor=anchor)
        return (b[0] / sc - 3, b[1] / sc - 3, b[2] / sc + 3, b[3] / sc + 3)

    def free(b):
        return 0 <= b[0] and b[2] <= 1600 and 162 <= b[1] and b[3] <= 940 and \
            all(b[2] <= o[0] or o[2] <= b[0] or b[3] <= o[1] or o[3] <= b[1] for o in boxes)

    def mark(cx, a, lab):
        """a tick at angle a (degrees, 0 = 3 o'clock) and its label: at the tick if free, else further out or along the
        rim, with a thin leader line from the tick to a moved label."""
        t = math.radians(a)
        d.line([P(cx + (RA + 2) * math.cos(t), CY + (RA + 2) * math.sin(t)),
                P(cx + (RA + 14) * math.cos(t), CY + (RA + 14) * math.sin(t))], fill=T["fg"], width=2 * sc)
        if not lab:
            return
        for k in range(60):
            r = RA + 22 + 18 * (k // 7)
            da = (0, 5, -5, 10, -10, 15, -15)[k % 7]
            u = math.radians(a + da)
            c, si = math.cos(u), math.sin(u)
            anchor = "lm" if c > 0.35 else "rm" if c < -0.35 else ("mb" if si < 0 else "mt")
            x, y = cx + r * c, CY + r * si
            b = box_of(x, y, lab, anchor)
            if free(b):
                break
        boxes.append(b)
        if k:                                      # moved: a thin line from the tick to the label
            d.line([P(cx + (RA + 14) * math.cos(t), CY + (RA + 14) * math.sin(t)),
                    P(cx + (r - 4) * c, CY + (r - 4) * si)], fill=T["muted"], width=1 * sc)
        d.text(P(x, y), lab, font=f16, fill=T["muted"], anchor=anchor)

    cx = 410                                       # the rings: angle = position in the word, start at 12 o'clock
    mark(cx, -90, None)
    for xx, lab, anchor in ((cx + 8, "start", "lb"), (cx - 8, "end", "rb")):
        d.text(P(xx, CY - RA - 18), lab, font=f16, fill=T["muted"], anchor=anchor)
        boxes.append(box_of(xx, CY - RA - 18, lab, anchor))
    ra = RA + 12
    arc = [P(cx + ra * math.cos(math.radians(a)), CY + ra * math.sin(math.radians(a))) for a in range(-84, -61, 2)]
    d.line(arc, fill=T["fg"], width=2 * sc)
    a = math.radians(-62)
    tx, ty, nx, ny = -math.sin(a), math.cos(a), math.cos(a), math.sin(a)
    hx, hy = cx + ra * nx, CY + ra * ny
    d.polygon([P(hx + 10 * tx, hy + 10 * ty), P(hx + 5 * nx, hy + 5 * ny), P(hx - 5 * nx, hy - 5 * ny)], fill=T["fg"])
    for f, lab in ((0.25, "25 %"), (0.5, "50 %"), (0.75, "75 %")):
        mark(cx, -90 + 360 * f, lab)
    for f, lab in ((0.0, "start"), (1.0, "end"), (0.25, "25 %"), (0.5, "50 %"), (0.75, "75 %")):
        j = min(cnt - 1, int(round(f * (cnt - 1))))   # the chords: angle = 1-cycle block; where the word is then
        mark(1190, -90 + 360 * (cyc[j] // bs) / M, lab)
    return png_bytes(img)


def stack_png(pngs, gap=24, centre=()):
    """pictures one below the other on the dark background, left-aligned (the tiers of a tree); the indexes in
    `centre` centred (the legend). -> PNG bytes."""
    from PIL import Image
    ims = [Image.open(io.BytesIO(b)).convert("RGB") for b in pngs]
    W = max(i.size[0] for i in ims)
    H = sum(i.size[1] for i in ims) + gap * (len(ims) - 1)
    out = Image.new("RGB", (W, H), T["bg"])
    y = 0
    for k, i in enumerate(ims):
        out.paste(i, ((W - i.size[0]) // 2 if k in centre else 0, y))
        y += i.size[1] + gap
    return png_bytes(out)


EDGE = (181, 186, 193)
GOLD = (245, 197, 24)
TREE_LEGEND = [("solid", "named in the child's note"), ("dashed", "fingerprint or pieces"), ("dotted", "inferred"),
               ("gap", "unknown"), ("box", "Hamiltonian: every permutation once")]


def tree_legend(width):
    """the trees' legend as a drawn panel, horizontal arrows in one row (more rows only when the picture is
    narrow), centred; placed under the picture, never between tiers. -> a PIL image."""
    from PIL import Image, ImageDraw
    f = F(10)
    probe = ImageDraw.Draw(Image.new("RGB", (8, 8)))
    items = [(k, lab, 70 + 12 + probe.textlength(lab, font=f) + 40) for k, lab in TREE_LEGEND]
    maxw = max(600, int(width) - 40)
    rows, cur, w = [], [], 0
    for it in items:
        if cur and w + it[2] > maxw:
            rows.append((cur, w))
            cur, w = [], 0
        cur.append(it)
        w += it[2]
    rows.append((cur, w))
    PW_ = int(max(w for _, w in rows)) + 40
    PH = 44 + 46 * len(rows) + 12
    img = Image.new("RGB", (PW_, PH), T["bg"])
    d = ImageDraw.Draw(img)
    d.rounded_rectangle([0, 0, PW_ - 1, PH - 1], radius=12, outline=T["grid"], width=2)
    d.text((PW_ // 2, 22), "how to read it", font=f, fill=T["muted"], anchor="mm")
    for r, (row, rw) in enumerate(rows):
        x, y = (PW_ - rw) / 2, 44 + 46 * r + 20
        for kind, lab, iw in row:
            if kind == "box":
                d.rounded_rectangle([x, y - 14, x + 70, y + 14], radius=8, fill=T["track"], outline=GOLD, width=2)
                d.rounded_rectangle([x + 4, y - 10, x + 66, y + 10], radius=4, outline=GOLD, width=2)
            else:
                on, off = {"solid": (70, 0), "dashed": (9, 6), "dotted": (2, 5), "gap": (2, 5)}[kind]
                xx = x
                while xx < x + 60:
                    d.line([(xx, y), (min(x + 60, xx + on), y)], fill=EDGE, width=2)
                    xx += on + off if off else 70
                d.polygon([(x + 70, y), (x + 60, y - 6), (x + 60, y + 6)], fill=EDGE)
                if kind == "gap":
                    d.text((x + 35, y - 6), "?", font=f, fill=EDGE, anchor="mb")
            d.text((x + 82, y), lab, font=f, fill=T["fg"], anchor="lm")
            x += iw
    return img


def with_legend(png):
    """a tree picture with its legend panel centred under it. -> PNG bytes."""
    from PIL import Image
    im = Image.open(io.BytesIO(png))
    leg = tree_legend(im.size[0])
    return stack_png([png, png_bytes(leg)], gap=20, centre=(1,))


def png_size(png):
    return struct.unpack(">II", png[16:24])


TIER_MAX_W = 3500                   # tiers only when one picture would be wider than this ...
TIER_MAX_ASPECT = 3.0               # ... or more than 3 times as wide as high


def downscale_png(png, max_w):
    """a picture at most max_w wide (LANCZOS), as PNG bytes; the same bytes when it is narrower."""
    from PIL import Image
    im = Image.open(io.BytesIO(png))
    if im.size[0] <= max_w:
        return png
    h = int(round(im.size[1] * max_w / im.size[0]))
    return png_bytes(im.convert("RGB").resize((max_w, h), Image.LANCZOS))


def lineage_pngs(cfg, n, mark=None):
    """-> (the collapsed tree, the full tree) as PNG bytes, each with its legend under it; (None, None) without graphviz
    or words. The collapsed tree is cut into tiers only when in one piece it would be wider than
    TIER_MAX_W pixels or more than TIER_MAX_ASPECT times as wide as high."""
    import lineage
    one = lineage.tier_dots(cfg, n, mark, tiers=0)
    full = lineage.dot_text(cfg, n, mark)
    if not one or not full:
        return None, None
    pic = tree_png(one[0])
    w, h = png_size(pic)
    if w > TIER_MAX_W or w > TIER_MAX_ASPECT * h:
        tiers = [tree_png(d) for d in lineage.tier_dots(cfg, n, mark)]
        pic = tiers[0] if len(tiers) == 1 else stack_png(tiers)
    return with_legend(pic), with_legend(tree_png(full))


DOT_VERSION_PIN = "2.43.0"        # `dot -V` of Debian bookworm's graphviz 2.42.2-7+deb12u1 (the image of 28 Nov 2026)
_dot_checked = []


def dot_version():
    """the version `dot -V` prints ("2.43.0"), or None without graphviz."""
    import re
    import shutil
    exe = shutil.which("dot")
    if exe is None:
        return None
    try:
        r = subprocess.run([exe, "-V"], capture_output=True, timeout=20)
    except (OSError, subprocess.TimeoutExpired):
        return None
    m = re.search(r"version (\S+)", (r.stderr or r.stdout).decode(errors="replace"))
    return m.group(1) if m else None


def tree_png(dot_text, timeout=60):
    """graphviz `dot -Tpng` of a lineage (lineage.dot_text). -> PNG bytes; RuntimeError if dot is missing or fails.
    The package is not pinned in the image: a dot other than DOT_VERSION_PIN is logged once (its pictures
    may differ from the golden ones)."""
    import shutil
    exe = shutil.which("dot")
    if exe is None:
        raise RuntimeError("graphviz dot is not installed")
    if not _dot_checked:
        _dot_checked.append(dot_version())
        if _dot_checked[0] != DOT_VERSION_PIN:
            import logging
            logging.getLogger("superperm").warning("dna: graphviz dot %s, the pictures were made with %s",
                                                   _dot_checked[0], DOT_VERSION_PIN)
    env = {"PATH": os.environ.get("PATH", ""), "SOURCE_DATE_EPOCH": "0"}
    r = subprocess.run([exe, "-Tpng", "-Gdpi=144"], input=dot_text.encode("utf-8"), capture_output=True,
                       timeout=timeout, env=env)
    if r.returncode != 0 or not r.stdout.startswith(b"\x89PNG"):
        raise RuntimeError("dot failed: %s" % r.stderr.decode(errors="replace")[-300:])
    return r.stdout
