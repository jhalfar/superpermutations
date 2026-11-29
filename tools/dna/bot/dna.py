"""dna.py - word DNA (v2.3): a summary of every checked word,
kept per SHA-256 in <data folder>/dna/, computed in the background when the check lanes are idle.

SUPERPERM_DNA=1 turns it on (default off: v2.1 behaves as before, nothing here runs). The parts:
  * the scan: gens/dnascan.c (registry "dnascan") reads the Detour token stream of a .detour file (no letters are written;
    n = 14: about 164 s on one thread, 0.09 GB) or the letters of any other word (a .txt / .txt.xz file, a SPRA word, a
    recipe of n <= 13 through its generator). --perm (first occurrences, (n-1)! x 2 bytes) up to SUPERPERM_DNA_PERM_MAX_N
    (default 13: 958 MB), --steps (the per-step file of the rings picture) for n <= 10.
  * the summary (summarise): steps by weight (1, 2, 3, 4, 5+), repeated windows, joins and their mean weight and cost J,
    longest runs, the ledger L = F3 + (n - 3) + R + c4 + T* + J (check 0), repeats per tenth (with --perm), units cut at
    joins, and 1,000 bins of the strip. JSON, about 60 KB; same input -> same JSON.
  * the job: `python -I bot/dna.py job ...` runs scan + summary (+ the rings PNG for n <= 10) in a child process at the
    lowest priority, so the bot's event loop never holds a long Python loop; it runs beside the checks
    (a DNA takes minutes, an n = 16 check hours, so the queue no longer waits for empty lanes).
  * the queue (<data>/dna/queue/<key>/: the word file and meta.json): survives a restart; at most QUEUE_MAX items.
  * hooks (after a summary is stored): the lineage edge of the word (lineage.py), the archive post (dnaui / dnapost),
    the trees channel.
No research data is read: only the word files the bot checked or downloaded from the Almanac.
"""
import asyncio
import json
import logging
import math
import os
import shutil
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "checker"))
sys.path.insert(0, HERE)

log = logging.getLogger("superperm")

DNA_VERSION = 2                 # v2: 3,200 bins as whole numbers, the waste map, steps 5 and 6+
BINS = 3200                     # bins of the strip in the summary (one per pixel column of the 3,200-px strip)
MAP_BINS = 800                  # columns of the waste map (levels x position)
FINE = 20000                    # bins of the scan (rebinned to BINS by letter position)
QUEUE_MAX = 40                  # words waiting for their DNA (each holds its file, at most 64 MB)
STEPS_MAX_N = 10                # the per-step file of the rings picture (n = 10: 25 MB)
LETTERS_MAX = 1 << 20           # the weave: the step weight of each of the first 1,048,576 letters (any n)
WIN_ROWS = 56                   # the weave's windows: 56 rows each
WIN_STORE = 280000              # letters kept per window: 56 rows of up to 5,000 letters (/dna width:)
RECIPE_MAX_N = 13               # a recipe is expanded to letters: n = 13 is 6.2 G letters, n = 14 94 G (not done)
MAX_N = 14                      # n = 15, 16 (1.4 T letters and more): no DNA (no lineage either; the Almanac stops at 14)
POLL_S = 5.0                    # the worker looks at the lanes this often
KINDS = ("detour", "word", "spra", "recipe", "uplan")


def enabled(cfg):
    return bool(getattr(cfg, "dna", False))


# ----------------------------------------------------------------------------------------------- the store

def dna_dir(cfg):
    return getattr(cfg, "dna_dir", None) or os.path.join(os.path.dirname(os.path.abspath(cfg.records_path)), "dna")


def _is_key(key):
    return isinstance(key, str) and len(key) == 64 and all(c in "0123456789abcdef" for c in key)


def summary_path(cfg, key):
    if not _is_key(key):
        raise ValueError("not a SHA-256: %r" % (key,))
    return os.path.join(dna_dir(cfg), key + ".json")


def rings_path(cfg, key):
    return os.path.join(dna_dir(cfg), key + ".rings.png")


def letters_path(cfg, key):
    """the weave's cells: for each of the first LETTERS_MAX letters of the word the weight of the step that
    added it (0: a letter of no step), one byte each, zlib. Every n (the scan reads the whole word anyway)."""
    return os.path.join(dna_dir(cfg), key + ".letters.z")


def load_letters(cfg, key):
    import zlib
    try:
        with open(letters_path(cfg, key), "rb") as f:
            return zlib.decompress(f.read())
    except (OSError, zlib.error):
        return None


def windows_path(cfg, key):
    """the weave's other windows (busiest, seam; summary["weave_windows"] gives their starts and lengths), zlib."""
    return os.path.join(dna_dir(cfg), key + ".windows.z")


def win_width(n):
    """the weave's default row width: n^2, the 2-cycle period (steps of weight 3 line up)."""
    return int(n) * int(n)


def win_k(n):
    """the letters of one window at the default width n^2."""
    return WIN_ROWS * win_width(n)


def split_windows(S, blob):
    """-> [(kind, start, bytes)] of the summary's weave_windows from the windows.z blob (decompressed)."""
    out, at = [], 0
    for w in S.get("weave_windows") or []:
        k = int(w["letters"])
        out.append((w["kind"], int(w["start"]), blob[at:at + k]))
        at += k
    return out


def load_windows(cfg, key, S):
    import zlib
    if not S.get("weave_windows"):
        return []
    try:
        with open(windows_path(cfg, key), "rb") as f:
            return split_windows(S, zlib.decompress(f.read()))
    except (OSError, zlib.error):
        return []


def weave_panels(S, letters, windows=()):
    """the panels of the weave picture: (label, first letter, step weights from there): the start, then the windows."""
    return ([("start", 0, letters)] if letters is not None else []) + [(k, a, b) for k, a, b in windows]


JOB_FILES = (("rings.png", rings_path), ("letters.z", letters_path), ("windows.z", windows_path))


def keep_files(cfg, key, work):
    """the pictures' data a job wrote (the circle of n <= 10, the weave's letters) into the store, beside the summary."""
    os.makedirs(dna_dir(cfg), exist_ok=True)
    for name, where in JOB_FILES:
        if os.path.isfile(os.path.join(work, name)):
            shutil.copyfile(os.path.join(work, name), where(cfg, key))


def complete(cfg, key, n=None):
    """the summary and every picture's data of a word are in the store (a summary made for the
    lineage only, or by an older version, has no letters and no circle: the word is computed again)."""
    if not _is_key(key) or not os.path.isfile(summary_path(cfg, key)) or not os.path.isfile(letters_path(cfg, key)):
        return False
    S = load_summary(cfg, key) or {}
    if "weave_windows" not in S or (S["weave_windows"] and not os.path.isfile(windows_path(cfg, key))):
        return False                                      # the weave's windows
    n = n or S.get("n")
    return int(n or 0) > STEPS_MAX_N or not _have_pillow() or os.path.isfile(rings_path(cfg, key))


def write_json(path, obj, indent=None):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8", newline="\n") as f:
        json.dump(obj, f, indent=indent, sort_keys=True, separators=None if indent else (",", ":"))
    os.replace(tmp, path)


def read_json(path, default=None):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


_lock = threading.Lock()


def index_path(cfg):
    return os.path.join(dna_dir(cfg), "index.json")


def load_index(cfg):
    d = read_json(index_path(cfg), {}) or {}
    return {"wid": dict(d.get("wid") or {}), "sha": dict(d.get("sha") or {})}


def key_of(cfg, wid=None, sha=None):
    """the key (canonical SHA-256) of a word's summary by its W-id or any of its SHA-256 values; None if unknown."""
    idx = load_index(cfg)
    if wid and wid in idx["wid"]:
        return idx["wid"][wid]
    if sha:
        if sha in idx["sha"]:
            return idx["sha"][sha]
        if _is_key(sha) and os.path.isfile(summary_path(cfg, sha)):
            return sha
    return None


def load_summary(cfg, key):
    if not _is_key(key):
        return None
    return read_json(summary_path(cfg, key))


def store(cfg, key, summary, shas=(), wid=None):
    """save a summary and index it by its W-id and SHA-256 values."""
    with _lock:
        write_json(summary_path(cfg, key), summary)
        idx = load_index(cfg)
        for s in set(shas) | {key}:
            if _is_key(s):
                idx["sha"][s] = key
        if wid:
            idx["wid"][wid] = key
        write_json(index_path(cfg), idx, indent=0)


def lookup(cfg, wid=None, sha=None):
    key = key_of(cfg, wid, sha)
    return (key, load_summary(cfg, key)) if key else (None, None)


# ----------------------------------------------------------------------------------------------- the summary

def rebin(fine, nb, L, binlen):
    """fine bins (letter position, width binlen) -> nb bins of equal letter width (a fine bin split by its overlap)."""
    cols = len(fine[0]) if fine else 7
    out = [[0.0] * cols for _ in range(nb)]
    W = L / nb
    for i, row in enumerate(fine):
        a, b = i * binlen, min(L, (i + 1) * binlen)
        if a >= L:
            break
        j0, j1 = int(a // W), min(nb - 1, int(math.ceil(b / W)) - 1)
        for j in range(j0, j1 + 1):
            lo, hi = max(a, j * W), min(b, (j + 1) * W)
            f = (hi - lo) / (b - a)
            if f > 0:
                o = out[j]
                for k in range(cols):
                    o[k] += row[k] * f
    return out


UNITS_KEPT = 40
PIECE_SPANS = 20000             # distinct unit lengths counted (a crafted word has more; the rest are not counted)
PIECE_KEPT = 2000               # the most frequent unit lengths kept: the word's pieces for the lineage


def iter_units(path):
    """the rows of dnascan --units, one at a time (a crafted word has millions of units; only
    the counts and the 40 longest are kept)."""
    with open(path, encoding="utf-8") as f:
        next(f, None)
        for line in f:
            yield line.rstrip("\n").split("\t")


def units_info(rows, n, L):
    """units (the word cut at steps of weight >= 5; rows of dnascan --units: start, lastwin, span, n4, join; any
    iterable): how many, for n >= 11 the ones of the exact length of a chain of t trails (P t + n - 4,
    P = n(n-1)(n-2) + (n-1)^2: rings), the rest (walk units), and the 40 longest (the seams of the strip). Memory: 40
    rows, whatever the number of units."""
    import heapq
    P = n * (n - 1) * (n - 2) + (n - 1) ** 2
    rings, walk, total, big, spans = 0, 0, 0, [], {}
    for r in rows:
        s, span, n4 = int(r[0]), int(r[2]), int(r[3])
        total += 1
        if span in spans or len(spans) < PIECE_SPANS:          # the pieces of the lineage
            spans[span] = spans.get(span, 0) + 1
        if n >= 11 and span == P * (n4 + 1) + (n - 4):
            rings += 1
        else:
            walk += 1
        item = (span, -s)
        if len(big) < UNITS_KEPT:
            heapq.heappush(big, item)
        elif item > big[0]:
            heapq.heapreplace(big, item)
    big.sort(key=lambda x: (-x[0], -x[1]))
    top = sorted(spans.items(), key=lambda kv: (-kv[1], kv[0]))[:PIECE_KEPT]
    return {"units": total, "rings": rings if n >= 11 else None, "walk_units": walk if n >= 11 else None,
            "biggest": [{"start": -ms, "span": sp} for sp, ms in big], "pieces": sorted([sp, c] for sp, c in top)}


def _units(scan, rows, n, L):
    """units_info, with the scan's own count when its units file stopped at --units-max (a crafted word): then the
    kinds are not counted and the longest are those of the lines written."""
    u = units_info(rows, n, L)
    if scan.get("units_written") is not None and int(scan["units_written"]) < int(scan["units"]):
        u.update(units=int(scan["units"]), rings=None, walk_units=None, truncated=True)
    return u


def summarise(scan, unit_rows, meta):
    """the stored summary of a word from the scan JSON, its units and meta (n, length, kind, the SHA values, the W-id).
    Pure: same input -> same output."""
    n, L = scan["n"], scan["length"]
    fact = math.factorial
    c = list(scan["steps_by_weight"]) + [0] * 4
    c5 = sum(c[4:n])
    jl = sum((k + 1) * c[k] for k in range(4, n))
    J = sum((k + 1 - 3) * c[k] for k in range(4, n))
    R = scan["windows"] - fact(n)
    d3 = fact(n - 2) - c[2]
    T = 1 - d3 + c[3] + c5
    F3 = fact(n) + fact(n - 1) + fact(n - 2)
    check = F3 + (n - 3) + R + c[3] + T + J - L
    runs = scan["level_run_max_steps"]
    s = {"version": DNA_VERSION, "n": n, "length": L, "kind": meta.get("kind"), "id": meta.get("wid"),
         "sha256_canon": meta.get("sha256_canon"), "sha256": meta.get("sha256"),
         "steps_by_weight": scan["steps_by_weight"], "hist5": [c[0], c[1], c[2], c[3], c5], "windows": scan["windows"],
         "repeated": R, "starts": scan["starts"], "literals": scan["literals"],
         "joins": {"count": c5, "letters": jl, "mean_weight": round(jl / c5, 3) if c5 else None, "cost_J": J,
                   "mean_cost": round(J / c5, 3) if c5 else None},
         "runs": {"w1": runs[0] if len(runs) > 0 else 0, "w2": runs[1] if len(runs) > 1 else 0,
                  "w3": runs[2] if len(runs) > 2 else 0},
         "ledger": {"F3": F3, "n_minus_3": n - 3, "R": R, "c4": c[3], "T_star": T, "J": J, "check": check},
         "units": _units(scan, unit_rows, n, L), "has_new": "distinct" in scan,
         "scan_cpu_s": scan.get("cpu_seconds")}
    bins = rebin(scan["bins"], min(BINS, L), L, scan["binlen"])
    if s["has_new"]:
        s["distinct"] = scan["distinct"]
        nb = 10
        dec_new, dec_win = [0.0] * nb, [0.0] * nb
        Wd = L / nb
        for i, row in enumerate(scan["bins"]):
            j = min(nb - 1, int(((i + 0.5) * scan["binlen"]) // Wd))
            dec_new[j] += row[6]
            dec_win[j] += sum(row[:5])
        dec_win[0] += 1                                    # the first window
        s["repeats_per_tenth"] = [int(round(w - x)) for w, x in zip(dec_win, dec_new)]
    s["bins"] = [[int(round(x)) for x in b] for b in bins]
    s["waste_map"] = waste_map(scan, n, L)
    return s


def waste_map(scan, n, L, cols=MAP_BINS):
    """the waste map: for every level k = 1 .. n-1 and every stretch of the word (cols columns of equal
    letter width), the extra letters per step of the level-k pieces there: steps of weight > k cut the pieces, a step
    of weight w <= k costs w - 1. From the scan's fine bins (weights 1-4) and wbins (weights 5 .. n). -> {"cols",
    "levels": [[value or None] per column] per level}."""
    fine = scan["bins"]
    wb = scan.get("wbins") or [[] for _ in fine]
    rows = [list(b[:4]) + list(w) for b, w in zip(fine, wb)]          # steps of weight 1 .. n per fine bin
    nb = min(cols, L)
    R = rebin(rows, nb, L, scan["binlen"]) if rows and rows[0] else [[0.0] * 4 for _ in range(nb)]
    levels = []
    for k in range(1, n):
        row = []
        for c in R:
            num = sum((w - 1) * c[w - 1] for w in range(2, min(k, len(c)) + 1))
            den = sum(c[w - 1] for w in range(1, min(k, len(c)) + 1))
            row.append(round(num / den, 5) if den > 0 else None)
        levels.append(row)
    return {"cols": nb, "levels": levels}


# ----------------------------------------------------------------------------------------------- the scan

def scanner():
    import registry
    return registry.binary("dnascan")


class _Feeder(threading.Thread):
    def __init__(self, read, sink):
        super().__init__(daemon=True)
        self.read, self.sink, self.error = read, sink, None

    def run(self):
        try:
            while True:
                b = self.read(1 << 20)
                if not b:
                    break
                self.sink.write(b)
        except (BrokenPipeError, OSError, ValueError) as e:
            self.error = "%s: %s" % (type(e).__name__, e)
        finally:
            try:
                self.sink.close()
            except OSError:
                pass


def open_source(path, kind, n):
    """-> (read, close, alphabet or None): the bytes dnascan reads (tokens for a .detour, letters otherwise)."""
    if kind == "detour":
        import detour
        r = detour.Reader(path)
        return r.read, r.close, None
    if kind == "word":
        import core
        f = core._open(path)
        return f.read, f.close, core.alphabet_of(path)
    if kind == "spra":
        import spra
        h = spra.header(path)
        st = spra.Stream(path)
        return st.read, lambda: st.close(kill=True), h["alphabet"]
    if kind in ("recipe", "uplan"):
        if int(n or 99) > RECIPE_MAX_N:
            raise ValueError("a recipe of n = %s is not expanded for its DNA (more than 6.2 G letters)" % n)
        import decode
        r, st = decode.open_stream(path)
        return st.read, lambda: st.close(kill=True), r["alphabet"]
    raise ValueError("no DNA for a file of kind %r" % (kind,))


def cap_of(n):
    """the most letters a word of n may have for /dna file: twice 1! + 2! + ... + n! (the
    classic upper bound), so a crafted or compressed bomb stops the scan early."""
    return 2 * sum(math.factorial(k) for k in range(1, int(n) + 1))


def run_scan(path, kind, length, n, workdir, perm_max_n=13, steps=False, cap=False):
    """dnascan on one word -> (scan JSON, path of its units file, steps file path or None). length: the word's length
    (its check gave it); with cap=True the most letters accepted (the length is then the one read). The weave's
    letters go to workdir/letters.bin. Raises RuntimeError on a refusal."""
    read, close, alph = open_source(path, kind, n)
    units = os.path.join(workdir, "units.tsv")
    steps_path = os.path.join(workdir, "steps.bin") if steps and n and int(n) <= STEPS_MAX_N else None
    argv = [scanner(), "--length", str(int(length)), "--fine", str(FINE), "--units", units,
            "--lprefix", os.path.join(workdir, "letters.bin"), str(LETTERS_MAX)]
    if n:
        argv += ["--busy", str(win_k(n))]
    if n and int(n) <= perm_max_n:
        argv.append("--perm")
    if steps_path:
        argv += ["--steps", steps_path]
    if alph is not None:
        argv += ["--letters", alph]
    import limits
    out_path = os.path.join(workdir, "scan.json")
    err_path = os.path.join(workdir, "scan.err")
    with open(out_path, "wb") as out, open(err_path, "wb") as err:
        proc = limits.popen(argv, stdin=subprocess.PIPE, stdout=out, stderr=err)
        feed = _Feeder(read, proc.stdin)
        feed.start()
        rc = proc.wait()
        feed.join(timeout=60)
    try:
        close()
    except Exception:
        pass
    if rc != 0:
        with open(err_path, encoding="utf-8", errors="replace") as f:
            msg = f.read().strip().splitlines()
        raise RuntimeError("dnascan exit %d: %s" % (rc, msg[-1] if msg else ""))
    with open(out_path, encoding="utf-8") as f:
        scan = json.load(f)
    if cap:
        scan["length"] = int(scan["length_decoded"])
    elif int(scan["length_decoded"]) != int(length):
        raise RuntimeError("dnascan read %s letters, the check %s" % (scan["length_decoded"], length))
    return scan, units, steps_path


def run_windows(path, kind, length, n, workdir, starts):
    """the second pass: the step weights of WIN_STORE letters from each start (at most 4), the scan
    stopped as soon as they are read. -> [bytes]; RuntimeError on a refusal."""
    read, close, alph = open_source(path, kind, n)
    argv = [scanner(), "--length", str(int(length)), "--fine", "16"]
    outs = []
    for i, a in enumerate(starts):
        outs.append(os.path.join(workdir, "win%d.bin" % i))
        argv += ["--lwin", outs[-1], str(int(a)), str(WIN_STORE)]
    argv.append("--lwin-stop")
    if alph is not None:
        argv += ["--letters", alph]
    import limits
    err_path = os.path.join(workdir, "win.err")
    with open(os.path.join(workdir, "win.json"), "wb") as out, open(err_path, "wb") as err:
        proc = limits.popen(argv, stdin=subprocess.PIPE, stdout=out, stderr=err)
        feed = _Feeder(read, proc.stdin)
        feed.start()
        rc = proc.wait()
        feed.join(timeout=60)
    try:
        close()
    except Exception:
        pass
    if rc != 0:
        with open(err_path, encoding="utf-8", errors="replace") as f:
            msg = f.read().strip().splitlines()
        raise RuntimeError("dnascan exit %d: %s" % (rc, msg[-1] if msg else ""))
    data = []
    for o in outs:
        with open(o, "rb") as f:
            data.append(f.read())
        os.remove(o)
    return data


def seams(S):
    """the borders of the word's big building blocks (units of at least 1 % of the word; the strip's seam lines)."""
    L = S["length"]
    big = [u for u in (S.get("units") or {}).get("biggest") or [] if u["span"] >= 0.01 * L]
    return sorted(x for x in {u["start"] for u in big} | {u["start"] + u["span"] for u in big} if 0 < x < L)


def choose_windows(S, busy, at=None):
    """besides the start, the busiest window (the most letters added by steps of weight >= 4: dnascan
    --busy, blocks of WIN_ROWS rows of n^2 letters) and a window around a seam (or the second busiest when there is
    no seam), none overlapping another; `at` (a letter index): that window as well. -> [(kind, first letter)]."""
    n, L = int(S["n"]), int(S["length"])
    W0, K0 = win_width(n), win_k(n)
    out = []

    def free(a):
        return 0 <= a < L and a >= K0 and all(abs(a - b) >= K0 for _, b in out)
    if L > K0:
        b = next((int(a) for a, c in busy or [] if c > 0 and free(int(a))), None)
        if b is not None:
            out.append(("busiest", b))
        for x in seams(S):
            a = max(0, (x - K0 // 2) // W0 * W0)
            if free(a):
                out.append(("seam", a))
                break
        else:
            b = next((int(a) for a, c in busy or [] if c > 0 and free(int(a))), None)
            if b is not None:
                out.append(("second busiest", b))
    if at is not None:
        out.append(("at", max(0, min(int(at), L - 1)) // W0 * W0))
    return out


def compute(path, meta, outdir, perm_max_n=13, rings=True):
    """the whole job (in the child process): scan, summary, the weave's letters and windows, and for n <= 10 the
    circle. Writes outdir/summary.json, outdir/letters.z, outdir/windows.z (+ outdir/rings.png). -> the summary.
    meta["at"]: a letter index whose window is read too (/dna file at:)."""
    t0 = time.time()
    scan, units, steps_path = run_scan(path, meta["kind"], meta["length"], meta.get("n"), outdir, perm_max_n,
                                       steps=rings, cap=bool(meta.get("cap")))
    s = summarise(scan, iter_units(units), meta)
    os.remove(units)
    at = meta.get("at")
    if meta.get("at_percent"):                              # /dna file: at: 37% (the length is known only now)
        at = int(float(str(meta["at_percent"]).strip().rstrip("%")) / 100.0 * s["length"])
    wins = choose_windows(s, scan.get("busy"), at)
    s["weave_windows"] = []
    if wins:                                                # the second pass, stopped once the windows are read
        import zlib
        data = run_windows(path, meta["kind"], s["length"], s["n"], outdir, [a for _, a in wins])
        s["weave_windows"] = [{"kind": k, "start": a, "letters": len(d)} for (k, a), d in zip(wins, data)]
        with open(os.path.join(outdir, "windows.z"), "wb") as f:
            f.write(zlib.compress(b"".join(data), 9))
    s["wall_s"] = round(time.time() - t0, 1)
    lp = os.path.join(outdir, "letters.bin")
    if os.path.isfile(lp):                                  # the weave's cells: one byte per letter, every n
        import zlib
        with open(lp, "rb") as f:
            data = f.read()
        with open(os.path.join(outdir, "letters.z"), "wb") as f:
            f.write(zlib.compress(data, 9))
        os.remove(lp)
    if steps_path and os.path.isfile(steps_path):
        if _have_pillow():
            import dnarender
            with open(os.path.join(outdir, "rings.png"), "wb") as f:
                f.write(dnarender.rings_png(s, steps_path))
        os.remove(steps_path)
    write_json(os.path.join(outdir, "summary.json"), s)
    return s


def _have_pillow():
    try:
        import PIL  # noqa: F401
        return True
    except ImportError:
        return False


# ----------------------------------------------------------------------------------------------- the queue

def queue_dir(cfg):
    return os.path.join(dna_dir(cfg), "queue")


def kind_of_name(name):
    low = name.lower()
    if low.endswith(".detour"):
        return "detour"
    if low.endswith((".spra", ".spra.xz")):
        return "spra"
    if low.endswith((".splan.json.xz", ".splan.json")):
        return "recipe"
    if low.endswith((".uplan.xz", ".uplan")):
        return "uplan"
    return "word"


def _clean_parts(cfg, older_s=3600):
    """a copy cut short (queue/<key>.part) is removed after an hour; it never counts as waiting."""
    q = queue_dir(cfg)
    try:
        names = os.listdir(q)
    except OSError:
        return
    now = time.time()
    for x in names:
        p = os.path.join(q, x)
        if x.endswith(".part"):
            try:
                if now - os.path.getmtime(p) > older_s:
                    shutil.rmtree(p, ignore_errors=True)
            except OSError:
                pass


def enqueue(cfg, src, meta, link=False):
    """a word waits for its DNA: its file is copied (or hard-linked) into the queue with meta.json (kind, n, length, the
    SHA values, W-id). A word whose summary exists or that waits already is not queued again.
    -> the key, or None when not queued."""
    key = meta.get("sha256_canon") or meta.get("sha256")
    if not _is_key(key) or meta.get("kind") not in KINDS or not meta.get("length"):
        return None
    n = int(meta.get("n") or 0)
    if n > MAX_N or (meta["kind"] in ("recipe", "uplan") and n > RECIPE_MAX_N):
        return None
    if complete(cfg, key, n):
        if meta.get("wid") or meta.get("sha256"):          # known under another name: index it
            store(cfg, key, load_summary(cfg, key), [meta.get("sha256") or key], meta.get("wid"))
        return None
    d = os.path.join(queue_dir(cfg), key)
    if os.path.isdir(d):
        return None
    _clean_parts(cfg)
    waiting = len(pending(cfg))
    if waiting >= QUEUE_MAX:
        log.warning("dna: the queue is full (%d); %s not queued", waiting, key[:12])
        return None
    os.makedirs(d + ".part", exist_ok=True)
    name = "word" + ({"detour": ".detour", "spra": ".spra.xz" if src.endswith(".xz") else ".spra",
                      "recipe": ".splan.json.xz" if src.endswith(".xz") else ".splan.json",
                      "uplan": ".uplan.xz" if src.endswith(".xz") else ".uplan"}.get(meta["kind"]) or
                     (".txt.xz" if src.endswith(".xz") else ".txt"))
    dst = os.path.join(d + ".part", name)
    try:
        if link:
            os.link(src, dst)
        else:
            shutil.copyfile(src, dst)
    except OSError:
        shutil.copyfile(src, dst)
    write_json(os.path.join(d + ".part", "meta.json"), dict(meta, file=name, t=int(time.time())), indent=1)
    os.replace(d + ".part", d)
    return key


def pending(cfg):
    """the queued keys, oldest first (folders named by a SHA-256 with a meta.json; a .part folder is not one)."""
    q = queue_dir(cfg)
    try:
        names = [x for x in os.listdir(q) if _is_key(x)]
    except OSError:
        return []
    out = []
    for k in names:
        m = read_json(os.path.join(q, k, "meta.json"))
        if m:
            out.append((m.get("t") or 0, k))
        else:
            shutil.rmtree(os.path.join(q, k), ignore_errors=True)
    return [k for _, k in sorted(out)]


def lanes_idle(state):
    sched = getattr(state, "sched", None)
    if sched is None:
        return True
    return all(lane.running is None and not lane.waiting for lane in sched.lanes.values())


HOOKS = []          # async callables (state, key, summary, meta) run after a summary is stored (dnapost.after_dna)
JOB_TIMEOUT_S = 3600.0
FILE_TIMEOUT_S = 300.0


async def run_child(cfg, path, meta_path, work, stop=None, timeout_s=JOB_TIMEOUT_S):
    """the scan and the summary of one word in a child process (`python -I bot/dna.py job ...`): lowest priority,
    SUPERPERM_DNA_MEM_GB (RLIMIT on Linux, the job object of guard.py on Windows), its own process group, killed at
    timeout_s or when stop() becomes true. -> ("done" | "stopped" | "timeout" | "failed", the summary or the last line
    of its error output)."""
    import limits
    argv = [sys.executable, "-I", os.path.abspath(__file__), "job", path, meta_path, work, str(cfg.dna_perm_max_n)]
    errp = os.path.join(work, "job.err")
    errf = open(errp, "wb")
    why = None
    try:
        kw = {} if os.name == "nt" else {"start_new_session": True}       # jobs.kill_child kills the process group
        proc = await asyncio.to_thread(limits.popen, argv, cfg.dna_mem_gb, stdin=subprocess.DEVNULL,
                                       stdout=subprocess.DEVNULL, stderr=errf, **kw)
        t0 = time.monotonic()
        while proc.poll() is None:
            await asyncio.sleep(0.5)
            if stop is not None and stop():
                why = "stopped"
            elif time.monotonic() - t0 > timeout_s:
                why = "timeout"
            if why:
                await asyncio.to_thread(_kill, proc)
                break
        rc = await asyncio.to_thread(proc.wait)
    finally:
        errf.close()
    if why:
        return why, None
    s = read_json(os.path.join(work, "summary.json"))
    if rc != 0 or not s:
        try:
            with open(errp, encoding="utf-8", errors="replace") as f:
                err = f.read().strip().splitlines()
        except OSError:
            err = []
        return "failed", "exit %s: %s" % (rc, err[-1] if err else "")
    return "done", s


async def run_job(state, key):
    """one queued word: the child process, beside any running check (one process at the lowest priority, the
    SUPERPERM_DNA_MEM_GB limit; a DNA takes minutes, so it does not wait for empty lanes).
    -> 'done', 'failed'."""
    cfg = state.cfg
    d = os.path.join(queue_dir(cfg), key)
    meta = read_json(os.path.join(d, "meta.json"))
    if not meta:
        shutil.rmtree(d, ignore_errors=True)
        return "failed"
    work = os.path.join(d, "work")
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    what, s = await run_child(cfg, os.path.join(d, meta["file"]), os.path.join(d, "meta.json"), work)
    if what != "done":
        tries = int(meta.get("tries") or 0) + 1
        log.warning("dna: %s %s (try %d): %s", key[:12], what, tries, s or "")
        if tries >= 2:
            shutil.rmtree(d, ignore_errors=True)
            if meta.get("similar") and meta.get("wid"):        # a lineage-only word: it waits before it is fetched again
                try:
                    import dnahooks
                    dnahooks.note_similar_failed(cfg, meta["wid"])
                except Exception:
                    pass

        else:
            write_json(os.path.join(d, "meta.json"), dict(meta, tries=tries), indent=1)
        return "failed"
    keep_files(cfg, key, work)
    store(cfg, key, s, [meta.get("sha256"), meta.get("sha256_canon")], meta.get("wid"))
    shutil.rmtree(d, ignore_errors=True)
    for hook in list(HOOKS):
        try:
            await hook(state, key, s, meta)
        except Exception as e:
            log.warning("dna: a hook after %s failed: %r", key[:12], e, exc_info=True)
    return "done"


def _kill(proc):
    try:
        import jobs
        jobs.kill_child(proc)
    except Exception:
        try:
            proc.kill()
        except OSError:
            pass


async def worker(state, poll_s=POLL_S):
    """the background loop: one queued word at a time, beside the checks."""
    while True:
        try:
            keys = await asyncio.to_thread(pending, state.cfg)
            if keys:
                await run_job(state, keys[0])
                continue
        except asyncio.CancelledError:
            raise
        except Exception as e:
            log.warning("dna: worker: %r", e, exc_info=True)
        await asyncio.sleep(poll_s)


def schedule(state):
    if not enabled(state.cfg):
        return None
    os.makedirs(queue_dir(state.cfg), exist_ok=True)
    state.dna_task = asyncio.ensure_future(worker(state))
    return state.dna_task


# ----------------------------------------------------------------------------------------------- the check's hook

def queue_public(state, ctx, path, made_public=False):
    """a valid PUBLIC check that was archived (its file is now public) waits for its DNA; a private
    or DM check is never copied and gets no summary (the privacy texts of ui.py promise that). made_public: the member
    pressed Make public and the held file was archived (archive.publish_held). Call it while `path` still exists.
    Never raises. -> the key, or None."""
    cfg = state.cfg
    if not enabled(cfg):
        return None
    try:
        res = ctx.result or {}
        if not made_public and (getattr(ctx, "private", False) or getattr(ctx.job, "private", False)):
            return None
        if not res.get("ok") or not res.get("valid") or int(res.get("n") or 0) < 5 or not os.path.isfile(path):
            return None
        meta = {"kind": res.get("kind") or kind_of_name(path), "n": int(res["n"]), "length": int(res["length"]),
                "sha256": res.get("sha256"), "sha256_canon": res.get("sha256_canon"), "job_id": ctx.job.id,
                "wid": (ctx.match or {}).get("id")}
        return enqueue(cfg, path, meta)
    except Exception as e:
        log.warning("dna: job #%s not queued: %r", getattr(ctx.job, "id", "?"), e)
        return None


def render_weave_child(summary_path_, letters_path_, width, out):
    """the child of /dna width: the weave at one width, written to `out` (the windows from the
    windows.z beside the letters)."""
    import dnarender
    S = read_json(summary_path_)
    import zlib
    with open(letters_path_, "rb") as f:
        letters = zlib.decompress(f.read())
    wp = letters_path_[:-len(".letters.z")] + ".windows.z"
    wins = []
    if S.get("weave_windows") and os.path.isfile(wp):
        with open(wp, "rb") as f:
            wins = split_windows(S, zlib.decompress(f.read()))
    png = dnarender.weave_png(S, weave_panels(S, letters, wins), int(width))
    with open(out + ".tmp", "wb") as f:
        f.write(png)
    os.replace(out + ".tmp", out)


async def weave_in_child(cfg, key, S, width, wid=None, timeout_s=60.0):
    """/dna width: renders the weave in a child process (lowest priority, the memory limit, killed after timeout_s), so a
    slow width never holds a worker of the bot. -> PNG bytes or None."""
    import tempfile
    import limits
    work = tempfile.mkdtemp(prefix="weave-", dir=cfg.workdir if os.path.isdir(getattr(cfg, "workdir", "") or "") else None)
    try:
        sp = os.path.join(work, "summary.json")
        write_json(sp, dict(S, id=wid or S.get("id")))
        out = os.path.join(work, "weave.png")
        argv = [sys.executable, "-I", os.path.abspath(__file__), "weave", sp, letters_path(cfg, key), str(int(width)), out]
        kw = {} if os.name == "nt" else {"start_new_session": True}
        proc = await asyncio.to_thread(limits.popen, argv, cfg.dna_mem_gb, stdin=subprocess.DEVNULL,
                                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, **kw)
        t0 = time.monotonic()
        while proc.poll() is None:
            await asyncio.sleep(0.2)      # after a stop: none, an answer in progress (the member asks again)
            if time.monotonic() - t0 > timeout_s:
                await asyncio.to_thread(_kill, proc)
                break
        rc = await asyncio.to_thread(proc.wait)
        if rc != 0 or not os.path.isfile(out):
            return None
        with open(out, "rb") as f:
            return f.read()
    finally:
        shutil.rmtree(work, ignore_errors=True)


async def window_in_child(cfg, path, kind, length, n, start, out, work, stop=None, timeout_s=FILE_TIMEOUT_S):
    """/dna at: beyond the kept windows: one more pass of the scan in a child (lowest priority, the
    memory limit, its own process group), reading WIN_STORE letters from `start` into `out`; killed when stop() or
    after timeout_s. -> "done" | "stopped" | "timeout" | "failed"."""
    import limits
    argv = [sys.executable, "-I", os.path.abspath(__file__), "window", path, kind, str(int(length)), str(int(n)),
            str(int(start)), out]
    kw = {} if os.name == "nt" else {"start_new_session": True}
    with open(os.path.join(work, "window.err"), "wb") as errf:
        proc = await asyncio.to_thread(limits.popen, argv, cfg.dna_mem_gb, stdin=subprocess.DEVNULL,
                                       stdout=subprocess.DEVNULL, stderr=errf, **kw)
        t0 = time.monotonic()
        why = None
        while proc.poll() is None:
            await asyncio.sleep(0.5)
            if stop is not None and stop():
                why = "stopped"
            elif time.monotonic() - t0 > timeout_s:
                why = "timeout"
            if why:
                await asyncio.to_thread(_kill, proc)
                break
        rc = await asyncio.to_thread(proc.wait)
    if why:
        return why
    return "done" if rc == 0 and os.path.isfile(out) else "failed"


def main(argv):
    if len(argv) >= 4 and argv[0] == "job":
        path, meta_path, outdir = argv[1], argv[2], argv[3]
        perm = int(argv[4]) if len(argv) > 4 else 13
        meta = read_json(meta_path)
        compute(path, meta, outdir, perm, rings=meta.get("rings", True))
        return 0
    if len(argv) == 7 and argv[0] == "window":        # python -I bot/dna.py window FILE KIND LENGTH N START OUT
        import tempfile
        work = tempfile.mkdtemp(prefix="dnawin-")
        try:
            data = run_windows(argv[1], argv[2], int(argv[3]), int(argv[4]), work, [int(argv[5])])[0]
            with open(argv[6] + ".tmp", "wb") as f:
                f.write(data)
            os.replace(argv[6] + ".tmp", argv[6])
        finally:
            shutil.rmtree(work, ignore_errors=True)
        return 0
    if len(argv) == 5 and argv[0] == "weave":         # python -I bot/dna.py weave SUMMARY LETTERS WIDTH OUT.png
        render_weave_child(argv[1], argv[2], argv[3], argv[4])
        return 0
    if len(argv) >= 4 and argv[0] == "scan":          # python -I bot/dna.py scan FILE KIND LENGTH [N] > summary.json
        import tempfile
        work = tempfile.mkdtemp(prefix="dna-")
        try:
            meta = {"kind": argv[2], "length": int(argv[3]), "n": int(argv[4]) if len(argv) > 4 else None}
            if meta["n"] is None and meta["kind"] == "detour":
                import detour
                meta["n"] = detour.header(argv[1])["n"]
            s = compute(argv[1], meta, work, rings=False)
            sys.stdout.write(json.dumps(s, sort_keys=True, separators=(",", ":")) + "\n")
        finally:
            shutil.rmtree(work, ignore_errors=True)
        return 0
    sys.stderr.write(__doc__)
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
