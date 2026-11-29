/* dnascan.c - the "word DNA" numbers of a superpermutation in one pass (v2.3 of superpermutations-bot).
   From the prototype scan of the word DNA (Nov 2026); here portable C11 (no <io.h> outside Windows), a letter mode for
   plain words, and without the --sym pass.

   usage:  dnascan --length L [--fine F] [--perm] [--units OUT.tsv] [--steps OUT.bin] < TOKENS     (Detour token stream)
           dnascan --length L --letters ALPHABET [...] < LETTERS                                   (letters; white space skipped)

   TOKENS is the decompressed token stream of a .detour file (the xz layer is the caller's). Nothing is decoded to
   letters in that mode.
   Steps = moves between consecutive permutation windows (all windows, repeats included; the Almanac's steps_by_weight).
   Each step is charged to the fine bin (F bins over letter positions 0..L-1) of the start of the window it reaches.
   --perm   first-occurrence bitmap (one u16 per 1-cycle class, (n-1)! x 2 bytes; n = 13: 958 MB): new permutations per
            fine bin, distinct count.
   --units  one line per unit (the word cut at steps of weight >= 5): start, last window start, span, weight-4 steps,
            weight of the join that ends it.
   --steps  (n <= 10) per step: u8 weight, u8 offset of letter 0, u32 1-cycle class of the window reached, u8 new.
   --lprefix OUT K  (any n) one byte per letter of the first K letters: the weight of the step that added it (the last
            k letters of the window a step of weight k reaches), 0 for a letter of no step (a start, a literal, the end).
   --busy K0  the 8 blocks of K0 letters (from letter 0) with the most letters added by steps of weight >= 4: "busy" in
            the JSON as [block start, letters], most first (earlier first on a tie).
   --lwin OUT S R  (up to 4 times) as --lprefix for the letters S .. S+R-1; --lwin-stop: stop as soon as every window is
            read (the JSON is then only {"lwin_stop": letter}).
   Output: one JSON object on stdout. Exit 2: the input is not a word of this kind. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#endif
typedef uint64_t u64; typedef uint32_t u32; typedef uint16_t u16; typedef uint8_t u8;
typedef unsigned long long ull;

static int n; static u64 L = 0, F = 20000, binlen;
static u64 pos = 0;                 /* letters written so far */
static u8 w[32];                    /* current window (letter ids) */
static u64 steps[33];               /* steps by weight */
static u64 (*fb)[8];                /* fine bins: c1 c2 c3 c4 c5+ joinletters new reserved */
static u64 *fbw = 0;                /* fine bins: steps of weight 5 .. n (n - 4 per bin) */
static u64 runcur[32], runmax[32], runmaxend[32]; /* level-k pieces: steps of weight <= k in a row */
static FILE *funits = 0, *fsteps = 0;
static u8 *lpre = 0; static u64 lpre_k = 0;   /* --lprefix: the step weight of each of the first lpre_k letters */
#define LW_MAX 4
static struct { const char *out; u64 s, r; u8 *buf; } lw[LW_MAX];   /* --lwin windows */
static int nlw = 0, lw_stop = 0; static u64 lw_end = 0;
static u64 busy_k = 0, busy_cur = (u64)-1, busy_cnt = 0;          /* --busy: the current block and its heavy letters */
static u64 busy_top[8][2]; static int busy_n = 0;
static u64 ustart = 0, un4 = 0, nunits = 0;
static u64 units_max = 1000000, units_written = 0;   /* the units file stops at units_max lines (a crafted word) */
static u64 period_hi = 0;           /* --period HI (with --steps): the strongest period of the step weights in [n, HI] */
static u8 *wseq = 0; static u64 wn = 0, wcap = 0;

/* the lag in [lo, hi] with the largest autocorrelation of the step weights (the weave's width) */
static void best_period(u64 lo, u64 hi, u64 *lag, double *r) {
    *lag = 0; *r = 0.0;
    if (wn < 4) return;
    if (hi > wn / 2) hi = wn / 2;
    double s = 0, s2 = 0;
    for (u64 i = 0; i < wn; i++) { s += wseq[i]; s2 += (double)wseq[i] * wseq[i]; }
    double mean = s / wn, var = s2 / wn - mean * mean;
    if (var <= 0) return;
    double best = -2.0;
    for (u64 L = lo; L <= hi; L++) {
        u64 acc = 0;
        const u8 *a = wseq, *b = wseq + L;
        u64 m = wn - L;
        for (u64 i = 0; i < m; i++) acc += (u32)a[i] * b[i];
        double rr = ((double)acc / m - mean * mean) / var;
        if (rr > best + 1e-12) { best = rr; *lag = L; }
    }
    *r = best;
}
static u64 lastwin = 0;             /* start of the current window */
static int doperm = 0;
static const char *unit_out = 0, *step_out = 0;
static u16 *seen = 0;
static u64 fact[21];
static u64 newtot = 0, starts = 0;

/* once n is known: the bitmap and the output files */
static void setup_n(void) {
    if (n < 2 || n > 16) { fprintf(stderr, "n out of range\n"); exit(2); }
    if (step_out && n > 10) { fprintf(stderr, "--steps only for n <= 10\n"); exit(1); }
    if (doperm) { seen = calloc(fact[n - 1], 2); if (!seen) { fprintf(stderr, "no memory for the bitmap\n"); exit(4); } }
    if (unit_out) { funits = fopen(unit_out, "w"); if (!funits) exit(1); fprintf(funits, "start\tlastwin\tspan\tn4\tjoin\n"); }
    if (step_out) { fsteps = fopen(step_out, "wb"); if (!fsteps) exit(1); }
    if (n >= 5) { fbw = calloc(F * (u64)(n - 4), sizeof *fbw); if (!fbw) { fprintf(stderr, "no memory\n"); exit(4); } }
}

static u64 binof(u64 p) { u64 b = p / binlen; return b >= F ? F - 1 : b; }
static int popc(u32 x) { return __builtin_popcount(x); }

/* class of the window: letters after 0, cyclically, values 1..n-1 -> Lehmer rank in (n-1)!; z = index of 0 */
static void corrupt(const char *why) { fprintf(stderr, "corrupt: %s\n", why); exit(2); }

/* every index into seen[] comes from here, so the window is checked: n distinct letters below n
   (letter 0 among them) and the rank below (n-1)! */
static u64 classof(const u8 *win, int *zout) {
    u32 all = 0;
    for (int i = 0; i < n; i++) { if (win[i] >= n) corrupt("letter out of range"); all |= 1u << win[i]; }
    if (all != (1u << n) - 1) corrupt("a window that is not a permutation");
    int z = 0; while (z < n && win[z]) z++;
    if (z >= n) corrupt("no letter 0 in the window");
    u32 used = 0; u64 r = 0;
    for (int k = 0; k < n - 1; k++) {
        int v = win[(z + 1 + k) % n];
        int d = popc(((1u << v) - 1) & ~used & ~1u);
        r += (u64)d * fact[n - 2 - k];
        used |= 1u << v;
    }
    if (r >= fact[n - 1]) corrupt("class rank out of range");
    *zout = z; return r;
}

/* deferred bitmap updates with prefetch */
#define QN 32
static u64 qc[QN]; static u16 qm[QN]; static u64 qb[QN]; static int qh = 0, qcount = 0;
static u64 vis_c; static u16 vis_m; static u64 vis_b; static int vis_on = 0;
static void apply_q(int i) {
    u16 old = seen[qc[i]], m = qm[i];
    int nw = popc((u32)(m & ~old));
    seen[qc[i]] = old | m; fb[qb[i]][6] += nw; newtot += nw;
}
static void q_drain(void) { while (qcount) { apply_q(qh); qh = (qh + 1) % QN; qcount--; } }
static void vis_flush(void) {
    if (!vis_on) return;
    if (qcount == QN) { apply_q(qh); qh = (qh + 1) % QN; qcount--; }
    int i = (qh + qcount) % QN; qc[i] = vis_c; qm[i] = vis_m; qb[i] = vis_b; qcount++;
    __builtin_prefetch(&seen[vis_c], 1);
    if (qcount == QN) { apply_q(qh); qh = (qh + 1) % QN; qcount--; }
    if (fsteps) q_drain();          /* per-step "new" flags need the bitmap up to date */
    vis_on = 0;
}

static u64 cur_class; static int cur_z;  /* class of the current window (perm/steps) */
static int need_class(void) { return doperm || fsteps; }

/* a new window reached by a step of weight k, starting at letter p (w holds the window) */
static void lpre_mark(u64 a, u64 b, int k) {   /* letters a .. b-1 were added by a step of weight k */
    if (b > lpre_k) b = lpre_k;
    for (u64 q = a; q < b; q++) lpre[q] = (u8)(k > 255 ? 255 : k);
}

static void lw_mark(u64 a, u64 b, int k) {     /* the same for the --lwin windows */
    for (int i = 0; i < nlw; i++) {
        u64 lo = a > lw[i].s ? a : lw[i].s, hi = b < lw[i].s + lw[i].r ? b : lw[i].s + lw[i].r;
        for (u64 q = lo; q < hi; q++) lw[i].buf[q - lw[i].s] = (u8)(k > 255 ? 255 : k);
    }
}

static void busy_push(void) {                  /* the finished block joins the 8 busiest (strictly more letters) */
    if (busy_cur == (u64)-1 || !busy_cnt) return;
    int at = busy_n;
    while (at > 0 && busy_top[at - 1][1] < busy_cnt) at--;
    if (at >= 8) return;
    if (busy_n < 8) busy_n++;
    for (int j = busy_n - 1; j > at; j--) { busy_top[j][0] = busy_top[j - 1][0]; busy_top[j][1] = busy_top[j - 1][1]; }
    busy_top[at][0] = busy_cur * busy_k; busy_top[at][1] = busy_cnt;
}

static void busy_mark(u64 a, u64 b) {          /* letters a .. b-1 added by a step of weight >= 4 */
    for (u64 q = a; q < b; q++) {
        u64 blk = q / busy_k;
        if (blk != busy_cur) { busy_push(); busy_cur = blk; busy_cnt = 0; }
        busy_cnt++;
    }
}

static void lw_write(int full) {               /* full: every window is read to its end (--lwin-stop) */
    for (int i = 0; i < nlw; i++) {
        FILE *fw = fopen(lw[i].out, "wb");
        u64 k = full ? lw[i].r : pos <= lw[i].s ? 0 : (pos - lw[i].s < lw[i].r ? pos - lw[i].s : lw[i].r);
        if (!fw || fwrite(lw[i].buf, 1, k, fw) != k || fclose(fw)) { fprintf(stderr, "--lwin: cannot write\n"); exit(1); }
    }
}

static void lw_check_stop(u64 p) {             /* --lwin-stop: every letter before the windows' end has its step */
    if (lw_stop && p > lw_end) { lw_write(1); printf("{\"lwin_stop\":%llu}\n", (unsigned long long)p); exit(0); }
}

static void window_after_step(int k, u64 p, int samecycle_rot) {
    steps[k]++;
    if (lpre && p + n - k < lpre_k) lpre_mark(p + n - k, p + n, k);
    if (nlw) { lw_mark(p + n - k, p + n, k); lw_check_stop(p); }
    if (busy_k && k >= 4) busy_mark(p + n - k, p + n);
    u64 b = binof(p);
    fb[b][k >= 5 ? 4 : k - 1]++;
    if (k >= 5 && fbw) fbw[b * (u64)(n - 4) + (k - 5)]++;
    if (k >= 5) fb[b][5] += k;
    for (int j = 1; j < n; j++) {
        if (k <= j) { if (++runcur[j] > runmax[j]) { runmax[j] = runcur[j]; runmaxend[j] = p; } }
        else runcur[j] = 0;
    }
    if (k >= 5) {
        if (funits && nunits < units_max) {
            fprintf(funits, "%llu\t%llu\t%llu\t%llu\t%d\n", (ull)ustart, (ull)lastwin, (ull)(lastwin - ustart + n), (ull)un4, k);
            units_written++;
        }
        nunits++; ustart = p; un4 = 0;
    } else if (k == 4) un4++;
    lastwin = p;
    if (!need_class()) return;
    if (samecycle_rot) { cur_z = (cur_z + n - 1) % n; }
    else cur_class = classof(w, &cur_z);
    if (doperm) {
        if (!samecycle_rot || b != vis_b) { vis_flush(); vis_c = cur_class; vis_m = 0; vis_b = b; vis_on = 1; }   /* a new visit, or its window in the next fine bin */
        if (fsteps) {
            int isnew = !((seen[cur_class] | vis_m) >> cur_z & 1);
            vis_m |= (u16)(1u << cur_z);
            u8 rec[7]; u32 c32 = (u32)cur_class; rec[0] = (u8)k; rec[1] = (u8)cur_z; memcpy(rec + 2, &c32, 4); rec[6] = (u8)isnew;
            fwrite(rec, 1, 7, fsteps);
            if (period_hi) {                           /* the weave's period: the weights in memory (n <= 10) */
                if (wn == wcap) { wcap = wcap ? 2 * wcap : 1 << 20; wseq = realloc(wseq, wcap); if (!wseq) { fprintf(stderr, "no memory\n"); exit(4); } }
                wseq[wn++] = (u8)k;
            }
        } else vis_m |= (u16)(1u << cur_z);
    }
}

/* m weight-1 steps at once (m <= n - 1): the window rotates by m letters; same 1-cycle class */
static void run1(u64 m) {
    u8 t[32]; memcpy(t, w, m); memmove(w, w + m, n - m); memcpy(w + n - m, t, m);
    u64 p0 = pos - n + 1;           /* start of the first window reached */
    pos += m;
    u64 p1 = pos - n;               /* start of the last window reached */
    steps[1] += m;
    if (lpre && p0 + n - 1 < lpre_k) lpre_mark(p0 + n - 1, p1 + n, 1);
    if (nlw) { lw_mark(p0 + n - 1, p1 + n, 1); lw_check_stop(p1); }
    u64 b0 = binof(p0), b1 = binof(p1);
    if (b0 == b1) fb[b0][0] += m;
    else for (u64 bb = b0; bb <= b1; bb++) {         /* the m windows may cross several fine bins (short words) */
        u64 lo = bb * binlen > p0 ? bb * binlen : p0, hi = bb == b1 ? p1 : (bb + 1) * binlen - 1;
        fb[bb][0] += hi - lo + 1;
    }
    for (int j = 1; j < n; j++) { runcur[j] += m; if (runcur[j] > runmax[j]) { runmax[j] = runcur[j]; runmaxend[j] = p1; } }
    lastwin = p1;
    if (doperm) {
        for (u64 t2 = 0; t2 < m; t2++) {
            u64 bb = binof(p0 + t2);          /* each window's new permutation goes to its own fine bin */
            if (bb != vis_b) { vis_flush(); vis_c = cur_class; vis_m = 0; vis_b = bb; vis_on = 1; }
            cur_z = (cur_z + n - 1) % n; vis_m |= (u16)(1u << cur_z);
        }
    }
}

static void first_window(u64 p) {
    lastwin = p; ustart = p; starts++;
    if (!need_class()) return;
    cur_class = classof(w, &cur_z);
    if (doperm) { vis_flush(); vis_c = cur_class; vis_m = (u16)(1u << cur_z); vis_b = binof(p); vis_on = 1; }
    if (fsteps) { u8 rec[7]; u32 c32 = (u32)cur_class; rec[0] = 0; rec[1] = (u8)cur_z; memcpy(rec + 2, &c32, 4); rec[6] = 1; fwrite(rec, 1, 7, fsteps); }
}

/* ---- input */
static u64 tokens = 0, lits = 0;
static u8 ibuf[1 << 20]; static size_t ip = 0, il = 0;
static int getb_eof(void) {
    if (ip == il) { il = fread(ibuf, 1, sizeof ibuf, stdin); ip = 0; if (!il) return -1; }
    return ibuf[ip++];
}
static int getb(void) {
    int c = getb_eof();
    if (c < 0) { fprintf(stderr, "unexpected end\n"); exit(2); }
    return c;
}
static u64 varint(void) {
    u64 v = 0;
    for (int i = 0; i < 10; i++) { int b = getb(); v |= (u64)(b & 127) << (7 * i); if (!(b & 128)) return v; }
    fprintf(stderr, "bad varint\n"); exit(2);
}

static u64 koff[23];
static void stepof(u64 code, int *k, u64 *r) {
    u64 s = code - 3; int kk = 1;
    for (int j = 21; j >= 1; j--) if (koff[j] <= s) { kk = j; break; }
    *k = kk; *r = s - koff[kk];
}
static void unrank_step(const u8 *removed, u64 r, u8 *out, int k) {
    u8 ref[32]; int digit[32];
    for (int j = 0; j < k; j++) ref[j] = removed[k - 1 - j];
    for (int j = k - 1; j >= 0; j--) { u64 base = (u64)(k - j); digit[j] = (int)(r % base); r /= base; }
    int left = k;
    for (int j = 0; j < k; j++) { int c = digit[j]; out[j] = ref[c]; memmove(ref + c, ref + c + 1, left - c - 1); left--; }
}

static void scan_tokens(void) {
    const char magic[] = "Detour";
    for (int i = 0; i < 6; i++) if (getb() != magic[i]) { fprintf(stderr, "not a Detour stream\n"); exit(2); }
    if (getb() != 1) { fprintf(stderr, "Detour version is not 1\n"); exit(2); }
    n = getb();
    setup_n();
    u8 alpha[32], ids[256]; memset(ids, 255, 256);
    for (int i = 0; i < n; i++) { alpha[i] = (u8)getb(); if (ids[alpha[i]] != 255) { fprintf(stderr, "repeated letter\n"); exit(2); } ids[alpha[i]] = (u8)i; }
    u64 c[32] = {0}; int have = 0;
    u8 nw[32], tmp[32];
    for (;;) {
        u64 gap = varint(), code = varint();
        while (gap > 0) {
            if (!have) { fprintf(stderr, "corrupt: steps before a start\n"); exit(2); }
            if (pos > L) corrupt("longer than --length");      /* bounds the work of a crafted gap */
            u64 c1 = c[1];
            if (c1 < (u64)(n - 1)) {
                u64 m = (u64)(n - 1) - c1; if (m > gap) m = gap;
                if (fsteps) {
                    for (u64 t = 0; t < m; t++) {   /* one letter at a time: per-step records */
                        u8 x = w[0]; memmove(w, w + 1, n - 1); w[n - 1] = x; pos++;
                        window_after_step(1, pos - n, 1);
                    }
                } else run1(m);
                c[1] = c1 + m; gap -= m; continue;
            }
            int k = -1;
            for (int j = 2; j < n; j++) if (c[j] < (u64)(n - j)) { k = j; break; }
            if (k < 0) { fprintf(stderr, "corrupt: every level finished\n"); exit(2); }
            for (int j = 0; j < k; j++) nw[j] = w[k - 1 - j];
            memmove(w, w + k, n - k); memcpy(w + n - k, nw, k); pos += k;
            window_after_step(k, pos - n, 0);
            c[k]++; for (int j = 1; j < k; j++) c[j] = 0;
            gap--;
        }
        if (code == 0) break;
        if (code == 1) {
            u32 got = 0;
            for (int j = 0; j < n; j++) {
                int b = getb();
                if (ids[b] == 255) { fprintf(stderr, "letter not in the alphabet\n"); exit(2); }
                tmp[j] = ids[b]; got |= 1u << ids[b];
            }
            if (got != (1u << n) - 1) corrupt("a start token that is not a permutation");
            memcpy(w, tmp, n); pos += n; have = 1; memset(c, 0, sizeof c); tokens++;
            if (pos > L) corrupt("longer than --length");
            first_window(pos - n);
            continue;
        }
        if (code == 2) {
            u64 len = varint();
            if (len > L || pos + len > L) corrupt("longer than --length");
            for (u64 i = 0; i < len; i++) getb();
            pos += len; have = 0; lits++; tokens++; continue;
        }
        int k; u64 r; stepof(code, &k, &r);
        if (!have || k > n || r >= fact[k]) { fprintf(stderr, "corrupt step\n"); exit(2); }
        unrank_step(w, r, nw, k);
        /* sub-steps: the window after j new letters is a permutation iff dropped == added */
        u32 dropped = 0, added = 0; int last = 0;
        u8 base[32]; memcpy(base, w, n);
        for (int j = 1; j <= k; j++) {
            dropped |= 1u << base[j - 1]; added |= 1u << nw[j - 1];
            if (dropped == added) {
                memcpy(w, base + j, n - j); memcpy(w + n - j, nw, j);
                window_after_step(j - last, pos + j - n, 0);
                last = j;
            }
        }
        pos += k;
        if (pos > L) corrupt("longer than --length");
        memset(c, 0, sizeof c); tokens++;
    }
}

/* plain letters: every window whose n letters are distinct is a permutation window; a gap of more than n letters
   between two of them is a new start (as a literal and a start token in Detour) */
static void scan_letters(const char *alphabet) {
    n = (int)strlen(alphabet);
    setup_n();
    u8 ids[256]; memset(ids, 255, 256);
    for (int i = 0; i < n; i++) { u8 a = (u8)alphabet[i]; if (ids[a] != 255) { fprintf(stderr, "repeated letter\n"); exit(1); } ids[a] = (u8)i; }
    u8 ring[32]; int cnt[32] = {0}; int excess = 0; int have = 0; u64 prev = 0, nread = 0, inbytes = 0;
    for (;;) {
        int ch = getb_eof();
        if (ch < 0) break;
        if (++inbytes > 4 * L + 4096) corrupt("more than 4 bytes per letter of --length");   /* white space bombs */
        if (ch == ' ' || (ch >= 9 && ch <= 13)) continue;      /* the checkers' white space (checker/core.py WHITE) */
        u8 id = ids[ch];
        if (id == 255) { fprintf(stderr, "letter not in the alphabet\n"); exit(2); }
        if (nread >= (u64)n) { u8 old = ring[nread % n]; cnt[old]--; if (cnt[old] >= 1) excess--; }
        if (cnt[id] >= 1) excess++;
        cnt[id]++;
        ring[nread % n] = id; nread++;
        pos = nread;
        if (pos > L) corrupt("longer than --length");
        if (nread >= (u64)n && excess == 0) {
            u64 s = nread - n;
            for (int i = 0; i < n; i++) w[i] = ring[(s + i) % n];
            u64 k = s - prev;
            if (!have || k > (u64)n) { first_window(s); have = 1; if (k > (u64)n) lits++; }
            else window_after_step((int)k, s, 0);
            prev = s;
        }
    }
    pos = nread;
}

int main(int argc, char **argv) {
    const char *uo = 0, *so = 0, *letters = 0, *lo = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--length") && i + 1 < argc) L = strtoull(argv[++i], 0, 10);
        else if (!strcmp(argv[i], "--fine") && i + 1 < argc) F = strtoull(argv[++i], 0, 10);
        else if (!strcmp(argv[i], "--perm")) doperm = 1;
        else if (!strcmp(argv[i], "--units") && i + 1 < argc) uo = argv[++i];
        else if (!strcmp(argv[i], "--steps") && i + 1 < argc) so = argv[++i];
        else if (!strcmp(argv[i], "--units-max") && i + 1 < argc) units_max = strtoull(argv[++i], 0, 10);
        else if (!strcmp(argv[i], "--period") && i + 1 < argc) period_hi = strtoull(argv[++i], 0, 10);
        else if (!strcmp(argv[i], "--letters") && i + 1 < argc) letters = argv[++i];
        else if (!strcmp(argv[i], "--lprefix") && i + 2 < argc) { lo = argv[++i]; lpre_k = strtoull(argv[++i], 0, 10); }
        else if (!strcmp(argv[i], "--lwin") && i + 3 < argc && nlw < LW_MAX) {
            lw[nlw].out = argv[++i]; lw[nlw].s = strtoull(argv[++i], 0, 10); lw[nlw].r = strtoull(argv[++i], 0, 10); nlw++;
        }
        else if (!strcmp(argv[i], "--lwin-stop")) lw_stop = 1;
        else if (!strcmp(argv[i], "--busy") && i + 1 < argc) busy_k = strtoull(argv[++i], 0, 10);
        else { fprintf(stderr, "unknown option %s\n", argv[i]); return 1; }
    }
    if (!L || !F) { fprintf(stderr, "--length L required\n"); return 1; }
    if (L > (1ULL << 56) || F > (1ULL << 24)) { fprintf(stderr, "--length or --fine out of range\n"); return 1; }
    if (lo) {
        if (lpre_k < 1 || lpre_k > (1ULL << 26)) { fprintf(stderr, "--lprefix K out of range\n"); return 1; }
        if (lpre_k > L) lpre_k = L;
        lpre = calloc(lpre_k, 1);
        if (!lpre) { fprintf(stderr, "no memory\n"); return 4; }
    }
    for (int i = 0; i < nlw; i++) {
        if (lw[i].r < 1 || lw[i].r > (1ULL << 26) || lw[i].s >= L) { fprintf(stderr, "--lwin out of range\n"); return 1; }
        if (lw[i].s + lw[i].r > L) lw[i].r = L - lw[i].s;
        lw[i].buf = calloc(lw[i].r, 1);
        if (!lw[i].buf) { fprintf(stderr, "no memory\n"); return 4; }
        if (lw[i].s + lw[i].r > lw_end) lw_end = lw[i].s + lw[i].r;
    }
    if (busy_k && busy_k > L) busy_k = L;
#ifdef _WIN32
    _setmode(_fileno(stdin), _O_BINARY);
#endif
    clock_t t0 = clock();
    fact[0] = 1; for (int i = 1; i < 21; i++) fact[i] = fact[i - 1] * i;
    { u64 f = 1; koff[1] = 0; for (int k = 1; k < 21; k++) { f *= k; koff[k + 1] = koff[k] + f; } }
    if (F > L) F = L;
    binlen = (L + F - 1) / F;
    fb = calloc(F, sizeof *fb);
    if (!fb) { fprintf(stderr, "no memory\n"); return 4; }
    if (so) doperm = 1;
    unit_out = uo; step_out = so;
    if (letters) scan_letters(letters); else scan_tokens();
    if (!n) return 2;
    if (doperm) { vis_flush(); q_drain(); }
    if (funits) {
        if (nunits < units_max) {
            fprintf(funits, "%llu\t%llu\t%llu\t%llu\t%d\n", (ull)ustart, (ull)lastwin, (ull)(lastwin - ustart + n), (ull)un4, 0);
            units_written++;
        }
        fclose(funits);
    }
    nunits++;
    if (fsteps) fclose(fsteps);
    if (lpre) {
        FILE *fl = fopen(lo, "wb");
        u64 k = pos < lpre_k ? pos : lpre_k;
        if (!fl || fwrite(lpre, 1, k, fl) != k || fclose(fl)) { fprintf(stderr, "--lprefix: cannot write\n"); return 1; }
    }
    if (nlw) lw_write(0);
    busy_push();
    u64 tot = 0; for (int k = 1; k <= n; k++) tot += steps[k];
    printf("{\"n\":%d,\"mode\":\"%s\",\"length\":%llu,\"length_decoded\":%llu,\"tokens\":%llu,\"starts\":%llu,\"literals\":%llu,"
           "\"fine\":%llu,\"binlen\":%llu,", n, letters ? "letters" : "detour", (ull)L, (ull)pos, (ull)tokens, (ull)starts,
           (ull)lits, (ull)F, (ull)binlen);
    printf("\"windows\":%llu,\"steps_by_weight\":[", (ull)(tot + starts));
    for (int k = 1; k <= n; k++) printf("%s%llu", k > 1 ? "," : "", (ull)steps[k]);
    printf("],\"level_run_max_steps\":[");
    for (int k = 1; k < n; k++) printf("%s%llu", k > 1 ? "," : "", (ull)runmax[k]);
    printf("],\"level_run_max_end\":[");
    for (int k = 1; k < n; k++) printf("%s%llu", k > 1 ? "," : "", (ull)runmaxend[k]);
    printf("],\"units\":%llu,\"units_written\":%llu", (ull)nunits, (ull)units_written);
    if (busy_k) {
        printf(",\"busy_k\":%llu,\"busy\":[", (ull)busy_k);
        for (int j = 0; j < busy_n; j++) printf("%s[%llu,%llu]", j ? "," : "", (ull)busy_top[j][0], (ull)busy_top[j][1]);
        printf("]");
    }
    if (doperm) {
        u64 distinct = 0; for (u64 i = 0; i < fact[n - 1]; i++) distinct += popc(seen[i]);
        printf(",\"distinct\":%llu,\"new_total\":%llu", (ull)distinct, (ull)newtot);
    }
    printf(",\"cpu_seconds\":%.2f,\"bins\":[", (double)(clock() - t0) / CLOCKS_PER_SEC);
    for (u64 b = 0; b < F; b++)
        printf("%s[%llu,%llu,%llu,%llu,%llu,%llu,%llu]", b ? "," : "", (ull)fb[b][0], (ull)fb[b][1], (ull)fb[b][2],
               (ull)fb[b][3], (ull)fb[b][4], (ull)fb[b][5], (ull)fb[b][6]);
    if (period_hi && wseq) {
        u64 lag; double r; best_period((u64)n, period_hi, &lag, &r);
        printf("],\"period\":[%llu,%.6f", (ull)lag, r);
    }
    printf("],\"wbins\":[");                  /* steps of weight 5, 6, ..., n per fine bin (the waste map's levels) */
    for (u64 b = 0; b < F; b++) {
        printf("%s[", b ? "," : "");
        for (int k = 5; k <= n; k++) printf("%s%llu", k > 5 ? "," : "", (ull)(fbw ? fbw[b * (u64)(n - 4) + (k - 5)] : 0));
        printf("]");
    }
    printf("]}\n");
    return 0;
}
