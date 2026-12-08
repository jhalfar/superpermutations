/* cpr.c - chain pricer of the route model (README.md, "Chains").

   Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE.

   Build:  gcc -O2 -fopenmp -o cpr cpr.c -lm      (cpr.exe on Windows; the Python tools look for it next to themselves)
   Use:    cpr GRAPH DUALS OUT thr mode nodelimit threads
   A chain = a sequence of states of different groups joined by listed small-small links.
   reduced cost = sa[first] + sum (M - gam[group]) + sum W + se[last]
                = sa[first] + p(first) + sum over groups (20 - gam) - 8 + sum red/2 + p(last) + se[last],  p = (M - 12)/2,
   red(i,j) = 2 (W - 8) + (M_i - 12) + (M_j - 12) >= 0 on every listed arc (checked by the writer of GRAPH).
   Depth-first search from every start state; a branch is cut when cost so far + lower bound of any completion >= threshold.
   Lower bound of a completion with k >= 1 more groups from state i (set of visited groups S):
       -p(i) - (sum of the k largest del = gam - 20 among groups not in S) + win(k)/2 + min over groups not in S of E_g,
   E_g = min over states e of g of p(e) + se[e]; win(k) = lower bound of the red sum of k more arcs from the window fact
   "6 consecutive arcs of a chain (7 different groups) have red sum >= 4" (t_win.py), applied to disjoint windows of the new
   arcs and to the windows counted from the first arc of the chain.
   mode 0: per start state the cheapest chain below thr (exact when the node limit is not hit).  mode 1: every chain below thr.
   OUT: int32 records: nstates, then the states; double rc precedes each record.  Summary on stdout.
   mode 0, a start state that hits the node limit: OUT.lb gets (int32 start, double lower bound of its value), found by searches with
   rising thresholds (each inside the node limit); OUT holds the best chain found for it (an upper value), if any. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <omp.h>

static int ns, ng, na;
static double *WB;       /* walk bound with windows, see prep_wb() */
static double xs[64];    /* prizes above the cap of the walk bound */
static uint8_t *grp, *m2, *ared;
static int *astart, *aj;
static double gam[64], del[64], *sa, *se, Eg[64], p_[256];
static int ord[64];          /* groups by del, descending */
static double THR; static int MODE; static long long NLIM;
#define LBSTEP 0.2

typedef struct {
    long long nodes; int over; double best; int bl; int bpath[64]; int path[64];
    FILE *f; long long nout; double thr; int start_over;
} T;

static double *H5;      /* walk bounds per state, see prep_walks() */
static uint64_t XMASK;  /* groups with a prize above the cap of the walk bound WB */
static inline double lbext(uint64_t mask, int q, int rq, double *lb0, double *far) {
    /* min over k >= 1 of -topk(del) + win(k)/2, plus the cheapest end.  *lb0: the same with the windows of the arcs after the
       first new one only (used next to the red of that arc, which must not be counted twice) */
    double em = 1e300, s = 0, best = 1e300, b0 = 1e300; int k = 0;
    for (int t = 0; t < ng; t++) { int g = ord[t]; if (mask >> g & 1) continue; if (Eg[g] < em) em = Eg[g]; }
    if (em > 1e200) { *lb0 = 1e300; *far = 1e300; return 1e300; }
    double rest = 1e300, top6 = 0; int have6 = 0;
    int need = 6 - q, first = 4 - rq; if (first < 0) first = 0;
    for (int t = 0; t < ng; t++) {
        int g = ord[t]; if (mask >> g & 1) continue;
        k++; s += del[g];
        int w1 = 4 * (k / 6);
        int w2 = k >= need ? first + 4 * ((k - need) / 6) : 0;
        int w = w1 > w2 ? w1 : w2;
        double v = -s + 0.5 * w;
        if (v < best) best = v;
        v = -s + 2.0 * ((k - 1) / 6);
        if (v < b0) b0 = v;
        v = -s + 2.0 * (k / 6);
        if (v < rest) rest = v;
        if (k <= 6) top6 = s;
        if (k == 6) have6 = 1;
        if (del[g] <= 0 && k >= 1) break;      /* later groups only add cost */
    }
    *lb0 = b0 + em;
    if (!have6) { int left = ng - __builtin_popcountll(mask); have6 = left >= 6; }   /* the loop stopped early: later prizes are <= 0 */
    /* a completion of 6 or more arcs: the first 6 arcs cost >= 2 - (six largest prizes), the rest >= min(0, rest), the end >= em */
    *far = have6 ? (2.0 - top6) + (rest < 0 ? rest : 0.0) + em : 1e300;
    return best + em;
}

static void emit(T *t, int depth, double rc) {
    if (MODE == 1) {
        fwrite(&rc, 8, 1, t->f); fwrite(&depth, 4, 1, t->f); fwrite(t->path, 4, depth, t->f); t->nout++;
    } else if (rc < t->best) { t->best = rc; t->bl = depth; memcpy(t->bpath, t->path, 4 * depth); t->thr = rc < THR ? rc : THR; }
}

static void dfs(T *t, int i, uint64_t mask, double C, int depth, int q, int rq) {
    if (++t->nodes > NLIM) { t->start_over = 1; return; }
    double v = C + se[i];
    if (v < t->thr) emit(t, depth, v);
    double base = C - p_[m2[i]];
    double lb0, far, lb = lbext(mask, q, rq, &lb0, &far);
    if (base + lb >= t->thr) return;
    {   /* second bound: at most 5 more arcs -> the walk bound H5 (ends near this state); 6 or more -> the window fact on the first 6 */
        double lb2 = H5[i] < far ? H5[i] : far;
        if (base + lb2 >= t->thr) return;
    }
    if (WB) {   /* third bound: the walk bound with the windows inside, prizes capped, the excess prizes of the unused groups added back */
        double x = 0; uint64_t rest = XMASK & ~mask;
        while (rest) { int g = __builtin_ctzll(rest); x += xs[g]; rest &= rest - 1; }
        if (base + WB[(size_t)i * 30 + q * 5 + (rq > 4 ? 4 : rq)] - x >= t->thr - 1e-9) return;   /* 1e-9: equal values computed along different orders of addition */
    }
    for (int a = astart[i]; a < astart[i + 1]; a++) {
        int r = ared[a];
        if (q == 5 && rq + r < 4) continue;                 /* cannot happen for different groups (window fact); kept as a guard */
        if (base + 0.5 * r + lb0 >= t->thr) break;          /* arcs are sorted by red; lb0 does not count this arc's red again */
        int j = aj[a], g = grp[j];
        if (mask >> g & 1) continue;
        t->path[depth] = j;
        int q2 = q + 1, rq2 = rq + r; if (q2 == 6) { q2 = 0; rq2 = 0; }
        dfs(t, j, mask | (1ULL << g), base + 0.5 * r + p_[m2[j]] - del[g], depth + 1, q2, rq2);
        if (t->start_over) return;
    }
}

static void prep_walks(void) {
    /* a(i -> j) = red/2 - del[group of j].  T_k[i] = min over walks of at most k arcs from i of sum a + p(end) + se[end];
       H5[i] = min over walks of 1..5 arcs = lower bound of every completion with at most 5 more arcs (walks may repeat a group: a relaxation). */
    double *T = malloc(8 * ns), *N = malloc(8 * ns);
    H5 = malloc(8 * ns);
    for (int i = 0; i < ns; i++) T[i] = p_[m2[i]] + se[i];
    for (int k = 1; k <= 5; k++) {
        #pragma omp parallel for schedule(static)
        for (int i = 0; i < ns; i++) {
            double b = 1e300;
            for (int a = astart[i]; a < astart[i + 1]; a++) { double v = 0.5 * ared[a] - del[grp[aj[a]]] + T[aj[a]]; if (v < b) b = v; }
            if (k == 5) H5[i] = b;
            else { double e = p_[m2[i]] + se[i]; N[i] = b < e ? b : e; }
        }
        if (k < 5) { double *x = T; T = N; N = x; }
    }
    free(T); free(N);
}

/* Walk bound with the window fact inside (README.md, "Chains").  A completion of a chain from state i, with q arcs and red sum r in the
   open window of the chain (windows of 6 arcs counted from the first arc of the chain), is a walk i -> j1 -> ... -> jk (k >= 1) in which
   every completed window has red >= 4 (window fact, different groups).  Its cost next to "cost so far - p(i)" is
       sum over its arcs (red/2 - del[group of the target]) + p(end) + se[end].
   WB[(i, q, min(r, 4))] = the minimum of this over all such walks when the walk may repeat groups and every prize is capped at CAP = 1/3.
   With the cap a closed walk in (state, q, r) has 6 t arcs, pays red/2 >= 2 t and collects <= 2 t: no negative cycle, the minimum exists.
   The prizes above the cap are added back as XS(mask) = sum over the groups not yet used of max(del - CAP, 0), each at most once.
   So for every completion: cost >= WB[i, q, r] - XS(mask).  Bellman-Ford sweeps until nothing changes (at most 47 arcs are ever needed). */
static double CAP = 1.0 / 3.0;   /* env CPR_CAP: another cap; above 1/3 the sweeps may not settle, then 47 sweeps = walks of at most 47 arcs, still a bound */
static int WBSWEEPS;
static void prep_wb(void) {
    size_t n = (size_t)ns * 30;
    double *A = malloc(8 * n), *Bf = malloc(8 * n);
    double *pe = malloc(8 * (size_t)ns), *dc = malloc(8 * 64);
    for (int g = 0; g < ng; g++) { dc[g] = del[g] < CAP ? del[g] : CAP; xs[g] = del[g] > CAP ? del[g] - CAP : 0.0; }
    for (int i = 0; i < ns; i++) pe[i] = se[i] > 1e29 ? 1e30 : p_[m2[i]] + se[i];

    for (size_t k = 0; k < n; k++) A[k] = 1e30;
    int sweep = 0, changed = 1;
    while (changed && sweep < 47) {
        changed = 0; sweep++;
        #pragma omp parallel for schedule(dynamic, 256) reduction(|:changed)
        for (int i = 0; i < ns; i++) {
            double best[30]; for (int k = 0; k < 30; k++) best[k] = 1e30;
            for (int a = astart[i]; a < astart[i + 1]; a++) {
                int j = aj[a], r = ared[a]; double step = 0.5 * r - dc[grp[j]]; double endj = pe[j];
                const double *Aj = A + (size_t)j * 30;
                for (int q = 0; q < 6; q++) for (int rq = 0; rq < 5; rq++) {
                    int r2 = rq + r; if (r2 > 4) r2 = 4;
                    if (q == 5 && r2 < 4) continue;
                    int q2 = q + 1; if (q2 == 6) { q2 = 0; r2 = 0; }
                    double nx = Aj[q2 * 5 + r2]; if (endj < nx) nx = endj;
                    double v = step + nx;
                    if (v < best[q * 5 + rq]) best[q * 5 + rq] = v;
                }
            }
            double *Bi = Bf + (size_t)i * 30; const double *Ai = A + (size_t)i * 30;
            for (int k = 0; k < 30; k++) { Bi[k] = best[k]; if (best[k] < Ai[k] - 1e-12) changed = 1; }
        }
        double *x = A; A = Bf; Bf = x;
    }
    WBSWEEPS = sweep;
    WB = A; free(Bf); free(pe); free(dc);
}

static int cmpd(const void *a, const void *b) { double x = del[*(const int *)a], y = del[*(const int *)b]; return x > y ? -1 : x < y ? 1 : 0; }

int main(int argc, char **argv) {
    if (argc < 8) { fprintf(stderr, "cpr GRAPH DUALS OUT thr mode nodelimit threads\n"); return 2; }
    FILE *f = fopen(argv[1], "rb"); if (!f) return 3;
    int h[3]; fread(h, 4, 3, f); ns = h[0]; ng = h[1]; na = h[2];
    grp = malloc(ns); m2 = malloc(ns); astart = malloc(4 * (ns + 1)); aj = malloc(4LL * na); ared = malloc(na);
    fread(grp, 1, ns, f); fread(m2, 1, ns, f); fread(astart, 4, ns + 1, f); fread(aj, 4, na, f); fread(ared, 1, na, f); fclose(f);
    sa = malloc(8 * ns); se = malloc(8 * ns);
    f = fopen(argv[2], "rb"); if (!f) return 4;
    fread(gam, 8, ng, f); fread(sa, 8, ns, f); fread(se, 8, ns, f); fclose(f);
    THR = atof(argv[4]); MODE = atoi(argv[5]); int NOLB = MODE == 2; if (NOLB) MODE = 0;   /* mode 2 = mode 0 without the lower-bound searches */ NLIM = atoll(argv[6]); int nth = atoi(argv[7]);
    for (int k = 0; k < 256; k++) p_[k] = 0.5 * k;
    for (int g = 0; g < ng; g++) { del[g] = gam[g] - 20.0; ord[g] = g; Eg[g] = 1e300; }
    qsort(ord, ng, sizeof(int), cmpd);
    for (int i = 0; i < ns; i++) { double e = p_[m2[i]] + se[i]; if (e < Eg[grp[i]]) Eg[grp[i]] = e; }
    omp_set_num_threads(nth);
    prep_walks();
    if (getenv("CPR_CAP")) CAP = atof(getenv("CPR_CAP"));
    if (!getenv("CPR_NOWB")) { prep_wb(); for (int g = 0; g < ng; g++) if (xs[g] > 0) XMASK |= 1ULL << g; }
    FILE *fo = fopen(argv[3], "wb"); if (!fo) return 5;
    char nlb[1100]; snprintf(nlb, sizeof nlb, "%s.lb", argv[3]);
    FILE *flb = fopen(nlb, "wb"); if (!flb) return 6;
    long long tot_nodes = 0, tot_out = 0; int nover = 0; double gbest = 1e300;
    omp_set_num_threads(nth);
    #pragma omp parallel
    {
        T *t = calloc(1, sizeof(T));
        char nm[1024]; snprintf(nm, sizeof nm, "%s.t%d", argv[3], omp_get_thread_num());
        if (MODE == 1) t->f = fopen(nm, "wb");
        #pragma omp for schedule(dynamic, 8)
        for (int i = 0; i < ns; i++) {
            if (sa[i] > 1e200) continue;
            t->best = 1e300; t->bl = 0; t->thr = THR; t->start_over = 0; long long n0 = t->nodes; t->nodes = 0;
            t->path[0] = i;
            double C0 = sa[i] + (m2[i] + 12.0) - gam[grp[i]];
            dfs(t, i, 1ULL << grp[i], C0, 1, 0, 0);
            long long used = t->nodes; t->nodes = n0 + used;
            int was_over = t->start_over; double lbv = 0;
            if (was_over && MODE == 0 && !NOLB) {
                /* the node limit was hit: a valid lower bound of this start's value instead.  Searches with rising thresholds
                   t (each from scratch, each within the node limit): a search that ends without a chain below t proves value >= t;
                   one that ends with a chain below t gives the exact value. */
                double sb = t->best; int sl = t->bl; int sp[64]; memcpy(sp, t->bpath, 4 * (sl > 0 ? sl : 1));
                double l0, f0, l1 = lbext(1ULL << grp[i], 0, 0, &l0, &f0);
                double l2 = H5[i] < f0 ? H5[i] : f0; if (l2 > l1) l1 = l2;
                lbv = C0 - p_[m2[i]] + l1; if (C0 + se[i] < lbv) lbv = C0 + se[i];
                for (double tt = lbv + LBSTEP; ; tt += LBSTEP) {
                    if (tt > THR) tt = THR;
                    t->best = 1e300; t->bl = 0; t->thr = tt; t->start_over = 0; t->nodes = 0;
                    dfs(t, i, 1ULL << grp[i], C0, 1, 0, 0);
                    long long u2 = t->nodes; t->nodes = n0 + used + u2; used += u2;
                    if (t->start_over) break;
                    if (t->bl > 0) { lbv = t->best; sb = t->best; sl = t->bl; memcpy(sp, t->bpath, 4 * sl); was_over = 0; break; }   /* exact */
                    lbv = tt;
                    if (tt >= THR) { was_over = 0; sl = 0; break; }                                                                 /* no chain below THR: exact */
                }
                t->best = sb; t->bl = sl; memcpy(t->bpath, sp, 4 * (sl > 0 ? sl : 1));
            }
            #pragma omp critical
            {
                if (was_over) { nover++; if (MODE == 0 && !NOLB) { fwrite(&i, 4, 1, flb); fwrite(&lbv, 8, 1, flb); } }
                if (MODE == 0 && t->bl > 0) {
                    fwrite(&t->best, 8, 1, fo); fwrite(&t->bl, 4, 1, fo); fwrite(t->bpath, 4, t->bl, fo); tot_out++;
                    if (t->best < gbest) gbest = t->best;
                }
            }
        }
        #pragma omp critical
        { tot_nodes += t->nodes; tot_out += t->nout; }
        if (t->f) fclose(t->f);
    }
    fclose(fo); fclose(flb);
    printf("cpr: nodes %lld, records %lld, starts over the node limit %d, best %.6f, walk bound sweeps %d\n", tot_nodes, tot_out, nover, gbest > 1e200 ? 0.0 : gbest, WBSWEEPS);
    return 0;
}
