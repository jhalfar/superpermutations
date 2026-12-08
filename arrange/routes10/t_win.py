"""t_win.py DAT.npz [--bud B] - the window fact that cpr.c uses, recomputed from the data file of prep.py.

For a link x -> y between a state i (exit x) and a state j (entry y) of two groups:
    red(i, j) = 2 (W - 8) + (M_i - 12) + (M_j - 12)        (quarter letters).
Claim: red >= 0 on every listed pair, and every chain of 7 different groups (6 links) has a red sum of at least 4.
Method: depth-first search from every state over the state arcs with red <= B (default 3), carrying the red sum and
the list of groups; a path of 7 different groups with sum <= B refutes the claim.  States: slack 2 and every loop;
links: all small-small links with W <= 12 in the data file (a superset of the links the chains may use).
Prints the number of paths of each length with sum <= B.

Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE.
"""
import sys
import time
import numpy as np

t0 = time.time()
log = lambda *x: print(*x, "[%.0fs]" % (time.time() - t0), flush=True)
a = sys.argv
z = np.load(a[1])
BUD = int(a[a.index("--bud") + 1]) if "--bud" in a else 3
st_g, st_y, st_x, st_c = z["st_o"], z["st_y"], z["st_x"], z["st_c"].astype(np.int64)
lx, ly, lw = z["la"], z["lb"], z["lw"].astype(np.int64)
ns = len(st_g)
# state arcs i -> j for every link (exit of i = x, entry of j = y), kept when red <= BUD
ox = np.argsort(st_x, kind="stable"); sxs = st_x[ox]
oy = np.argsort(st_y, kind="stable"); sys_ = st_y[oy]
MOUT = np.full(int(max(lx.max(), ly.max(), st_x.max(), st_y.max())) + 1, 99, np.int64); MIN_ = MOUT.copy()
np.minimum.at(MOUT, st_x, st_c); np.minimum.at(MIN_, st_y, st_c)
lowest = 2 * (lw - 8) + (MOUT[lx] - 12) + (MIN_[ly] - 12)          # the smallest red any pair of states can have on this link
log("links W <= 12: %d; smallest possible red over all links %d (must be >= 0)" % (len(lx), int(lowest.min())))
assert lowest.min() >= 0
k = lowest <= BUD
lx, ly, lw = lx[k], ly[k], lw[k]
lo1 = np.searchsorted(sxs, lx, "left"); hi1 = np.searchsorted(sxs, lx, "right")
lo2 = np.searchsorted(sys_, ly, "left"); hi2 = np.searchsorted(sys_, ly, "right")
c1 = hi1 - lo1; c2 = hi2 - lo2; tot = c1 * c2
li = np.repeat(np.arange(len(lx)), tot)
off = np.arange(int(tot.sum())) - np.repeat(np.cumsum(tot) - tot, tot)
ai = ox[lo1[li] + off // c2[li]]; aj = oy[lo2[li] + off % c2[li]]
ar = 2 * (lw[li] - 8) + (st_c[ai] - 12) + (st_c[aj] - 12)
k = ar <= BUD
ai, aj, ar = ai[k], aj[k], ar[k]
log("state arcs with red <= %d: %d by red %s" % (BUD, len(ai), dict(zip(*np.unique(ar, return_counts=True)))))
o_ = np.argsort(ai, kind="stable"); ai, aj, ar = ai[o_], aj[o_], ar[o_]
start = np.searchsorted(ai, np.arange(ns + 1))
gl = st_g.tolist(); ajl = aj.tolist(); arl = ar.tolist(); stl = start.tolist()
cnt = [0] * 8
worst = [99] * 8
stack_max = 0


def dfs(i, used, s, depth):
    cnt[depth] += 1
    if s < worst[depth]:
        worst[depth] = s
    if depth == 7:
        return
    for k_ in range(stl[i], stl[i + 1]):
        j = ajl[k_]; g = gl[j]
        if (used >> g) & 1:
            continue
        s2 = s + arl[k_]
        if s2 > BUD:
            continue
        dfs(j, used | (1 << g), s2, depth + 1)


for i in range(ns):
    if stl[i + 1] > stl[i]:
        dfs(i, 1 << gl[i], 0, 1)
for L in range(1, 8):
    log("chains of %d different groups with red sum <= %d: %d%s" % (L, BUD, cnt[L], (", smallest sum %d" % worst[L]) if cnt[L] else ""))
log("RESULT every chain of 7 different groups has a red sum >= %d (slack 2, W <= 12): %s" % (BUD + 1, "TRUE" if cnt[7] == 0 else "FALSE, smallest %d" % worst[7]))
log("END (done)")
