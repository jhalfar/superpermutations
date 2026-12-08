"""prep.py BASE.txt OUT.npz [--start PKL] [--cache DIR] [--slack 2] [--wsb 6] [--wbb 4] - the data of an n = 10 base word for
the route model: the states of every group (slack 2 and every loop), the small-small links with W <= 12 and their
excess, the small-big and big-small links with W <= --wsb, the big-big links with W <= --wbb.  Written once so that
the master, the fixing, the search and the pricer read the same arrays.  README.md, "The data".

BASE.txt is the base word of reproduce/ (tools/geng.py on selections/n10-selection.txt).  The groups, their exact
tables M_g[y, x] and the joins come from agm.py and the modules of arrange/.  --start PKL (a dict with the order and
the states of a plan, as search.py writes it) stores that plan in the data file, for the controls.  --cache DIR keeps
the traversal tables of the groups between runs.

Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE.
"""
import os
import sys
import time
import pickle
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import agm  # noqa: E402

a = sys.argv
opt = lambda k, dflt, f=int: f(a[a.index(k) + 1]) if k in a else dflt
t0 = time.time()
log = lambda *x: print(*x, "[%.0fs]" % (time.time() - t0), flush=True)
base, out = a[1], a[2]
SL, WSSX, WSB, WBB = opt("--slack", 2), 12, opt("--wsb", 6), opt("--wbb", 4)
INF = 1e9
cache = opt("--cache", None, str)
M = agm.Model(base, cap=7, seed=1, cache=cache, log=lambda *x: None)
F, T = M.F, M.T
V = F.V
NO, NG = M.NO, M.NG
CUTS = [np.asarray(c, np.int64) for c in M.cuts]
obj = np.full(V + 1, -1, np.int64)
for o, c in enumerate(CUTS):
    obj[c] = o
obj[V] = NO
D = np.zeros(V + 1); D[:V] = F.D
issm = np.zeros(V + 1, bool); issm[:V] = (obj[:V] >= 0) & (obj[:V] < NG)
SC = np.nonzero(issm[:V])[0]; BC = np.nonzero(obj[:V] >= NG)[0]
st_o, st_y, st_x, st_c = [], [], [], []
MOUT = np.full(V + 1, INF); MIN_ = np.full(V + 1, INF)
for g in range(NG):
    cu = CUTS[g]; Mg = np.where(M.M[g] >= 5000, INF, M.M[g].astype(np.float64))
    sel = (Mg <= Mg.min() + SL) | (np.eye(len(cu), dtype=bool) & (Mg < INF))
    yy, xx = np.nonzero(sel)
    st_o.append(np.full(len(yy), g)); st_y.append(cu[yy]); st_x.append(cu[xx]); st_c.append(Mg[yy, xx])
    Ms = np.where(sel, Mg, INF)
    MOUT[cu] = Ms.min(axis=0); MIN_[cu] = Ms.min(axis=1)
st_o, st_y, st_x, st_c = [np.concatenate(z) for z in (st_o, st_y, st_x, st_c)]
lab = obj[:V].copy()
la, lb, lw = T.pairs(SC, SC, WSSX, lab=lab)
exc = (lw - 8) + (MOUT[la] - 12) + (MIN_[lb] - 12)
log("states %d; small-small links W <= 12: %d; by excess %s" % (len(st_o), len(la), dict(zip(*np.unique(exc[exc <= 8], return_counts=True)))))
a1, b1, w1 = T.pairs(SC, BC, WSB, lab=lab)
a2, b2, w2 = T.pairs(BC, SC, WSB, lab=lab)
a3, b3, w3 = T.pairs(BC, BC, WBB, lab=lab)
log("small-big %d, big-small %d, big-big %d" % (len(a1), len(a2), len(a3)))
extra = {}
if "--start" in a:
    sp0 = pickle.load(open(opt("--start", "", str), "rb"))
    pc0 = np.array([(o, int(M.cuts[o][s_[0]]), int(M.cuts[o][s_[1]])) for o, s_ in zip(sp0["order"], sp0["states"])], np.int64)
    pw = np.array([float(F.W(int(x1), int(y2))) for (o1, y1, x1), (o2, y2, x2) in zip(pc0[:-1], pc0[1:])])
    extra = dict(plan=pc0, plan_w=pw, plan_val=np.array(float(sp0.get("val", -1))))
    log("start plan: %d objects, value %s" % (len(pc0), sp0.get("val")))
np.savez(out, st_o=st_o, st_y=st_y, st_x=st_x, st_c=st_c, la=la, lb=lb, lw=lw.astype(np.int8), exc=exc.astype(np.int8),
         a1=a1, b1=b1, w1=w1.astype(np.int8), a2=a2, b2=b2, w2=w2.astype(np.int8), a3=a3, b3=b3, w3=w3.astype(np.int8),
         obj=obj, D=D, V=V, NG=NG, NO=NO, base_const=M.B.base_const, baselen=M.baselen, **extra)
log("END (done)")
