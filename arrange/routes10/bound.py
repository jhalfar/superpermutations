"""bound.py DAT.npz OUT_PREFIX --m LO[:HI] --duals A [--duals2 B --theta T] [options] - one bound search of the route model:
the Lagrangian bound sum gam + sum tau + cheapest route at the prices (1 - T) A + T B.
A, B: a prices file (prices/*.json, or a .lp.pkl of master.py / bound.py) or a .pool.pkl of master.py (its centre).  Valid
for every price vector (README.md, "The bound"): start states over the node limit carry proved lower bounds.  Writes
OUT.lp.pkl (gam, tau, lb, sig).
  --xnodes N (1000000)  --threads N (4)  --xbud --wsb --wbb (4, 6, 3)  --cpr EXE  --target T (990)

Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE."""
import os, sys, time, pickle
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import route10
a = sys.argv
opt = lambda k, dflt, f=int: f(a[a.index(k) + 1]) if k in a else dflt
t0 = time.time()


def log(*x):
    print(*x, "[%.0fs]" % (time.time() - t0), flush=True)


def duals(fn):
    d = route10.load_duals(fn)
    if "centre" in d:
        return np.array(d["centre"][0], np.float64), np.array(d["centre"][1], np.float64)
    return np.array(d["gam"], np.float64), np.array(d["tau"], np.float64)


dat, out = a[1], a[2]
ms_ = opt("--m", "5", str).split(":"); MLO, MHI = int(ms_[0]), int(ms_[-1])
WSB, WBB, XBUD = opt("--wsb", 6), opt("--wbb", 3), opt("--xbud", 4)
XN = opt("--xnodes", 1000000); TARGET = opt("--target", 990)
gam, tau = duals(opt("--duals", "", str))
th = opt("--theta", 0.0, float)
if "--duals2" in a:
    g2, t2 = duals(opt("--duals2", "", str)); gam = (1 - th) * gam + th * g2; tau = (1 - th) * tau + th * t2
log("bound: %d..%d chains; caps slack 2, merges of excess <= %d, small-big W <= %d, big-big W <= %d; duals %s%s; groups %.4f..%.4f (above 20 1/3: %d groups, sum of the excess %.4f), trails %.3f..%.3f; node limit %d; CPR_CAP %s" % (
    MLO, MHI, XBUD, WSB, WBB, os.path.basename(opt("--duals", "", str)), (" mixed %.3f with %s" % (th, os.path.basename(opt("--duals2", "", str)))) if "--duals2" in a else "",
    gam.min(), gam.max(), int((gam > 20 + 1 / 3 + 1e-9).sum()), float(np.maximum(gam - 20 - 1 / 3, 0).sum()), tau.min(), tau.max(), XN, os.environ.get("CPR_CAP", "-")))
C = route10.load(dat, out, XBUD, WSB, WBB, opt("--threads", 4), opt("--cpr", route10.CPR, str), log)
stages, ah, Fs, tot, lb, over, nd = route10.stage_potentials(C, gam, tau, MLO, MHI, XN)
lbs = lb - 1e-6                                        # tie tolerance of cpr (1e-9 per chain) and float sums
pickle.dump(dict(gam=gam, tau=tau, lb=lbs, exact=over == 0, sig=dict(m=(MLO, MHI), caps=(XBUD, WSB, WBB))), open(out + ".lp.pkl", "wb"))
log("bound search: cheapest route %.6f -> Lagrangian bound %.4f (after a margin of 1e-6); start states over the node limit %d (lower bounds there); %d nodes" % (float(tot.min()), lbs, over, nd))
if lbs > TARGET:
    log("RESULT bound %.4f above %d: no plan <= %d with %d..%d chains inside the caps (COMPUTED: Lagrangian bound of the route model, blocks without a repeated trail, chains without a repeated group)" % (lbs, TARGET, TARGET, MLO, MHI))
else:
    log("RESULT bound %.4f for %d..%d chains: not above %d" % (lbs, MLO, MHI, TARGET))
log("END (done)")
