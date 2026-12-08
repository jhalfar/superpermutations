"""search.py DAT.npz OUT_PREFIX PIECES.pkl [--target 990] [--base BASE.txt] [--xbud 4 --wsb 6 --wbb 3] [--prune [--threads 4
--xnodes 200000]] [--cache DIR] - the complete search over the pieces that fix.py kept, without an integer programme.
README.md, "Fixing and the complete search".  The pieces (chains with a stage, blocks with a stage) are those that can lie
in a plan <= target.  A plan is a route block 0, chain 1, block 1, ..., chain m, block m that uses every group and every
trail once.  Forward search over the stages; a state is (small cut, set of groups used, set of trails used) with the
smallest cost that reaches it.  Chains with the same (entry cut, exit cut, group set) and blocks with the same (source,
target, trail set) are merged (cheapest kept).  The search is complete: it ends with the cheapest route over these pieces
that covers everything once, or with "none".  With --base the route is valued exactly by agm.py and written as a plan
OUT.len<L>.v<V>.plan in the format of tools/trailsearch.c --plan-in.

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


dat, out, pf = a[1], a[2], a[3]
TARGET = opt("--target", 990)
C = route10.load(dat, out, opt("--xbud", 4), opt("--wsb", 6), opt("--wbb", 3), 1, opt("--cpr", route10.CPR, str), log)
pp = pickle.load(open(pf, "rb"))
MLO, MHI = pp["m"]
assert pp["target"] == TARGET, "the pieces were fixed for another target"
FULLG = (1 << C.NG) - 1; FULLT = (1 << C.NB) - 1
# --prune: a state is dropped when (its reduced cost so far + the cheapest rest by the stage values) > target.  The stage values are
# lower bounds of every route that follows (route10.stage_potentials, README.md "The bound"), so no plan <= target is lost; the search stays complete
# for plans <= target (it no longer returns the cheapest route above the target).
PRUNE = "--prune" in a
gam, tau = np.array(pp["gam"], np.float64), np.array(pp["tau"], np.float64)
base = float(gam.sum() + tau.sum()); UB = TARGET + 1e-4 - base
if PRUNE:
    C.threads = opt("--threads", 4)
    stages, ah0, Fs0, tot0, lb0, over0, nd0 = route10.stage_potentials(C, gam, tau, MLO, MHI, opt("--xnodes", 200000))
    log("stage values for pruning: bound %.4f, start states over the node limit %d (lower bounds there)" % (lb0, over0))
    SFX = {}; CY = {}
    for j in range(1, MHI + 1):
        v = np.full(C.nsc, 1e30); np.minimum.at(v, C.sx_id, stages[j]["se"]); SFX[j] = v.tolist()     # cheapest rest after chain j ends at exit cut x
        CY[j] = stages[j]["Cy"].tolist()                                                           # cheapest rest from entry cut y, chain j included
chs = {}                                             # stage -> entry cut -> {(exit cut, group set): (cost, chain)}
for ch, j, c in pp["chains"]:
    gm = 0
    for g in C.st_o[ch].tolist():
        gm |= 1 << int(g)
    d = chs.setdefault(j, {}).setdefault(int(C.sy_id[ch[0]]), {})
    k = (int(C.sx_id[ch[-1]]), gm)
    if k not in d or c < d[k][0]:
        d[k] = (c, ch, c - float(gam[C.st_o[ch]].sum()))
bls = {}                                             # stage -> source (-1 = E) -> {(target, trail set): (cost, block)}
for s_, cu, d_, c, j in pp["blocks"]:
    tm = 0
    for t in C.tb[list(cu)].tolist() if cu else []:
        tm |= 1 << int(t)
    d = bls.setdefault(j, {}).setdefault(s_, {})
    k = (d_, tm)
    if k not in d or c < d[k][0]:
        d[k] = (c, (s_, cu, d_, c), c - (float(tau[C.tb[list(cu)]].sum()) if cu else 0.0))
log("pieces: %d chains -> %d classes (entry cut, exit cut, group set); %d blocks -> %d classes (source, target, trail set); %d..%d chains, target %d" % (
    len(pp["chains"]), sum(len(d) for st in chs.values() for d in st.values()), len(pp["blocks"]), sum(len(d) for st in bls.values() for d in st.values()), MLO, MHI, TARGET))
# states after block j: (entry cut y, gmask, tmask) -> (cost, back pointer)
cur = {}
for (d_, tm), (c, blk, rc) in bls.get(0, {}).get(-1, {}).items():
    if d_ >= 0:
        cur[(d_, 0, tm)] = (c, None, blk, rc)
best = None
for j in range(1, MHI + 1):
    mid = {}                                         # after chain j: (exit cut, gmask, tmask)
    for (y, gm, tm), rec in cur.items():
        for (x, g2), (c, ch, rc) in chs.get(j, {}).get(y, {}).items():
            if gm & g2:
                continue
            r2 = rec[3] + rc
            if PRUNE and r2 + SFX[j][x] > UB:
                continue
            k = (x, gm | g2, tm); v = rec[0] + c
            if k not in mid or v < mid[k][0]:
                mid[k] = (v, (y, gm, tm, j - 1), ch, r2)
    nxt = {}
    nend = 0
    for (x, gm, tm), rec in mid.items():
        for (d_, t2), (c, blk, rc) in bls.get(j, {}).get(x, {}).items():
            if tm & t2:
                continue
            v = rec[0] + c; r2 = rec[3] + rc
            if PRUNE and d_ >= 0 and r2 + CY[j + 1][d_] > UB:
                continue
            if d_ < 0:
                if gm == FULLG and (tm | t2) == FULLT:
                    nend += 1
                    if best is None or v < best[0]:
                        best = (v, (x, gm, tm, j), blk)
                continue
            k = (d_, gm, tm | t2)
            if k not in nxt or v < nxt[k][0]:
                nxt[k] = (v, (x, gm, tm, j), blk, r2)
    log("stage %d: %d states before the chain, %d after the chain, %d after the block; complete routes that end here: %d" % (j, len(cur), len(mid), len(nxt), nend))
    hist = globals().setdefault("hist", {}); hist[("c", j)] = mid; hist[("b", j)] = nxt; hist[("b", 0)] = hist.get(("b", 0), cur) if j > 1 else cur
    cur = nxt
if best is None:
    log("RESULT no route over these pieces covers every group and every trail once: no plan <= %d with %d..%d chains inside the caps (COMPUTED: complete search over the fixed pieces)" % (TARGET, MLO, MHI))
    log("END (none)"); sys.exit(0)
# rebuild the cheapest complete route
v, ptr, blk = best
pieces = [blk]
while ptr is not None:
    x, gm, tm, j = ptr
    rec = hist[("c", j)][(x, gm, tm)]; pieces.append(rec[2])
    y, gm0, tm0, jb = rec[1]
    rec = hist[("b", jb)][(y, gm0, tm0)]; pieces.append(rec[2]); ptr = rec[1]
pieces = pieces[::-1]
order = []
for q, pc in enumerate(pieces):
    order += [int(C.obj[C.blist[b_]]) for b_ in pc[1]] if q % 2 == 0 else [int(g) for g in C.st_o[pc]]
log("cheapest complete route over the pieces: value %.0f; chains of %s groups; order %s" % (v, [len(pc) for q, pc in enumerate(pieces) if q % 2], order))
pickle.dump(dict(order=order, val=v), open("%s.v%d.route.pkl" % (out, int(round(v))), "wb"))
if v > TARGET + 0.5:
    log("RESULT the cheapest complete route over the fixed pieces costs %.0f > %d: no plan <= %d with %d..%d chains inside the caps (COMPUTED)" % (v, TARGET, TARGET, MLO, MHI))
    log("END (none below the target)"); sys.exit(0)
if "--base" in a:
    import agm  # noqa: E402
    M = agm.Model(opt("--base", "", str), cap=7, seed=1, cache=opt("--cache", None, str), log=lambda *x: None)
    v2, st, ev, L = M.solve_order(order)
    log("PLAN valued exactly for its order: %d, length %d" % (v2, L))
    M.write_plan(ev, "%s.len%d.v%d.plan" % (out, L, v2), M.baselen)
    pickle.dump(dict(order=order, states=st, ev=ev, val=v2, length=L), open("%s.len%d.v%d.pkl" % (out, L, v2), "wb"))
    log("RESULT plan of 2 cost %d written: %s.len%d.v%d.plan" % (v2, out, L, v2))
log("END (plan found)")
