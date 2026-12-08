"""master.py DAT.npz OUT_PREFIX --m LO[:HI] [options] - the route master at n = 10: good prices for the Lagrangian bound
of the route model.  Model, validity, caps: README.md, "The model", "The bound", "The master".

A route = E -> block -> chain 1 -> block -> ... -> chain m -> block -> E with LO <= m <= HI (a chain = states of different
groups joined by listed small-small links; a block = 0 to 14 big cuts with all its links).  A plan of class A is a route in which
every group and every big trail occurs once.  Master: the pieces of routes with their position (stage) as columns; rows: every
group once, every trail once, flow at (small cut, stage), one block from E, one to E.  Its LP is the LP over convex mixes of
routes (the stages make every flow a mix of routes with LO..HI chains: no closed loops of chains and blocks).
Pricing = the cheapest route under the duals gam (groups), tau (trails): backward pass over the stages, each stage one call of
cpr (cheapest chain per start state, a group at most once per chain, exact when no start state hits the node limit) and one
shortest-path pass over the big cuts.  Bound of a round (Lagrangian, valid for ANY gam, tau):
      L = sum gam + sum tau + cheapest route          (start states over the node limit carry proved lower bounds).
The LP (Gurobi) only proposes the prices; every bound is computed by the route search, never taken from the LP value.

  --xbud B (4)  --wsb W (6)  --wbb W (3)  --target T (990)  --threads N (4)
  --nodes N (2000)  node limit per start state of the heuristic rounds; --xnodes N (1000000) of the exact rounds
  --routes R (300 per round)  --alpha A (0.7: routes are priced at A * centre + (1 - A) * LP duals; centre = best duals seen)
  --center FILE (duals to start from: a prices file or a .lp.pkl)  --xevery N (20: an exact search at the centre every N rounds, for a valid bound)  --gu --gl --tu (dual box 21, 19.5, 6; stand-in columns, removed when they bind at the end)
  --keepbox (the dual box stays to the end: the bound is then the best over duals inside the box; with --gu 20.333333 no group has a
   prize above 1/3 and cpr's walk bound is sharp)
  --rounds R (400)  --tl SECONDS (10000)  --resume (OUT.pool.pkl)  stop file OUT.STOP  --cpr EXE  --simplex
Output: OUT.lp.pkl (duals, bound), OUT.pool.pkl (pieces).

Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE.
"""
import os
import sys
import time
import pickle
import numpy as np
import gurobipy as gp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import route10  # noqa: E402

a = sys.argv
opt = lambda k, dflt, f=int: f(a[a.index(k) + 1]) if k in a else dflt
t0 = time.time()


def log(*x):
    print(*x, "[%.0fs]" % (time.time() - t0), flush=True)


dat, out = a[1], a[2]
ms_ = opt("--m", "5", str).split(":")
MLO, MHI = int(ms_[0]), int(ms_[-1])
TARGET = opt("--target", 990); THR = opt("--threads", 4)
WSB, WBB, XBUD = opt("--wsb", 6), opt("--wbb", 3), opt("--xbud", 4)
NODES = opt("--nodes", 2000); XNODES = opt("--xnodes", 1000000); NROUTE = opt("--routes", 300); ROUNDS = opt("--rounds", 400); TL = opt("--tl", 10000)
log("master: routes with %d..%d chains, target %d; caps slack 2, small-small W <= 8 + merges W 9-12 of excess <= %d, small-big W <= %d, big-big W <= %d" % (MLO, MHI, TARGET, XBUD, WSB, WBB))
C = route10.load(dat, out, XBUD, WSB, WBB, THR, opt("--cpr", route10.CPR, str), log)
NG, NB, ns, nsc = C.NG, C.NB, C.ns, C.nsc

# ---------------------------------------------------------------- pools: pieces with their stage
pool, pcost, pidx = [], [], {}            # (chain states, stage j = 1..HI)
bpool, bidx = [], {}                      # (src, cuts, dst, cost, stage j = chains before it, 0..HI)


def add_chain(ch, j):
    key = (tuple(int(v) for v in ch), j)
    if key in pidx:
        return 0
    pidx[key] = len(pool); pool.append(key); pcost.append(route10.chain_cost(C, key[0]))
    return 1


def add_block(blk, j):
    key = (blk[0], blk[1], blk[2], j)
    if key in bidx or len(set(C.tb[list(blk[1])].tolist())) < len(blk[1]):      # (a block with a trail twice is never added)
        return 0
    assert not (blk[0] < 0 and blk[2] < 0) and (blk[0] < 0) == (j == 0) and (blk[2] >= 0 or j >= MLO) and (blk[2] < 0 or j < MHI)
    bidx[key] = len(bpool); bpool.append((blk[0], blk[1], blk[2], blk[3], j))
    return 1


pch, pbl, pv = route10.plan_pieces(C)
if pch is not None:
    log("start plan: %d chains of %s groups (cost %d), %d blocks of %s trails (cost %.0f): value %.0f (pickle %.0f)" % (len(pch), [len(c) for c in pch],
        sum(route10.chain_cost(C, c) for c in pch), len(pbl), [len(b[1]) for b in pbl], sum(b[3] for b in pbl), sum(route10.chain_cost(C, c) for c in pch) + sum(b[3] for b in pbl), pv))
plan_in = pch is not None and MLO <= len(pch) <= MHI
if "--resume" in a and os.path.exists(out + ".pool.pkl"):
    pp = pickle.load(open(out + ".pool.pkl", "rb"))
    for ch, j in pp["chains"]:
        add_chain(ch, j)
    if "centre" in pp and "--center" not in a:
        pickle.dump(dict(gam=pp["centre"][0], tau=pp["centre"][1]), open(out + ".centre.pkl", "wb"))
        a += ["--center", out + ".centre.pkl"]
    for b in pp["blocks"]:
        add_block(tuple(b[:4]), b[4])
    log("resumed: %d chains, %d blocks" % (len(pool), len(bpool)))
elif plan_in:
    for j, c in enumerate(pch):
        add_chain(c, j + 1)
    for j, b in enumerate(pbl):
        add_block(b, j)

# ---------------------------------------------------------------- the LP
env = gp.Env(empty=True)
env.setParam("OutputFlag", 0)
env.start()
m = gp.Model(env=env)
m.Params.Threads = THR
if "--simplex" not in a:                              # barrier without crossover: central duals; every bound is computed here, not by Gurobi
    m.Params.Method = 2; m.Params.Crossover = 0
cG = [m.addConstr(gp.LinExpr() == 1.0) for _ in range(NG)]
cT = [m.addConstr(gp.LinExpr() == 1.0) for _ in range(NB)]
cS = m.addConstr(gp.LinExpr() == 1.0); cZ = m.addConstr(gp.LinExpr() == 1.0)
# stand-in columns (a dual box; they make the LP a relaxation, the Lagrangian bound does not use the LP value)
GU, GL, TU = opt("--gu", 21.0, float), opt("--gl", 19.5, float), opt("--tu", 6.0, float)
art = []
for c in cG:
    art.append(m.addVar(lb=0.0, obj=GU, column=gp.Column([1.0], [c]))); art.append(m.addVar(lb=0.0, obj=-GL, column=gp.Column([-1.0], [c])))
for c in cT:
    art.append(m.addVar(lb=0.0, obj=TU, column=gp.Column([1.0], [c]))); art.append(m.addVar(lb=0.0, obj=0.0, column=gp.Column([-1.0], [c])))
art.append(m.addVar(lb=0.0, obj=0.0, column=gp.Column([1.0, 1.0], [cS, cZ])))        # an empty route (only with the stand-ins)
cX, cY = {}, {}
cvar, bvar = [], []


def row(dct, k):
    if k not in dct:
        dct[k] = m.addConstr(gp.LinExpr() == 0.0)
    return dct[k]


def sync():
    for k in range(len(cvar), len(pool)):
        ch, j = pool[k]
        cha = np.array(ch)
        rws = [cG[int(g)] for g in C.st_o[cha]] + [row(cY, (int(C.sy_id[ch[0]]), j)), row(cX, (int(C.sx_id[ch[-1]]), j))]
        cvar.append(m.addVar(lb=0.0, obj=pcost[k], column=gp.Column([1.0] * len(ch) + [-1.0, 1.0], rws)))
    for k in range(len(bvar), len(bpool)):
        s_, cu, d_, c_, j = bpool[k]
        cf, rws = [], []
        if cu:
            for t, n_ in zip(*np.unique(C.tb[list(cu)], return_counts=True)):
                cf.append(float(n_)); rws.append(cT[int(t)])
        cf.append(-1.0 if s_ >= 0 else 1.0); rws.append(row(cX, (s_, j)) if s_ >= 0 else cS)
        cf.append(1.0); rws.append(row(cY, (d_, j + 1)) if d_ >= 0 else cZ)
        bvar.append(m.addVar(lb=0.0, obj=c_, column=gp.Column(cf, rws)))
    m.update()


def routes(gam, tau, lpv_, nodes, heur=True):
    """the stage pass, then the routes below lpv_ (at most NROUTE, one per first entry cut) added as pieces at every stage they fit"""
    stages, ah, Fs, tot, lb, over, nd = route10.stage_potentials(C, gam, tau, MLO, MHI, nodes, heur)
    base = float(gam.sum() + tau.sum())
    bpos = np.full(nsc, route10.POS)
    nrt = nch = nbk = 0; desc = None
    for y in np.argsort(tot)[:NROUTE].tolist():
        if base + tot[y] >= lpv_ - 1e-6:
            break
        nrt += 1
        nbk += add_block(route10.trace_in(C, y, ah, Fs, bpos, 0.0, tau), 0)
        j = 1; yy = y; d_ = []
        while True:
            st = stages[j]
            if int(st["best"][yy]) not in st["path"]:      # a start state known only by a lower bound and without a chain found
                break
            ch = st["path"][int(st["best"][yy])]
            d_.append(len(ch))
            for jj in range(1, MHI + 1):
                nch += add_chain(ch, jj)
            blk = route10.trace_out(C, int(C.sx_id[ch[-1]]), st["bh"], st["Hs"], st["al"], st["pres"], st["ep"], tau)
            for jj in (range(max(MLO, 1), MHI + 1) if blk[2] < 0 else range(1, MHI)):
                nbk += add_block(blk, jj)
            if blk[2] < 0:
                break
            yy = blk[2]; j += 1
        if desc is None:
            desc = d_
    return lb, over, nd, nrt, nch, nbk, desc


sync()
if plan_in and "--resume" not in a:
    m.optimize()
    log("CHECK positive control: the LP on the start plan's pieces alone (with the stand-in columns): %.4f (the plan's value %.0f)" % (m.ObjVal, pv))
best_lb = -1e18; done = False; lpv = None
ALPHA = opt("--alpha", 0.7, float); XEVERY = opt("--xevery", 20)
# stability centre: the duals with the best route value seen (a heuristic value unless the search was exact)
if "--center" in a:
    cc = route10.load_duals(opt("--center", "", str)); gc_, tc_ = np.array(cc["gam"]), np.array(cc["tau"])
else:
    gc_, tc_ = np.full(NG, 20.0 + 1.0 / 3), np.full(NB, 1.5)
if "--keepbox" in a:
    gc_ = np.minimum(gc_, GU)                         # the centre inside the box (cpr's ties need prizes <= 1/3 exactly)
r_ = routes(gc_, tc_, 1e30, NODES)
Lc = r_[0]
log("centre: cheapest route %s%.4f, chains of %s groups; added %d chains, %d blocks" % ("" if r_[1] == 0 else "(not a bound) ", r_[0], r_[6], r_[4], r_[5]))
sync()


def exact_at(g_, t_, lpv_, what):
    global best_lb
    ts_ = time.time()
    r = routes(g_, t_, lpv_, XNODES, False)
    ok = True                                            # valid in every case: start states over the node limit carry proved lower bounds
    if r[0] > best_lb:
        best_lb = r[0]
        pickle.dump(dict(gam=g_, tau=t_, lb=r[0], lpv=lpv_, exact=True, sig=dict(m=(MLO, MHI), caps=(XBUD, WSB, WBB))), open(out + ".lp.pkl", "wb"))
    log("  bound search at %s: %.4f, chains of %s groups (%d nodes, %.0f s%s); added %d chains, %d blocks; best valid bound %.4f" % (what, r[0], r[6], r[2], time.time() - ts_,
        "" if r[1] == 0 else ", node limit %d hit at %d starts: lower bounds there" % (XNODES, r[1]), r[4], r[5], best_lb))
    return r, ok


alpha = ALPHA; lastx = -1
for rnd in range(ROUNDS):
    ts = time.time()
    m.optimize()
    if m.Status != 2:
        log("LP status %d in round %d" % (m.Status, rnd)); break
    lpv = m.ObjVal; tlp = time.time() - ts
    amass = float(sum(v.X for v in art)) if art else 0.0
    gam = np.array([c.Pi for c in cG]); tau = np.array([c.Pi for c in cT])
    gs = alpha * gc_ + (1 - alpha) * gam; tsm = alpha * tc_ + (1 - alpha) * tau
    ts = time.time()
    lb, over, nd, nrt, nch, nbk, desc = routes(gs, tsm, lpv, NODES)
    tpr = time.time() - ts
    moved = lb > Lc
    if moved:
        gc_, tc_, Lc = gs, tsm, lb
    sync()
    log("round %d: LP %.4f (%.1f s), stand-ins %.3f; pieces %d chains %d blocks, cut rows %d; LP duals groups %.3f..%.3f trails %.2f..%.2f; smoothing %.2f: cheapest route %.4f (heuristic, node limit %d hit at %d starts), chains of %s groups, %.0f s; centre %.4f%s; added %d routes: %d chains, %d blocks; best valid bound %.4f" % (
        rnd, lpv, tlp, amass, len(pool) - nch, len(bpool) - nbk, len(cX) + len(cY), gam.min(), gam.max(), tau.min(), tau.max(), alpha, lb, NODES, over, desc, tpr, Lc, " (moved)" if moved else "",
        nrt, nch, nbk, best_lb))
    pickle.dump(dict(chains=pool, blocks=bpool, centre=(gc_, tc_, Lc)), open(out + ".pool.pkl.tmp", "wb")); os.replace(out + ".pool.pkl.tmp", out + ".pool.pkl")
    new = nch + nbk
    stop = os.path.exists(out + ".STOP") or time.time() - t0 > TL
    if new == 0 and alpha > 0:
        alpha = 0.0                                   # nothing below the LP at the smoothed duals: price at the LP duals
        continue
    alpha = ALPHA
    if new == 0 or rnd - lastx >= XEVERY or stop:     # exact search: at the LP duals when the heuristic found nothing, else at the centre
        lastx = rnd
        if new == 0:
            r, ok = exact_at(gam, tau, lpv, "the LP duals")
            sync()
            if r[0] >= lpv - 1e-3:                    # (the barrier LP value is good to about 1e-4)
                if amass > 1e-7 and "--keepbox" not in a:
                    log("round %d: no route below the LP but the stand-in columns carry %.4f: they are removed" % (rnd, amass))
                    for v in art:
                        v.UB = 0.0
                    art = []
                    continue
                done = True
                log("RESULT route LP with %d..%d chains: %.4f = Lagrangian bound %.4f (no route below the LP value, bound search)" % (MLO, MHI, lpv, r[0]))
                break
            if r[4] + r[5] == 0:
                log("the bound search at the LP duals stays below the LP (%.4f < %.4f) and adds no piece: lower bounds at %d start states; raise --xnodes to close" % (r[0], lpv, r[1]))
                break
        else:
            r, ok = exact_at(gc_, tc_, lpv, "the centre")
            sync()
    if best_lb > TARGET + 1e-6:
        log("RESULT bound %.4f above %d: no plan <= %d with %d..%d chains inside the caps (Lagrangian bound, exact route search)" % (best_lb, TARGET, TARGET, MLO, MHI))
        done = True
        break
    if stop:
        log("stopped (%s) after round %d; best valid bound %.4f, last LP %.4f" % ("STOP file" if os.path.exists(out + ".STOP") else "time limit", rnd, best_lb, lpv))
        break
m.optimize()
x = np.array([v.X for v in cvar]); xb = np.array([v.X for v in bvar])
onc = np.nonzero(x > 1e-6)[0]; onb = np.nonzero(xb > 1e-6)[0]
lens = np.array([len(pool[k][0]) for k in onc])
log("LP point %.4f: chain mass %.3f on %d chains, by length %s, integral %d; chain cost %.3f; block mass %.3f on %d blocks, by trails %s, with a trail twice %.3f; block cost %.3f" % (m.ObjVal, x.sum(), len(onc),
    {int(L): round(float(x[onc][lens == L].sum()), 2) for L in sorted(set(lens.tolist()))}, int((x > 1 - 1e-6).sum()), float(np.array(pcost) @ x),
    xb.sum(), len(onb), {int(L): round(float(sum(xb[k] for k in onb if len(bpool[k][1]) == L)), 2) for L in sorted(set(len(bpool[k][1]) for k in onb))},
    float(sum(xb[k] for k in onb if len(set(C.tb[list(bpool[k][1])].tolist())) < len(bpool[k][1]))), float(sum(xb[k] * bpool[k][3] for k in onb))))
log("END (%s; best valid bound %.4f, last LP %.4f)" % ("done" if done else "stopped", best_lb, lpv))
