"""fix.py DAT.npz OUT_PREFIX --m LO[:HI] --duals PRICES [options] - fixing for the complete search (and an optional integer
programme).  README.md, "Fixing and the complete search".  With prices gam (groups), tau (trails) from master.py or prices/:

1. Backward pass over the stages (route10.stage_potentials, exact): for every state i and stage j the cheapest "chain from i as the
   j-th chain + everything after it".  Forward pass (the same search on the reversed graph): for every state e and stage j the
   cheapest "everything before + a chain that ends at e as the j-th chain".  Both are minima over routes in which a group may
   repeat in different chains and a trail in different blocks, so they are lower bounds for plans.  With no start state over
   the node limit the two passes give the same cheapest route (printed: a check of both).
2. Fixing: a piece (a chain at stage j, a block after j chains) can be in a plan of value <= TARGET only if
       sum gam + sum tau + cheapest prefix + the piece's reduced cost + cheapest suffix <= TARGET.
   Every chain that passes is listed by cpr (mode 1), every block from the list of big-cut paths (route10.paths).
   Start states over the node limit carry proved lower bounds, so the fixing stays valid (it keeps more pieces).
   The pieces go to OUT.pieces.pkl for search.py.
3. Without --nomip (needs Gurobi; not used for any result: it stalled where search.py answers in seconds): integer programme
   on these pieces: every group once, every trail once, flow at (small cut, stage), one block from E, one to E; cutoff
   TARGET + 0.5.  A plan found is valued exactly (agm.Model.solve_order, needs --base BASE.txt) and written at once as
   OUT.len<L>.v<V>.plan / .pkl.

  --target T (990)  --threads N (4)  --xnodes N (5000000)  --xbud --wsb --wbb (as master.py; must be those of the prices file)
  --maxcols N (4000000: stop when more pieces pass)  --mip SECONDS (3600)  --gp k=v,k=v  --cpr EXE  --cache DIR
  --nomip (passes and counts only)  --planmip (control: the integer programme on the start plan's pieces alone, target = its value)

Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE.
"""
import os
import sys
import time
import pickle
import numpy as np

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
XNODES = opt("--xnodes", 5000000); MAXCOLS = opt("--maxcols", 4000000)
POS, NEG = route10.POS, route10.NEG
dd = route10.load_duals(opt("--duals", "", str))
gam, tau = np.array(dd["gam"], np.float64), np.array(dd["tau"], np.float64)
if "sig" in dd:
    assert tuple(dd["sig"]["caps"]) == (XBUD, WSB, WBB), ("caps of the duals file", dd["sig"])
log("fix: %d..%d chains, target %d; caps slack 2, merges of excess <= %d, small-big W <= %d, big-big W <= %d; duals %s (bound there %s)" % (
    MLO, MHI, TARGET, XBUD, WSB, WBB, os.path.basename(opt("--duals", "", str)), dd.get("lb")))
C = route10.load(dat, out, XBUD, WSB, WBB, THR, opt("--cpr", route10.CPR, str), log)
NG, NB, ns, nsc = C.NG, C.NB, C.ns, C.nsc
base = float(gam.sum() + tau.sum())
UB = TARGET + 1e-4 - base

# ---------------------------------------------------------------- 1. the two passes
stages, ah0, Fs0, tot, lb, over, nd = route10.stage_potentials(C, gam, tau, MLO, MHI, XNODES)
log("backward pass: cheapest route %.4f -> bound %.4f; start states over the node limit %d (lower bounds there); %d nodes" % (float(tot.min()), lb, over, nd))
Pre = {1: ah0}; PXJ = {}; EndJ = {}
for j in range(1, MHI + 1):
    # the search from the last state of a chain backwards; threshold on the whole route (prefix + chain + suffix <= UB): a state
    # that fails it cannot lie on a route <= UB and is dropped from the later prefixes
    sfx = stages[j]["se"]
    res, over, nd = route10.cpr(C, sfx, Pre[j][C.sy_id], gam, UB, 0, "fw", XNODES, reverse=True)
    End = np.full(ns, POS)
    for rcv, ch in res:
        End[ch[-1]] = rcv - sfx[ch[-1]]
    End[C.lb_i] = C.lb_v - sfx[C.lb_i]                  # over the node limit: proved lower bounds
    PX = np.full(nsc, POS); np.minimum.at(PX, C.sx_id, End)
    EndJ[j] = End; PXJ[j] = PX
    thru = float((End + sfx).min())
    log("forward pass stage %d: cheapest route through a chain of this stage %.4f (backward pass: %.4f); states with a route <= target %d; over the node limit %d; %d nodes" % (
        j, thru, float((Pre[j][C.sy_id] + stages[j]["val"]).min()), int((End < 1e29).sum()), over, nd))
    if j < MHI:
        Pre[j + 1] = route10.forward(C, PX, -POS, tau)[0]
# the start plan against the potentials: every piece of a plan of value v has a through-value <= v
pch, pbl, pv = route10.plan_pieces(C)
PM = "--planmip" in a                                 # control of the integer programme and of the plan writer: the start plan's pieces only
if pch is not None and MLO <= len(pch) <= MHI and (pv <= TARGET or PM):
    worst = -1e9
    for j, ch in enumerate(pch, 1):
        cha = np.array(ch)
        tv = base + Pre[j][C.sy_id[ch[0]]] + route10.chain_cost(C, ch) - gam[C.st_o[cha]].sum() + stages[j]["se"][ch[-1]]
        worst = max(worst, tv)
    log("CHECK start plan (value %.0f): largest through-value of its chains %.4f (must be <= its value): %s" % (pv, worst, "ok" if worst <= pv + 1e-6 else "ERROR"))

# ---------------------------------------------------------------- 2. the pieces that pass
chains = []                                           # (states, stage, cost)
for j in (range(1, MHI + 1) if not PM else []):
    res, over, nd = route10.cpr(C, Pre[j][C.sy_id], stages[j]["se"], gam, UB, 1, "en", 10 ** 12)
    n0 = len(chains)
    for t in range(THR):
        fn = out + ".en.bin.t%d" % t
        if os.path.exists(fn):
            for rcv, ch in route10.read_records(fn):
                chains.append((ch, j, route10.chain_cost(C, ch)))
            os.remove(fn)
    lens = np.bincount([len(c[0]) for c in chains[n0:]], minlength=2)
    log("stage %d: %d chains pass (through-value <= %d); by number of groups %s; %d nodes" % (j, len(chains) - n0, TARGET, {i: int(c) for i, c in enumerate(lens) if c}, nd))
    if len(chains) > MAXCOLS:
        log("END (more than %d chains pass: gap too wide for this phase)" % MAXCOLS); sys.exit(0)


ptau = route10.path_tau(C, tau)


def blocks_of_stage(j):
    """every block after j chains with through-value <= UB, from the list of big-cut paths (all trails different)"""
    res = []
    cyn = stages[j + 1]["Cy"] if j < MHI else None
    PX = PXJ[j] if j > 0 else None
    if j == 0:
        res += [(-1, (), int(y), float(C.Ds[y])) for y in np.nonzero(C.Ds + cyn <= UB)[0]]
        Fin = C.Db.copy()
    else:
        if j >= MLO:
            res += [(int(x), (), -1, float(C.Ds[x])) for x in np.nonzero(PX + C.Ds <= UB)[0]]
        Fin = np.full(C.nb, POS); np.minimum.at(Fin, C.SBb, PX[C.SBx] + C.SBw)
    Eout = np.full(C.nb, POS)
    if j < MHI:
        np.minimum.at(Eout, C.BSb, C.BSw + cyn[C.BSy])
    if j >= MLO:
        Eout = np.minimum(Eout, C.Db)
    mid = C.P_cost - ptau
    keep = np.nonzero(Fin[C.P_first] + mid + Eout[C.P_last] <= UB)[0]
    if len(keep) > 300000:
        return None, len(keep)
    for pid in keep.tolist():
        b1, b2, md = int(C.P_first[pid]), int(C.P_last[pid]), float(mid[pid])
        if j == 0:
            ins = [(-1, float(C.Db[b1]), float(C.Db[b1]))]
        else:
            ls = C.SB_byb[C.SB_pb[b1]:C.SB_pb[b1 + 1]]
            ins = [(int(C.SBx[l]), float(PX[C.SBx[l]] + C.SBw[l]), float(C.SBw[l])) for l in ls if PX[C.SBx[l]] + C.SBw[l] + md + Eout[b2] <= UB]
        outs = []
        if j < MHI:
            ls = C.BS_byb[C.BS_pb[b2]:C.BS_pb[b2 + 1]]
            outs += [(int(C.BSy[l]), float(C.BSw[l] + cyn[C.BSy[l]]), float(C.BSw[l])) for l in ls]
        if j >= MLO:
            outs.append((-1, float(C.Db[b2]), float(C.Db[b2])))
        cu = None
        for s_, vi, ci in ins:
            for d_, vo, co in outs:
                if vi + md + vo <= UB:
                    if cu is None:
                        cu = route10.path_cuts(C, pid)
                    res.append((s_, cu, d_, ci + float(C.P_cost[pid]) + co))
    return res, len(keep)


blocks = []                                           # (src, cuts, dst, cost, stage)
for j in (range(0, MHI + 1) if not PM else []):
    res, nodes = blocks_of_stage(j)
    if res is None:
        log("END (%d big-cut paths pass at stage %d: gap too wide for this phase)" % (nodes, j)); sys.exit(0)
    n0 = len(blocks)
    blocks += [(s_, cu, d_, c_, j) for s_, cu, d_, c_ in res if not (s_ < 0 and d_ < 0)]
    log("blocks after %d chains: %d pass; by number of trails %s; %d paths of big cuts" % (j, len(blocks) - n0,
        dict(zip(*[u.tolist() for u in np.unique([len(b_[1]) for b_ in blocks[n0:]], return_counts=True)])) if len(blocks) > n0 else {}, nodes))
    if len(blocks) > MAXCOLS:
        log("END (more than %d blocks pass: gap too wide for this phase)" % MAXCOLS); sys.exit(0)
if PM:
    chains = [(np.array(c), j, route10.chain_cost(C, c)) for j, c in enumerate(pch, 1)]; blocks = [(b_[0], b_[1], b_[2], b_[3], j) for j, b_ in enumerate(pbl)]
    TARGET = int(pv)
pickle.dump(dict(chains=chains, blocks=blocks, gam=gam, tau=tau, lb=lb, target=TARGET, m=(MLO, MHI)), open(out + ".pieces.pkl", "wb"))
if pch is not None and MLO <= len(pch) <= MHI and TARGET >= pv:
    cs = set((tuple(int(v) for v in c[0]), c[1]) for c in chains); bs = set((b_[0], b_[1], b_[2], b_[4]) for b_ in blocks)
    mc = sum((tuple(c), j) not in cs for j, c in enumerate(pch, 1)); mb = sum((b_[0], b_[1], b_[2], j) not in bs for j, b_ in enumerate(pbl))
    log("CHECK the start plan's pieces among those that pass: chains missing %d, blocks missing %d%s" % (mc, mb, "" if mc + mb == 0 else "  ERROR"))
if "--nomip" in a:
    log("END (passes and counts only)"); sys.exit(0)

# ---------------------------------------------------------------- 3. the integer programme
import gurobipy as gp  # noqa: E402  (only this optional step needs Gurobi)
from gurobipy import GRB  # noqa: E402
env = gp.Env(empty=True)
env.setParam("OutputFlag", 1); env.setParam("LogToConsole", 0); env.setParam("LogFile", out + ".grb.log")
env.start()
m = gp.Model(env=env)
m.Params.Threads = THR; m.Params.TimeLimit = opt("--mip", 3600); m.Params.Cutoff = TARGET + 0.5; m.Params.Presolve = 1
for nm, vl in [u.split("=") for u in opt("--gp", "", str).split(",") if u]:
    m.setParam(nm, float(vl) if "." in vl else int(vl))
cG = [m.addConstr(gp.LinExpr() == 1.0) for _ in range(NG)]
cT = [m.addConstr(gp.LinExpr() == 1.0) for _ in range(NB)]
cS = m.addConstr(gp.LinExpr() == 1.0); cZ = m.addConstr(gp.LinExpr() == 1.0)
cX, cY = {}, {}


def row(dct, k):
    if k not in dct:
        dct[k] = m.addConstr(gp.LinExpr() == 0.0)
    return dct[k]


cv, bv = [], []
for ch, j, c_ in chains:
    rws = [cG[int(g)] for g in C.st_o[ch]] + [row(cY, (int(C.sy_id[ch[0]]), j)), row(cX, (int(C.sx_id[ch[-1]]), j))]
    cv.append(m.addVar(vtype=GRB.BINARY, obj=c_, column=gp.Column([1.0] * len(ch) + [-1.0, 1.0], rws)))
for s_, cu, d_, c_, j in blocks:
    rws = [cT[int(t)] for t in C.tb[list(cu)]] if cu else []
    cf = [1.0] * len(rws)
    cf.append(-1.0 if s_ >= 0 else 1.0); rws.append(row(cX, (s_, j)) if s_ >= 0 else cS)
    cf.append(1.0); rws.append(row(cY, (d_, j + 1)) if d_ >= 0 else cZ)
    bv.append(m.addVar(vtype=GRB.BINARY, obj=c_, column=gp.Column(cf, rws)))
m.update()
log("integer programme: %d chain columns, %d block columns, %d rows; cutoff %.1f, %d threads, %d s" % (len(cv), len(bv), m.NumConstrs, TARGET + 0.5, THR, opt("--mip", 3600)))
m.optimize()
bnd = ("%.4f" % m.ObjBound) if m.Status not in (3, 4, 6) else "-"
log("MIP status %d, solutions %d, nodes %d, bound %s" % (m.Status, m.SolCount, int(m.NodeCount), bnd))
if m.SolCount > 0:
    xs = np.array([v.X for v in cv]) > 0.5; xb = np.array([v.X for v in bv]) > 0.5
    byst = {}
    for k_ in np.nonzero(xs)[0]:
        byst[("c", chains[k_][1])] = chains[k_]
    for k_ in np.nonzero(xb)[0]:
        byst[("b", blocks[k_][4])] = blocks[k_]
    order = []; j = 0
    while True:
        blk = byst[("b", j)]
        order += [int(C.obj[C.blist[b_]]) for b_ in blk[1]]
        if blk[2] < 0:
            break
        j += 1
        order += [int(g) for g in C.st_o[byst[("c", j)][0]]]
    val = float(m.ObjVal)
    log("PLAN: programme value %.0f; %d chains of %s groups; order %s" % (val, j, [len(byst[("c", q)][0]) for q in range(1, j + 1)], order))
    pickle.dump(dict(order=order, val=val, pieces=[byst[k_] for k_ in sorted(byst, key=lambda u: (u[1], u[0] == "c"))]), open("%s.v%d.route.pkl" % (out, int(round(val))), "wb"))
    if "--base" in a:
        import agm  # noqa: E402
        M = agm.Model(opt("--base", "", str), cap=7, seed=1, cache=opt("--cache", None, str), log=lambda *x: None)
        v, st, ev, L = M.solve_order(order)
        log("PLAN valued exactly for its order: %d, length %d" % (v, L))
        M.write_plan(ev, "%s.len%d.v%d.plan" % (out, L, v), M.baselen)
        pickle.dump(dict(order=order, states=st, ev=ev, val=v, length=L), open("%s.len%d.v%d.pkl" % (out, L, v), "wb"))
        log("RESULT plan of 2 cost %d written: %s.len%d.v%d.plan" % (v, out, L, v))
    log("END (plan found)")
elif m.Status in (3, 6) or (m.Status == 2 and m.SolCount == 0):
    log("RESULT no plan <= %d with %d..%d chains inside the caps (COMPUTED: exact stage potentials under duals with bound %.4f, fixing, integer programme infeasible or cut off)" % (TARGET, MLO, MHI, lb))
    log("END (proved: cutoff)")
else:
    log("RESULT undecided for %d..%d chains: status %d, bound %s (cutoff %.1f)" % (MLO, MHI, m.Status, bnd, TARGET + 0.5))
    log("END (time limit)")
