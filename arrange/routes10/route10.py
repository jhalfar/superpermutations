"""route10.py - shared parts of the route tools: data, the state-arc graph of the chains (forward and reversed file for
cpr), the big side as arrays, the two shortest-path passes over the big cuts (blocks), the traces that turn a pass value
into a block, the start plan as chains and blocks.  README.md, "The model" and "Chains" and "Blocks".  A module.
Used by master.py (route master, Lagrangian bound), bound.py, fix.py (fixing) and search.py (complete search).

Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE."""
import os
import json
import pickle
import subprocess
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
NEG = -1e30; POS = 1e30; TOL = 1e-7
CPR = os.environ.get("CPR") or ("cpr.exe" if os.name == "nt" else "cpr")    # the chain pricer built from cpr.c: next to this file, or the path in $CPR


def load_duals(fn):
    """a prices file: JSON (prices/*.json: gam, tau, lb, sig) or a pickle written by master.py / bound.py (.lp.pkl)"""
    if fn.endswith(".json"):
        with open(fn) as f:
            return json.load(f)
    with open(fn, "rb") as f:
        return pickle.load(f)


class Ctx:
    pass


def load(dat, out, XBUD=4, WSB=6, WBB=3, threads=4, cpr=CPR, log=print):
    C = Ctx()
    C.out = out; C.threads = threads; C.cpr = os.path.join(HERE, cpr); C.log = log
    z = np.load(dat)
    C.z = z
    st_o, st_y, st_x = z["st_o"], z["st_y"], z["st_x"]
    st_c = z["st_c"].astype(np.int64)
    V, NG, NO = int(z["V"]), int(z["NG"]), int(z["NO"])
    C.V, C.NG, C.NO, C.NB = V, NG, NO, NO - NG
    obj, D = z["obj"], z["D"]
    ns = len(st_o); C.ns = ns
    m2 = (st_c - 12).astype(np.int64)
    issm = np.zeros(V + 1, bool); issm[:V] = (obj[:V] >= 0) & (obj[:V] < NG)
    SC = np.nonzero(issm[:V])[0]; nsc = len(SC); C.nsc = nsc; C.SC = SC
    sid = np.full(V + 1, -1, np.int64); sid[SC] = np.arange(nsc)
    C.st_o, C.st_y, C.st_x, C.st_c, C.m2, C.sid, C.obj, C.D = st_o, st_y, st_x, st_c, m2, sid, obj, D
    C.sy_id = sid[st_y]; C.sx_id = sid[st_x]
    # ---- chain graph
    kp = (z["lw"] <= 8) | (z["exc"] <= XBUD)
    lx, ly, lw = z["la"][kp], z["lb"][kp], z["lw"][kp].astype(np.int64)
    ox = np.argsort(st_x, kind="stable"); sxs = st_x[ox]
    oy = np.argsort(st_y, kind="stable"); sys_ = st_y[oy]
    lo1 = np.searchsorted(sxs, lx, "left"); c1 = np.searchsorted(sxs, lx, "right") - lo1
    lo2 = np.searchsorted(sys_, ly, "left"); c2 = np.searchsorted(sys_, ly, "right") - lo2
    tot = c1 * c2
    li = np.repeat(np.arange(len(lx)), tot)
    off = np.arange(int(tot.sum())) - np.repeat(np.cumsum(tot) - tot, tot)
    ai = ox[lo1[li] + off // np.maximum(c2[li], 1)]; aj = oy[lo2[li] + off % np.maximum(c2[li], 1)]
    aw = lw[li]
    ared = 2 * (aw - 8) + m2[ai] + m2[aj]
    assert ared.min() >= 0 and (st_o[ai] != st_o[aj]).all()
    akey = ai * ns + aj
    ako = np.argsort(akey); C.aks = akey[ako]; C.aws = aw[ako]
    for nm, s_, t_ in (("graph", ai, aj), ("rgraph", aj, ai)):
        o_ = np.lexsort((ared, s_))
        astart = np.searchsorted(s_[o_], np.arange(ns + 1)).astype(np.int32)
        with open(out + ".%s.bin" % nm, "wb") as f:
            np.array([ns, NG, len(ai)], np.int32).tofile(f); st_o.astype(np.uint8).tofile(f); m2.astype(np.uint8).tofile(f)
            astart.tofile(f); t_[o_].astype(np.int32).tofile(f); ared[o_].astype(np.uint8).tofile(f)
    C.GRAPH = out + ".graph.bin"; C.RGRAPH = out + ".rgraph.bin"
    log("chain graph: %d states, %d small-small links listed (W <= 8 and merges W 9-12 of excess <= %d), %d state arcs" % (ns, len(lx), XBUD, len(ai)))
    C.narcs = len(ai)
    # ---- big side
    k1 = z["w1"] <= WSB; k2 = z["w2"] <= WSB; k3 = z["w3"] <= WBB
    if os.environ.get("PLANLINKS") and "plan" in z.files:
        # control instance: the small-big links of the start plan are kept whatever their weight (a cap between WSB and the plan's own)
        pt = z["plan"]; pk = set((int(pt[q][2]), int(pt[q + 1][1])) for q in range(len(pt) - 1))
        e1 = np.array([(int(u), int(v)) in pk for u, v in zip(z["a1"][~k1], z["b1"][~k1])], bool); i1 = np.nonzero(~k1)[0][e1]; k1[i1] = True
        e2 = np.array([(int(u), int(v)) in pk for u, v in zip(z["a2"][~k2], z["b2"][~k2])], bool); i2 = np.nonzero(~k2)[0][e2]; k2[i2] = True
        log("CONTROL INSTANCE (PLANLINKS): %d small-big and %d big-small links of the start plan above W %d are kept" % (len(i1), len(i2), WSB))
    blist = np.unique(np.concatenate([z["b1"][k1], z["a2"][k2], z["a3"][k3], z["b3"][k3]]))
    nb = len(blist); C.nb = nb; C.blist = blist
    bid = np.full(V + 1, -1, np.int64); bid[blist] = np.arange(nb); C.bid = bid
    C.SBx, C.SBb, C.SBw = sid[z["a1"][k1]], bid[z["b1"][k1]], z["w1"][k1].astype(np.float64)
    C.BSb, C.BSy, C.BSw = bid[z["a2"][k2]], sid[z["b2"][k2]], z["w2"][k2].astype(np.float64)
    C.BB1, C.BB2, C.BBw = bid[z["a3"][k3]], bid[z["b3"][k3]], z["w3"][k3].astype(np.float64)
    C.tb = (obj[blist] - NG).astype(np.int64); C.Db = D[blist].astype(np.float64); C.Ds = D[SC].astype(np.float64)
    log("big side: %d big cuts listed; links small-big %d (W <= %d), big-small %d, big-big %d (W <= %d)" % (nb, len(C.SBx), WSB, len(C.BSb), len(C.BB1), WBB))

    def csr(key, n):
        o = np.argsort(key, kind="stable")
        return o, np.searchsorted(key[o], np.arange(n + 1))

    C.SB_byx, C.SB_px = csr(C.SBx, nsc); C.SB_byb, C.SB_pb = csr(C.SBb, nb)
    C.BS_byb, C.BS_pb = csr(C.BSb, nb); C.BS_byy, C.BS_py = csr(C.BSy, nsc)
    C.BB_by1, C.BB_p1 = csr(C.BB1, nb); C.BB_by2, C.BB_p2 = csr(C.BB2, nb)
    C.zi = {(int(y), int(x)): i for i, (y, x) in enumerate(zip(st_y, st_x))}
    paths(C, log)
    return C


def chain_cost(C, ch):
    """sum M + sum W of a chain (states); raises when a link is not listed or a group repeats"""
    ch = np.asarray(ch, np.int64)
    assert len(set(C.st_o[ch].tolist())) == len(ch), "group twice"
    c = int(C.st_c[ch].sum())
    if len(ch) > 1:
        k = ch[:-1] * C.ns + ch[1:]
        p = np.searchsorted(C.aks, k)
        assert (p < len(C.aks)).all() and (C.aks[p] == k).all(), "link not listed"
        c += int(C.aws[p].sum())
    return c


def paths(C, log):
    """every path of big cuts over listed big-big links with all trails different (the core of a block), level by level:
    C.P_first, C.P_last, C.P_cost (sum of the link weights), C.P_lev (level arrays: cut, parent path), CSR by first and last cut"""
    b = np.arange(C.nb); par = np.full(C.nb, -1, np.int64)
    mask = np.left_shift(np.int64(1), C.tb); first = b.copy(); cost = np.zeros(C.nb)
    C.P_lev = []; off = 0; fs, ls, cs = [], [], []
    while len(b):
        C.P_lev.append((b, par, off)); fs.append(first); ls.append(b); cs.append(cost)
        assert off + len(b) < 80000000, "too many big-cut paths for the explicit list (lower --wbb)"
        cnt = C.BB_p1[b + 1] - C.BB_p1[b]
        rep = np.repeat(np.arange(len(b)), cnt)
        l = C.BB_by1[C.BB_p1[b[rep]] + (np.arange(len(rep)) - np.repeat(np.cumsum(cnt) - cnt, cnt))]
        b2 = C.BB2[l]; bit = np.left_shift(np.int64(1), C.tb[b2])
        ok = (mask[rep] & bit) == 0
        off += len(b)
        first = first[rep[ok]]; cost = cost[rep[ok]] + C.BBw[l[ok]]; mask = mask[rep[ok]] | bit[ok]
        par = rep[ok] + (off - len(b)); b = b2[ok]
    C.P_first = np.concatenate(fs); C.P_last = np.concatenate(ls); C.P_cost = np.concatenate(cs); C.npath = len(C.P_first)
    C.P_par = np.concatenate([q[1] for q in C.P_lev])
    o = np.argsort(C.P_first, kind="stable"); C.P_byf = o; C.P_pf = np.searchsorted(C.P_first[o], np.arange(C.nb + 1))
    o = np.argsort(C.P_last, kind="stable"); C.P_byl = o; C.P_pl = np.searchsorted(C.P_last[o], np.arange(C.nb + 1))
    log("big-cut paths with all trails different: %d (up to %d cuts)" % (C.npath, len(C.P_lev)))


def path_cuts(C, pid):
    cu = []
    while pid >= 0:
        cu.append(int(C.P_last[pid])); pid = int(C.P_par[pid])
    return tuple(cu[::-1])


def path_tau(C, tau):
    """sum of the trail duals of every path"""
    ts = np.empty(C.npath)
    for b, par, off in C.P_lev:
        ts[off:off + len(b)] = tau[C.tb[b]] + (ts[par] if off else 0.0)
    return ts


def backward(C, alpha, presY, eps, tau):
    """bh[x] = max over blocks from exit cut x to an entry cut y with presY (value alpha[y]) or to E (value eps) of
    value at the end - links + trail duals.  Blocks: a path of big cuts with all trails different (exact); x -> E directly."""
    H = np.full(C.nb, NEG)
    q = presY[C.BSy]
    np.maximum.at(H, C.BSb[q], alpha[C.BSy[q]] - C.BSw[q])
    H = np.maximum(H, eps - C.Db)
    pv = H[C.P_last] - C.P_cost + path_tau(C, tau)
    G = np.full(C.nb, NEG); np.maximum.at(G, C.P_first, pv)
    bh = eps - C.Ds
    np.maximum.at(bh, C.SBx, G[C.SBb] - C.SBw)
    return bh, (H, G, pv)


def forward(C, beta, sigma, tau):
    """ah[y] = min over blocks into entry cut y from an exit cut x (potential beta[x]) or from E (potential -sigma) of
    potential at the start + links - trail duals; E -> y directly."""
    F = np.full(C.nb, POS)
    np.minimum.at(F, C.SBb, beta[C.SBx] + C.SBw)
    F = np.minimum(F, -sigma + C.Db)
    pv = F[C.P_first] + C.P_cost - path_tau(C, tau)
    G = np.full(C.nb, POS); np.minimum.at(G, C.P_last, pv)
    ah = -sigma + C.Ds
    np.minimum.at(ah, C.BSy, G[C.BSb] + C.BSw)
    return ah, (F, G, pv)


def trace_out(C, x, bh, Hs, alpha, presY, eps, tau):
    """the block that attains bh[x]: (x, big cuts, y or -1, cost)"""
    H, G, pv = Hs
    v = bh[x]
    if abs(v - (eps - C.Ds[x])) < TOL:
        return (int(x), (), -1, float(C.Ds[x]))
    for l in C.SB_byx[C.SB_px[x]:C.SB_px[x + 1]]:
        b = int(C.SBb[l])
        if abs(G[b] - C.SBw[l] - v) < TOL:
            ps = C.P_byf[C.P_pf[b]:C.P_pf[b + 1]]
            pid = int(ps[np.argmax(pv[ps])])
            assert abs(pv[pid] - G[b]) < TOL
            e = int(C.P_last[pid]); cost = float(C.SBw[l] + C.P_cost[pid])
            if abs(H[e] - (eps - C.Db[e])) < TOL:
                return (int(x), path_cuts(C, pid), -1, cost + float(C.Db[e]))
            for l2 in C.BS_byb[C.BS_pb[e]:C.BS_pb[e + 1]]:
                if presY[C.BSy[l2]] and abs(alpha[C.BSy[l2]] - C.BSw[l2] - H[e]) < TOL:
                    return (int(x), path_cuts(C, pid), int(C.BSy[l2]), cost + float(C.BSw[l2]))
            raise AssertionError("trace_out: no end")
    raise AssertionError("trace_out: no first link")


def trace_in(C, y, ah, Fs, beta, sigma, tau):
    """the block that attains ah[y]: (x or -1, big cuts, y, cost)"""
    F, G, pv = Fs
    v = ah[y]
    if abs(v - (-sigma + C.Ds[y])) < TOL:
        return (-1, (), int(y), float(C.Ds[y]))
    for l in C.BS_byy[C.BS_py[y]:C.BS_py[y + 1]]:
        e = int(C.BSb[l])
        if abs(G[e] + C.BSw[l] - v) < TOL:
            ps = C.P_byl[C.P_pl[e]:C.P_pl[e + 1]]
            pid = int(ps[np.argmin(pv[ps])])
            assert abs(pv[pid] - G[e]) < TOL
            b = int(C.P_first[pid]); cost = float(C.BSw[l] + C.P_cost[pid])
            if abs(F[b] - (-sigma + C.Db[b])) < TOL:
                return (-1, path_cuts(C, pid), int(y), cost + float(C.Db[b]))
            for l2 in C.SB_byb[C.SB_pb[b]:C.SB_pb[b + 1]]:
                if abs(beta[C.SBx[l2]] + C.SBw[l2] - F[b]) < TOL:
                    return (int(C.SBx[l2]), path_cuts(C, pid), int(y), cost + float(C.SBw[l2]))
            raise AssertionError("trace_in: no start")
    raise AssertionError("trace_in: no last link")


def cpr(C, sa, se, gam, thr, mode, tag, nodes, reverse=False):
    """cpr: mode 0 -> [(value, states)] the cheapest chain per start state below thr; mode 1 -> the files OUT.tag.bin.t<k>.
    reverse: on the reversed graph (a search from the last state of a chain backwards; the states come back in chain order)."""
    df = C.out + ".duals.bin"; of = C.out + ".%s.bin" % tag
    with open(df, "wb") as f:
        np.asarray(gam, np.float64).tofile(f); np.asarray(sa, np.float64).tofile(f); np.asarray(se, np.float64).tofile(f)
    r = subprocess.run([C.cpr, C.RGRAPH if reverse else C.GRAPH, df, of, "%.9f" % thr, str(mode), str(nodes), str(C.threads)], capture_output=True, text=True)
    line = r.stdout.strip()
    assert "node limit" in line, "cpr failed: %s %s" % (line, r.stderr[:300])
    over = int(line.split("node limit ")[1].split(",")[0])
    nodes_ = int(line.split("nodes ")[1].split(",")[0])
    res = []
    C.lb_i = np.zeros(0, np.int64); C.lb_v = np.zeros(0)
    if mode in (0, 2):
        res = read_records(of, reverse)
        q = np.fromfile(of + ".lb", np.dtype([("i", "<i4"), ("v", "<f8")]))
        C.lb_i = q["i"].astype(np.int64); C.lb_v = q["v"].astype(np.float64)       # start states over the node limit: lower bounds of their values
    return res, over, nodes_


def read_records(fn, reverse=False):
    res = []
    buf = open(fn, "rb").read(); p = 0
    while p < len(buf):
        rcv = np.frombuffer(buf, np.float64, 1, p)[0]; n_ = int(np.frombuffer(buf, np.int32, 1, p + 8)[0])
        ch = np.frombuffer(buf, np.int32, n_, p + 12).copy()
        res.append((float(rcv), ch[::-1].copy() if reverse else ch)); p += 12 + 4 * n_
    return res


def plan_pieces(C):
    """the start plan of the data file as chains (lists of states) and blocks (src, big cuts, dst, cost); checks its links against the caps"""
    z = C.z
    if "plan" not in z.files:
        return None, None, None
    NG, D, sid, bid = C.NG, C.D, C.sid, C.bid
    pt = z["plan"].tolist(); pw = z["plan_w"].tolist()
    chains, blocks = [], []
    cur = []; bsrc = -1; bcuts = []; bcost = float(D[pt[0][1]])
    for q, (o, y1, x1) in enumerate(pt):
        if o < NG:
            if not cur:
                blocks.append((bsrc, tuple(int(bid[c]) for c in bcuts), int(sid[y1]), bcost))
            cur.append(C.zi[(y1, x1)])
            if q + 1 == len(pt) or pt[q + 1][0] >= NG:
                chains.append(cur); cur = []
                bsrc = int(sid[x1]); bcuts = []; bcost = pw[q] if q + 1 < len(pt) else float(D[x1])
        else:
            assert y1 == x1 and bid[y1] >= 0, "a big cut of the start plan is not listed"
            bcuts.append(y1)
            bcost += pw[q] if q + 1 < len(pt) else float(D[x1])
    blocks.append((bsrc, tuple(int(bid[c]) for c in bcuts), -1, bcost))
    kSB = set(zip(C.SBx.tolist(), C.SBb.tolist())); kBS = set(zip(C.BSb.tolist(), C.BSy.tolist())); kBB = set(zip(C.BB1.tolist(), C.BB2.tolist()))
    for s_, cu, d_, c_ in blocks:
        ok = all((u, v) in kBB for u, v in zip(cu[:-1], cu[1:])) and (s_ < 0 or not cu or (s_, cu[0]) in kSB) and (d_ < 0 or not cu or (cu[-1], d_) in kBS)
        assert ok, "a link of the start plan is outside the caps"
    return chains, blocks, float(z["plan_val"])


def stage_potentials(C, gam, tau, MLO, MHI, nodes, heur=False):
    """Backward pass over the stages j = HI .. 1 (the j-th chain of a route E -> block -> chain -> ... -> block -> E with LO..HI chains).
    S[j][i] = cheapest (chain from start state i as the j-th chain + everything after it), under the duals gam (groups), tau (trails);
    a group may repeat in different chains, a trail in different blocks (relaxation).  Exact when no start state hits the node limit;
    a start state that hits it gets a proved lower bound of its value (cpr.c), so the result is a lower bound of the cheapest route in every case.
    heur: no lower bounds for the start states over the node limit (their best chain found stands; the result is then no bound).
    Returns list of stages (dict), the forward pass of the first block (ah, Fs), the bound sum gam + sum tau + cheapest route, over, nodes."""
    ns, nsc = C.ns, C.nsc
    stages = {}
    Cn = None; over_all = 0; nodes_all = 0
    for j in range(MHI, 0, -1):
        if j < MHI:
            pres = Cn < 1e29; al = np.where(pres, -Cn, 0.0)
        else:
            pres = np.zeros(nsc, bool); al = np.zeros(nsc)
        ep = 0.0 if j >= MLO else NEG
        bh, Hs = backward(C, al, pres, ep, tau)
        se = np.where(bh[C.sx_id] > -1e29, -bh[C.sx_id], 1e30)
        res, over, nd = cpr(C, np.zeros(ns), se, gam, 1e30, 2 if heur else 0, "st", nodes)
        over_all += over; nodes_all += nd
        if nodes >= 100000:
            C.log("    stage %d: %d nodes, start states over the node limit %d" % (j, nd, over))
        val = np.full(ns, POS); path = {}
        for rcv, ch in res:
            val[ch[0]] = rcv
            path[int(ch[0])] = ch
        val[C.lb_i] = C.lb_v                              # over the node limit: a lower bound stands for the value (the pass stays a bound)
        Cy = np.full(nsc, POS); np.minimum.at(Cy, C.sy_id, val)
        o = np.lexsort((val, C.sy_id)); first = np.searchsorted(C.sy_id[o], np.arange(nsc))
        best = o[np.minimum(first, ns - 1)]
        stages[j] = dict(bh=bh, Hs=Hs, al=al, pres=pres, ep=ep, path=path, best=best, val=val, se=se, Cy=Cy, over=over)
        Cn = Cy
    bpos = np.full(nsc, POS)
    ah, Fs = forward(C, bpos, 0.0, tau)
    tot = ah + Cn
    lb = float(gam.sum() + tau.sum()) + float(tot.min())
    return stages, ah, Fs, tot, lb, over_all, nodes_all
