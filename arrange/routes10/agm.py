"""agm.py - the arrangement model for a piece set of Pantone's form, any n.  A module, used by prep.py, fix.py and
search.py.

Objects.  The small trails (fewest cuts; --smallcuts raises the limit) are linked when two of their cuts join with
W < level (default 3: the cost-1 chain link along an F-orbit).  A connected component with at most `cap` trails is
one group.  A larger component is split into connected parts of at most `cap` trails (greedy, random by `seed`; with
split="chain" by a small integer programme that needs Gurobi).  Every other trail is an object of its own.  Nothing
else about the selection is used.  At n = 10 with cap 7 the components are the 48 groups of seven small trails, so the
split and Gurobi are not used.

For every group the exact traversal table of gt.py (enter at cut y, leave at cut x, every trail once) and the loop
mode of tl10.py (enter and leave at the same cut p, the trail of p written in two segments around the others).
For an order of the objects the cuts and modes are then chosen exactly by the programme of tl10.py.

Built on the modules of arrange/ (countn, top, grp, gt, fdp, tl10).  The loop mode is rumstd's device, the pieces are
Jay Pantone's construction.

Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))      # arrange/
import hashlib
import pickle
import random
import time
import numpy as np
import countn
import top
import grp
import gt
import fdp
import tl10

BIGT = 10000


class GTop(top.Top):
    """top.Top with the grouping rule of the header instead of "the largest level that does not connect all" """

    def __init__(self, base, cap=None, seed=0, level=3, cmax=4, smallcuts=0, split="chain", log=print):
        F = countn.Fam(base, cmax=cmax, log=log)
        if smallcuts:
            F.is_small_trail = F.ncut <= smallcuts
            F.small_t = np.nonzero(F.is_small_trail)[0]; F.big_t = np.nonzero(~F.is_small_trail)[0]
            F.NS = len(F.small_t)
            isc = F.is_small_trail[F.ct]
            F.sc = np.nonzero(isc)[0]; F.BC = np.nonzero(~isc)[0]
        F.small_joins()
        self.F, self.log = F, log
        self.h, self.K, self.V, self.D = F.h, F.K, F.V, F.D
        cap = cap or F.h
        self.cap = cap
        dm = (~F.same) & (F.pw < level)
        ta, tb = F.ct[F.pa[dm]], F.ct[F.pb[dm]]
        lab = F.components(F.NT, ta, tb)
        adj = {}
        for a, b in zip(ta.tolist(), tb.tolist()):
            adj.setdefault(a, {}); adj.setdefault(b, {})
            adj[a][b] = adj[a].get(b, 0) + 1; adj[b][a] = adj[b].get(a, 0) + 1
        rng = random.Random(seed)
        comps = {}
        for t in F.small_t.tolist():
            comps.setdefault(int(lab[t]), []).append(t)
        groups = []
        self.comp_sizes = sorted(len(c) for c in comps.values())
        bigc = [t for c in comps.values() if len(c) > cap for t in c]
        if bigc and split == "chain":
            groups += self._chains(bigc, ta, tb, dm, cap, rng)
        for key in sorted(comps):
            c = comps[key]
            if len(c) <= cap:
                groups.append(c)
                continue
            if split == "chain":
                continue
            rem = set(c)
            while rem:
                deg = lambda t: sum(1 for u in adj.get(t, {}) if u in rem)
                lst = sorted(rem)
                rng.shuffle(lst)
                start = min(lst, key=deg)
                part = [start]; rem.discard(start)
                while len(part) < cap:
                    cand = {}
                    for t in part:
                        for u, w in adj.get(t, {}).items():
                            if u in rem:
                                cand[u] = cand.get(u, 0) + w
                    if not cand:
                        break
                    cl = sorted(cand)
                    rng.shuffle(cl)
                    u = max(cl, key=lambda u: (cand[u], -deg(u)))
                    part.append(u); rem.discard(u)
                groups.append(sorted(part))
        self.NG = len(groups)
        tobj = np.full(F.NT, -1, np.int64)
        for g, c in enumerate(groups):
            tobj[c] = g
        tobj[F.big_t] = self.NG + np.arange(len(F.big_t))
        self.tobj = tobj
        self.NO = self.NG + len(F.big_t)
        self.obj = tobj[F.ct]
        self.is_small = F.is_small_trail[F.ct]
        self.group_sizes = sorted(len(c) for c in groups)
        log("objects: %d groups (sizes %s) from components %s + %d big trails" % (
            self.NG, _hist(self.group_sizes), _hist(self.comp_sizes), len(F.big_t)))


def _chains(self, trails, ta, tb, dm, cap, rng):
    """the trails of the large components as chains: every trail gets one cut, a link is a join with W < level
    between the cuts chosen on two trails, every cut has at most one link in and one out; the largest number of links
    (an integer programme, ties at random), as arrange/chainplan.py.  The parts are the chains (paths or closed)."""
    import gurobipy as gp
    F = self.F
    inb = np.zeros(F.NT, bool); inb[trails] = True
    pa, pb = F.pa[dm], F.pb[dm]
    sel = inb[ta] & inb[tb]
    pa, pb = pa[sel].tolist(), pb[sel].tolist()
    m = gp.Model("chains")
    m.Params.OutputFlag = 0; m.Params.Threads = 2; m.Params.TimeLimit = 120; m.Params.Seed = rng.randrange(10 ** 6)
    cuts = sorted(set(pa) | set(pb))
    u = m.addVars(cuts, vtype=gp.GRB.BINARY)
    x = m.addVars(len(pa), vtype=gp.GRB.BINARY, obj=[-(1 + 1e-3 * rng.random()) for _ in pa])
    outs, ins, byt = {}, {}, {}
    for k, (a, b) in enumerate(zip(pa, pb)):
        outs.setdefault(a, []).append(k); ins.setdefault(b, []).append(k)
    for c in cuts:
        byt.setdefault(int(F.ct[c]), []).append(c)
        m.addConstr(gp.quicksum(x[k] for k in outs.get(c, [])) <= u[c])
        m.addConstr(gp.quicksum(x[k] for k in ins.get(c, [])) <= u[c])
    for t, cl in byt.items():
        m.addConstr(gp.quicksum(u[c] for c in cl) <= 1)
    m.optimize()
    par = {t: t for t in trails}

    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]
            a = par[a]
        return a

    nl = 0
    for k, (a, b) in enumerate(zip(pa, pb)):
        if x[k].X > 0.5:
            nl += 1
            par[find(int(F.ct[a]))] = find(int(F.ct[b]))
    parts = {}
    for t in trails:
        parts.setdefault(find(t), []).append(t)
    out = []
    for c in parts.values():
        c = sorted(c)
        out += [c[i:i + cap] for i in range(0, len(c), cap)]
    self.log("chains of the large components: %d trails, %d links (status %d, bound %.0f), parts by size %s" % (
        len(trails), nl, m.Status, -m.ObjBound, _hist([len(c) for c in out])))
    return out


def _hist(a):
    u, c = np.unique(np.asarray(a, np.int64), return_counts=True)
    return {int(x): int(y) for x, y in zip(u, c)}


class GGroup(grp.Group):
    """grp.Group that also takes a trail without listed joins into it (a group of one trail, or a trail that the
    split left with no link inside its part)"""

    def __init__(self, T, g):
        F = T.F
        self.g = g
        cuts = np.nonzero(T.obj == g)[0]
        self.cuts = cuts
        m = len(cuts)
        self.m = m
        trails = np.unique(F.ct[cuts])
        self.trails = trails
        self.k = len(trails)
        lt = np.searchsorted(trails, F.ct[cuts])
        self.lt = lt
        self.cuts_of = [np.nonzero(lt == t)[0] for t in range(self.k)]
        loc = np.full(T.V, -1, np.int64); loc[cuts] = np.arange(m)
        dm = ~F.same
        A, Bn, Wv = loc[F.pa[dm]], loc[F.pb[dm]], F.pw[dm]
        sel = (A >= 0) & (Bn >= 0)
        a, b, w = A[sel], Bn[sel], Wv[sel].astype(np.int64)
        self.wcap = F.wcap
        self.arcs = []
        z = np.zeros(0, np.int64)
        for t in range(self.k):
            s = lt[b] == t
            at, bt, wt = a[s], b[s], w[s]
            if not len(bt):
                self.arcs.append((z, z, z, z, z))
                continue
            o = np.argsort(bt, kind="stable")
            at, bt, wt = at[o], bt[o], wt[o]
            st = np.nonzero(np.concatenate([[True], bt[1:] != bt[:-1]]))[0]
            self.arcs.append((at, bt, wt, st, bt[st]))
        self.D = T.D[cuts]


GTop._chains = _chains


class Model(tl10.TL):
    """tl10.TL on the objects of GTop.  M[g][y, x]: cost of group g entered at its cut y and left at x (the loop
    cost on the diagonal; for a group of one trail the diagonal is 0: the trail written from that cut)."""

    def __init__(self, base, cap=None, seed=0, level=3, cmax=4, smallcuts=0, cache=None, split="chain", log=print):
        self.log = log
        t0 = time.time()
        T = GTop(base, cap=cap, seed=seed, level=level, cmax=cmax, smallcuts=smallcuts, split=split, log=log)
        self.T, self.F, self.B = T, T.F, T.F.B
        self.P = fdp.Dp(T, plain_only=False)
        self.NG, self.NO = T.NG, T.NO
        self.groups = [GGroup(T, g) for g in range(T.NG)]
        key = hashlib.sha1(open(base, "rb").read() + T.tobj.tobytes() + bytes([cmax])).hexdigest()[:16]
        cf = os.path.join(cache, "gt_%s.pkl" % key) if cache else None
        if cf and os.path.exists(cf):
            self.Tt, self.closed = pickle.load(open(cf, "rb"))
        else:
            self.Tt, self.closed = [], []
            for G in self.groups:
                Tt, cl = gt.table(G)
                self.Tt.append(Tt.astype(np.int64)); self.closed.append(cl.astype(np.int64))
            if cf:
                pickle.dump((self.Tt, self.closed), open(cf, "wb"), protocol=4)
        self.M, self.loopq = [], []
        for g, G in enumerate(self.groups):
            M = self.Tt[g].copy()
            lq = np.full(G.m, -1, np.int64)
            if G.k > 1:
                cl = self.closed[g]
                for t in range(G.k):
                    ct = G.cuts_of[t]
                    c = cl[ct]
                    o = np.argsort(c, kind="stable")
                    b1, b2 = ct[o[0]], ct[o[1]]
                    for p in ct.tolist():
                        q = b1 if p != b1 else b2
                        M[p, p] = cl[q]; lq[p] = q
            self.M.append(M); self.loopq.append(lq)
        self.cuts = [G.cuts for G in self.groups] + [self.P.cut_list[int(t)] for t in self.F.big_t]
        self.D = T.D
        self.baselen = len(open(base, "rb").read().strip())
        log("model: %d objects, tables ready (%.0fs)" % (self.NO, time.time() - t0))

    def events(self, order, states):
        """as tl10.TL.events; a group of one trail is one whole trail"""
        ev = []
        for o, st in zip(order, states):
            if o < self.NG and self.groups[o].k == 1:
                ev.append(("O", int(self.cuts[o][st[1]])))
            else:
                ev += tl10.TL.events(self, [o], [st])
        return ev

    def solve_order(self, order):
        """exact cuts and modes for an order: (2 cost, states, events, length of the word)"""
        v, st = self.evaluate(order, trace=True)
        ev = self.events(order, st)
        assert self.cost_of_events(ev) == v, (self.cost_of_events(ev), v)
        L, _ = self.spell_len(ev)
        return v, st, ev, L

    def length_of(self, v2):
        """model length of a 2 cost"""
        return self.B.base_const + (v2 + 1) // 2

    def order_of_plan(self, path):
        """the order of the objects in a plan file (every object where its first event stands)"""
        seen, order = set(), []
        for ln in open(path).read().split("\n")[1:]:
            p = ln.split()
            if len(p) >= 2 and p[0] in "OSP":
                o = int(self.T.tobj[int(p[1])])
                if o not in seen:
                    seen.add(o); order.append(o)
        assert len(order) == self.NO, (len(order), self.NO)
        return order
