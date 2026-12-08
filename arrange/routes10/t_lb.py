"""t_lb.py GRAPH.bin OUT_PREFIX [seed] [small limit] - test of cpr's lower bounds for start states over the node limit:
random duals; run A with a node limit nobody hits (exact values), run B with a small limit.  Every start of B that is not in B's
.lb file must have A's value; every start in the .lb file must have a bound <= A's value.

Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE."""
import os, sys, subprocess
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import route10
g, out = sys.argv[1], sys.argv[2]
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1; small = sys.argv[4] if len(sys.argv) > 4 else "300"
h = np.fromfile(g, np.int32, 3); ns, ng = int(h[0]), int(h[1])
rng = np.random.default_rng(seed)
gam = 20 + rng.uniform(0.1, 0.36, ng); sa = np.zeros(ns); se = rng.uniform(0, 3, ns)
df = out + ".tl.duals.bin"
with open(df, "wb") as f:
    gam.tofile(f); sa.tofile(f); se.tofile(f)


def run(lim, tag):
    of = out + ".tl.%s.bin" % tag
    r = subprocess.run([os.path.join(HERE, route10.CPR), g, df, of, "1e30", "0", lim, "4"], capture_output=True, text=True)
    print(tag, r.stdout.strip(), flush=True)
    val = np.full(ns, 1e30)
    for rc, ch in route10.read_records(of):
        val[ch[0]] = rc
    q = np.fromfile(of + ".lb", np.dtype([("i", "<i4"), ("v", "<f8")]))
    return val, q["i"].astype(np.int64), q["v"]


va, ia, _ = run("2000000000", "A")
assert len(ia) == 0, "run A hit the node limit"
vb, ib, lb = run(small, "B")
islb = np.zeros(ns, bool); islb[ib] = True
bad1 = int((np.abs(vb[~islb] - va[~islb]) > 1e-9).sum())
bad2 = int((lb > va[ib] + 1e-9).sum())
gap = va[ib] - lb
print("starts %d; over the small limit %d; exact starts with a wrong value %d; bounds above the value %d; gap of the bounds: mean %.3f, max %.3f, zero gap %d" % (
    ns, len(ib), bad1, bad2, gap.mean() if len(ib) else 0, gap.max() if len(ib) else 0, int((gap < 1e-9).sum())))
print("PASS" if bad1 + bad2 == 0 and len(ib) > 0 else "FAIL")
