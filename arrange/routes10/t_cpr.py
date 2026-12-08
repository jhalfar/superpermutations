"""t_cpr.py GRAPH.bin OUT_PREFIX [seed] [dmax] [number of groups with prize 0.6] - test of cpr against a plain search.
Random duals; every chain with reduced cost < thr listed by a Python depth-first search that uses only red >= 0 and p >= 0
(not the window fact, not the sorted prizes), compared with cpr mode 1 (same set, same values) and mode 0 (best per start).
GRAPH.bin is the file OUT.graph.bin that route10.load writes (any run of bound.py, fix.py or count_paths.py).  The program
is ./cpr.exe or ./cpr next to this file, or the path in the environment variable CPR.

Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE."""
import os
import sys
import subprocess
import numpy as np

g, out = sys.argv[1], sys.argv[2]
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
dmax = float(sys.argv[4]) if len(sys.argv) > 4 else 0.15
with open(g, "rb") as f:
    ns, ng, na = np.fromfile(f, np.int32, 3)
    grp = np.fromfile(f, np.uint8, ns); m2 = np.fromfile(f, np.uint8, ns)
    astart = np.fromfile(f, np.int32, ns + 1); aj = np.fromfile(f, np.int32, na); ared = np.fromfile(f, np.uint8, na)
rng = np.random.default_rng(seed)
gam = 20 + rng.uniform(-0.4, dmax, ng)
if len(sys.argv) > 5:                                 # some prizes above the cap 1/3 of cpr's walk bound
    gam[rng.choice(ng, int(sys.argv[5]), replace=False)] = 20.6
sa = rng.uniform(2.5, 4.5, ns); se = rng.uniform(2.5, 4.5, ns)
thr = -0.2
df = out + ".tduals.bin"
with open(df, "wb") as f:
    gam.tofile(f); sa.tofile(f); se.tofile(f)
HERE = os.path.dirname(os.path.abspath(__file__))
dl = (gam - 20).tolist(); p = (m2 / 2.0).tolist(); gl = grp.tolist(); al = aj.tolist(); rl = ared.tolist(); sl = astart.tolist(); sel = se.tolist()
emin = float((m2 / 2.0 + se).min())
found = {}
nodes = 0


def dfs(i, mask, C, path, rest):
    global nodes
    nodes += 1
    v = C + sel[i]
    if v < thr:
        found[tuple(path)] = v
    base = C - p[i]
    if base - rest + emin >= thr:
        return
    for k in range(sl[i], sl[i + 1]):
        r = rl[k]
        if base + 0.5 * r - rest + emin >= thr:
            break
        j = al[k]; gj = gl[j]
        if mask >> gj & 1:
            continue
        path.append(j)
        dfs(j, mask | (1 << gj), base + 0.5 * r + p[j] - dl[gj], path, rest - max(dl[gj], 0.0))
        path.pop()


tot = sum(max(d, 0.0) for d in dl)
for i in range(ns):
    dfs(i, 1 << gl[i], sa[i] + m2[i] + 12.0 - gam[gl[i]], [i], tot - max(dl[gl[i]], 0.0))
print("python: %d chains below %.2f, %d nodes; by length %s" % (len(found), thr, nodes, np.bincount([len(k) for k in found]).tolist()))


def read(fn):
    res = {}
    buf = open(fn, "rb").read(); q = 0
    while q < len(buf):
        rc = float(np.frombuffer(buf, np.float64, 1, q)[0]); n_ = int(np.frombuffer(buf, np.int32, 1, q + 8)[0])
        res[tuple(np.frombuffer(buf, np.int32, n_, q + 12).tolist())] = rc; q += 12 + 4 * n_
    return res


r = subprocess.run([os.path.join(HERE, os.environ.get("CPR") or ("cpr.exe" if os.name == "nt" else "cpr")), g, df, out + ".tenum.bin", "%.9f" % thr, "1", "100000000", "2"], capture_output=True, text=True)
print(r.stdout.strip())
en = {}
for t in range(2):
    en.update(read(out + ".tenum.bin.t%d" % t))
same = set(en) == set(found)
dv = max((abs(en[k] - found[k]) for k in en if k in found), default=0.0)
print("mode 1: %d chains; same set as python: %s; largest difference of a value %.2e" % (len(en), same, dv))
r = subprocess.run([os.path.join(HERE, os.environ.get("CPR") or ("cpr.exe" if os.name == "nt" else "cpr")), g, df, out + ".tbest.bin", "%.9f" % thr, "0", "100000000", "2"], capture_output=True, text=True)
print(r.stdout.strip())
b0 = read(out + ".tbest.bin")
bs = {}
for k, v in found.items():
    if k[0] not in bs or v < bs[k[0]]:
        bs[k[0]] = v
ok = len(b0) == len(bs) and all(abs(bs[k[0]] - v) < 1e-9 for k, v in b0.items())
print("mode 0: %d start states with a chain; equal to the python minimum per start: %s" % (len(b0), ok))
print("RESULT %s" % ("PASS" if same and ok and dv < 1e-9 else "FAIL"))
if not same:
    mis = [k for k in found if k not in en]
    print("missing in cpr: %d, by length %s" % (len(mis), np.bincount([len(k) for k in mis]).tolist()))
    for k in mis[:6]:
        reds = []
        for u, v in zip(k[:-1], k[1:]):
            for q in range(sl[u], sl[u + 1]):
                if al[q] == v:
                    reds.append(rl[q])
        print("   ", len(k), "reds", reds, "m2", [int(m2[i]) for i in k], "groups", [gl[i] for i in k], "rc %.4f" % found[k])
