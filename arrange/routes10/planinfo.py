"""planinfo.py DAT.npz - the start plan of a data file written by prep.py --start: its chains (runs of groups), its
blocks (runs of big trails) and the W of its links by kind, to compare with the limits of README.md (small-big and
big-small W <= 6, big-big W <= 3).  README.md, "Results".

Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE."""
import sys

import numpy as np

z = np.load(sys.argv[1])
if "plan" not in z.files:
    sys.exit("no start plan in %s (prep.py --start)" % sys.argv[1])
NG = int(z["NG"])
pt = z["plan"].tolist(); pw = z["plan_w"].tolist()
runs = []
for o, _, _ in pt:
    k = "g" if o < NG else "b"
    if runs and runs[-1][0] == k:
        runs[-1][1] += 1
    else:
        runs.append([k, 1])
print("start plan %d: chains of %s groups, blocks of %s big trails" % (float(z["plan_val"]), [n for k, n in runs if k == "g"], [n for k, n in runs if k == "b"]))
names = {(False, True): "small-big", (True, False): "big-small", (True, True): "big-big"}
for key, nm in names.items():
    w = sorted(int(pw[q]) for q in range(len(pt) - 1) if (pt[q][0] >= NG, pt[q + 1][0] >= NG) == key)
    print("%s links: W %s" % (nm, w))
