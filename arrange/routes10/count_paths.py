"""count_paths.py DAT.npz OUT_PREFIX [wbb 3] [wsb 6] - number of big-cut paths with all trails different (the cores of blocks),
by number of cuts.  The size of the explicit path list of route10.paths (README.md, "Blocks").

Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE."""
import os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import route10
t0 = time.time()
C = route10.load(sys.argv[1], sys.argv[2], 4, int(sys.argv[4]) if len(sys.argv) > 4 else 6, int(sys.argv[3]) if len(sys.argv) > 3 else 3, 1, route10.CPR, lambda *x: print(*x, flush=True))
b = np.arange(C.nb); mask = np.left_shift(np.int64(1), C.tb[b].astype(np.int64))
tot = 0
for k in range(1, 15):
    tot += len(b)
    print("paths of %d cuts: %d (total %d) [%.0fs]" % (k, len(b), tot, time.time() - t0), flush=True)
    if len(b) == 0 or len(b) > 60000000:
        break
    cnt = C.BB_p1[b + 1] - C.BB_p1[b]
    rep = np.repeat(np.arange(len(b)), cnt)
    l = C.BB_by1[C.BB_p1[b[rep]] + (np.arange(len(rep)) - np.repeat(np.cumsum(cnt) - cnt, cnt))]
    b2 = C.BB2[l]; bit = np.left_shift(np.int64(1), C.tb[b2].astype(np.int64))
    ok = (mask[rep] & bit) == 0
    b = b2[ok]; mask = mask[rep[ok]] | bit[ok]
print("END")
