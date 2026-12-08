"""plant.py DAT.npz OUT_PREFIX PIECES.pkl NEW.pkl - planted control of the fixing and the complete search.  README.md, "Controls".
DAT.npz must hold a start plan (prep.py --start); with the record plan of 992 the control reads:
1. Which pieces of the start plan are in the list of pieces that passed fix.py?
2. NEW.pkl = the same pieces + the missing chains of the start plan at their stages, each with its cost lowered by its share of the
   discount (plan value - target), so that the planted route costs exactly the target.  search.py on NEW.pkl must then end with a
   complete route of that value: the search finds a route that is there, and the plan's other pieces survived the fixing.
A planted piece is an extra column; it is not a piece of the real instance, and the value of the planted route is not a plan value.

Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE."""
import os, sys, pickle
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import route10
C = route10.load(sys.argv[1], sys.argv[2], 4, 6, 3, 1, route10.CPR, lambda *x: None)
pp = pickle.load(open(sys.argv[3], "rb"))
pch, pbl, pv = route10.plan_pieces(C)
cs = {(tuple(int(v) for v in c[0]), c[1]): c[2] for c in pp["chains"]}
bs = {(b[0], tuple(b[1]), b[2], b[4]): b[3] for b in pp["blocks"]}
mc = [j for j, c in enumerate(pch, 1) if (tuple(int(v) for v in c), j) not in cs]
mb = [j for j, b in enumerate(pbl) if (b[0], tuple(b[1]), b[2], j) not in bs]
print("start plan %d: chains of %s groups, blocks of %s trails" % (pv, [len(c) for c in pch], [len(b[1]) for b in pbl]))
print("in the fixed list (target %d): chains at stages %s, blocks after %s chains" % (pp["target"], [j for j in range(1, len(pch) + 1) if j not in mc], [j for j in range(len(pbl)) if j not in mb]))
print("missing: chains at stages %s (groups %s), blocks after %s chains" % (mc, [len(pch[j - 1]) for j in mc], mb))
if mb or not mc:
    print("CONTROL NOT BUILT (a block of the plan is missing, or nothing to plant)"); sys.exit(0)
disc = (pv - pp["target"]) / len(mc)
for j in mc:
    pp["chains"].append((np.array(pch[j - 1]), j, route10.chain_cost(C, pch[j - 1]) - disc))
pickle.dump(pp, open(sys.argv[4], "wb"))
print("planted: %d chain(s) of the start plan with the cost lowered by %.1f each -> the planted route costs %d; written %s" % (len(mc), disc, pp["target"], sys.argv[4]))
