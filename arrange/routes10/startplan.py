"""startplan.py BASE.txt PLAN OUT.pkl [--cache DIR] - a plan file as the start plan of prep.py --start: the order of its
objects (groups and big trails, where their first event stands), the exact cuts and modes for that order (agm.py,
tl10.py) and its 2 cost.  With control-992.plan this is the plan of 992 that the controls of
README.md use.  Prints the 2 cost and the length of the word.

Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE."""
import os
import sys
import pickle

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import agm  # noqa: E402

a = sys.argv
base, plan, out = a[1], a[2], a[3]
M = agm.Model(base, cap=7, seed=1, cache=a[a.index("--cache") + 1] if "--cache" in a else None, log=lambda *x: None)
order = M.order_of_plan(plan)
v, st, ev, L = M.solve_order(order)
pickle.dump(dict(order=order, states=st, val=v, length=L), open(out, "wb"))
print("start plan: %d objects, 2 cost %d, length %d -> %s" % (len(order), v, L, out))
