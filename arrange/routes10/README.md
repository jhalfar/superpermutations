# The n = 10 word of 4,034,854 letters and the route search that found it

On 8 December 2026 I found, with this search, a superpermutation on 10 symbols of 4,034,854 letters, one letter shorter
than my W-0062 and Jay Pantone's W-0082 (both 4,034,855). It is [W-0287](https://superpermutations.com/w/W-0287) on the
Superpermutation Almanac. It uses the same closed trails as W-0062, so the same selection; only the order of the
pieces and where they are cut changed. The structure is rumstd's: groups of seven small trails, each written as a
path or closed into a loop, in chains. The construction is Jay Pantone's.

The word is `words/superpermutation-10-4034854.txt.xz` and its plan `plan/trailsearch-10-4034854.plan`. This folder
holds the search: Python and one C program, the prices it ran at, and a script that reruns every step and compares
what it prints with the numbers below.

## Rebuilding the word

The plan is written against the base word of `reproduce/`, which `reproduce/tools/geng.py` builds from the n = 10
selection (the selection of W-0062). Nothing else is needed, and nothing is downloaded. From the top of the
repository:

```sh
mkdir -p work
python3 reproduce/tools/geng.py reproduce/selections/n10-selection.txt work/n10-base.txt --table work/n10-base.tsv
python3 reproduce/tools/applyplan.py work/n10-base.txt work/n10-base.tsv plan/trailsearch-10-4034854.plan work/superpermutation-10-4034854.txt
python3 reproduce/tools/check_min.py 10 work/superpermutation-10-4034854.txt
sha256sum work/n10-base.txt work/superpermutation-10-4034854.txt
```

`tools/trailsearch.c` rebuilds the same file: `./trailsearch work/n10-base.txt rebuilt.txt --plan-in
plan/trailsearch-10-4034854.plan --time 0`. Expected:

| | |
|---|---|
| base word | 4,036,801 letters, SHA-256 `0ccfcddc26ed6a3268d38dabd8398c308cdf3a14e0d957c88fa554c9ecbd48c3` (as in `reproduce/`) |
| plan | 352 events, 350 trails (four segments: two groups written as loops) |
| word | 4,034,854 letters; the file (word and a line feed) `707d9d6b5c911d1590a09d72283d760f2c5fc953d12b4f0d11a61e8d28db11d7`, the letters alone `df371ea37ca19aae8ec35cb728e5fa274efd2625e93024a785d6f4dd536de768` |
| `check_min.py` | `VALID: every permutation occurs`, 2,348 repeated occurrences |
| `tools/delcheck.c` | `"missing_permutations":0`, `"coverage_preserving_deletions_count":0` |

The archive in `words/` unpacks to the same file. The word also passed Pantone's `literal_check --deletions` and
`tools/prepub/` (six settings of `tools/trailsearch.c` for 300 seconds each on 4 threads and the fixed-order pass:
none of them shortened it). That check was not repeated with longer runs.

## The class of words

The pieces are those of `reproduce/` at n = 10: 48 groups of seven small trails and 14 big trails. A word of class A
crosses every object once. A group is written in one run, entered at one cut and left at another (its exact table
`M_g[y, x]` from `../gt.py`), or closed into a loop and hung on one cut of one of its trails, which is then written in
two segments (rumstd's device; the diagonal of the table). A big trail is written once, in one piece. Consecutive
objects are joined with the largest overlap, at most 7 letters. This is the class of `../tl10.py`: for a given order of
the 62 objects it chooses the cuts and modes exactly. The cost of a word is counted in half letters (the "2 cost" of
`tl10.py`): a word of 2 cost $`c`$ has $`4{,}034{,}359 + \lceil c/2 \rceil`$ letters. W-0062 has 2 cost 992; the new word has 990.

`../chain10.py` searched a smaller family: 8 whole chains of six groups and blocks of big trails between them. Its
best word was W-0062, and no word of 8 whole chains is shorter. The new word does not have that form.

## The model: chains, blocks and routes

In an order of the 62 objects a chain is a maximal run of groups and a block is a maximal run of big trails with
the links at its two ends. A word with m chains is a route

```
E -> block 0 -> chain 1 -> block 1 -> chain 2 -> ... -> chain m -> block m -> E
```

where E is the start or the end of the word, and block 0 or block m may be a single link from E to a cut or back.
Consecutive pieces meet at the same small cut. The cost of a chain is the sum of its group states M and of the links
W between them; the cost of a block is its links (or the end values D at E). The word costs the sum over its pieces.

The relaxation, which I call a route, keeps the rule inside a piece (a chain never repeats a group, a block never
repeats a big trail) and drops it across pieces: a group may appear in two chains, a trail in two blocks. Every word
of class A with m chains is a route that covers every group and every trail once. Cutting the order at the changes
between groups and big trails gives it.

## The bound

For any prices gam (one per group) and tau (one per big trail), every word with m chains satisfies

```
2 cost >= sum gam + sum tau + min over routes of (cost - gam of its groups - tau of its trails).
```

This is weak duality: a word is a route whose groups and trails are each counted once. The minimum over routes is a
shortest path over the stages j = 1 .. m ("the j-th chain"), computed backwards in `route10.stage_potentials`: the
cheapest chain from each state at stage j, followed by the cheapest block to a state of stage j + 1, and so on. The
2 cost is an integer, so a bound above 990 rules out a word of 990 or less with that number of chains, and a bound
above 989 rules out 989 or less.

Any prices give a valid bound. Good prices come from the master (below). The prices of the runs in the table are in
`prices/`, so the bounds can be checked without the master and without a solver.

## Chains: cpr.c

A state of a group is a pair (entry cut, exit cut) with its cost M. With p(s) = (M_s - 12)/2 and, for an arc between
states i and j over a link of weight W, red(i, j) = 2 (W - 8) + (M_i - 12) + (M_j - 12), which is never negative on
the listed arcs (`route10.load` asserts it), a chain of L groups costs

```
sum M + sum W = 20 L - 8 + p(first) + p(last) + (sum of red over its L - 1 arcs) / 2.
```

So the chain with the smallest reduced cost is a prize-collecting path: collect gam_g - 20 at most once per group,
pay red/2 per arc and p at the two ends. `cpr.c` finds it by depth-first search from every start state, with the
groups used in a 64-bit set, and cuts a branch when the cost so far plus a lower bound of every completion reaches the
threshold. The lower bounds are (each holds for every completion):

1. the largest prizes among the unused groups, against win(k)/2, where win(k) comes from the window fact: any 6
   consecutive arcs of a chain of different groups have a red sum of at least 4 (`t_win.py` checks it on the data
   file, over all small-small links with W up to 12);
2. the cheapest walk of 1 to 5 arcs from the state, for completions of at most 5 arcs;
3. the walk bound with the windows inside: the cheapest walk from (state, arcs in the open window, red in the open
   window) in which every completed window has red at least 4, groups may repeat, and every prize is capped at 1/3;
   the prizes above 1/3 of the unused groups are added back as a sum. With the cap a closed walk pays at least 2 per 6
   arcs and collects at most 2, so the minimum exists (Bellman-Ford sweeps). When no group has a price above 20 1/3
   this bound is the exact value of the walk relaxation;
4. the next arc's red plus bound 1 without that arc.

Mode 0 gives the cheapest chain per start state, mode 1 every chain below the threshold. There is a node limit per
start state. A start state that reaches it in mode 0 gets a proved lower bound instead of its value: the search is
repeated with thresholds rising in steps of 0.2, each inside the node limit, and a search that ends without a chain
below t proves that the value is at least t. With these lower bounds in place of the values the stage values stay
lower bounds, so the bound is valid whatever the node limit; the limit only costs sharpness. With the limit of
200,000 nodes of the runs below, 866 start states reached it in the bound for 1 to 3 chains and 35 in the bound for
5 chains; no other bound in the table had one.

## Blocks: the list of paths

With links between big trails of W at most 3, the 293,713 listed big cuts have 289,920 links among them. Every path
of big cuts with all trails different is listed level by level (`route10.paths`): 2,806,209 paths of 1 to 14 cuts
(`count_paths.py`). A pass over all blocks is then three array steps (links in, the path list, links out), and no
trail repeats inside a block.

## The master: finding good prices

`master.py` solves the linear programme with all pieces (chains and blocks at their stages) as columns and the rows
"every group once, every trail once, flow at every (small cut, stage), one block from E, one block to E", on a
growing pool of pieces. Its duals, smoothed towards the best prices seen, are priced by the route search, and the
cheap routes found go into the pool as pieces. Every few rounds an exact route search at the current prices gives a
valid bound, and the best one is written with its prices. The best bound over all prices equals the value of this
programme, but no claim here uses the value of the programme: every bound is the route search at fixed prices.

The master needs Gurobi (`gurobipy`); it is needed only to find prices. The runs boxed the group prices at 20 1/3
(`--keepbox --gu 20.333333`), which makes bound 3 of `cpr.c` exact and a bound search take minutes; the box can only
make the bound weaker. Without it almost every start state passed 200,000 nodes.

## Fixing and the complete search

When the bound is not above the target T, `fix.py` keeps only the pieces that can lie in a word of 2 cost T or less.
With the stage values from the back and the same search on the reversed graph from the front, a piece can lie in such
a word only if

```
sum gam + sum tau + cheapest prefix + reduced cost of the piece + cheapest suffix <= T.
```

The word's own prefix and suffix are routes, and the stage values are lower bounds of every route, so no piece of
such a word is lost. Every chain that passes is listed by `cpr` in mode 1, every block from the path list.

`search.py` then looks for a route over the kept pieces that uses every group and every trail once. It goes forward
over the stages; a state is (small cut, set of groups used, set of trails used) with its cheapest cost, and chains or
blocks with the same ends and the same set are merged. It is exhaustive over the kept pieces and returns the cheapest
covering route or "none"; there is no solver, time limit or tolerance in it. With `--prune` a state is dropped when
its reduced cost so far plus the stage value of the rest is above T; the stage values are lower bounds, so no word of
T or less is lost. The route found is valued exactly by `agm.py` (the model of `../tl10.py`) and written as a plan.

`fix.py` can also hand the kept pieces to an integer programme (without `--nomip`, needs Gurobi). At 5 chains it
stayed in the root for 12 minutes on 78,708 chains and 10,000 blocks, where `search.py` answered in 3 seconds. No
result here uses it.

## Results

Inside the limits of the next section, with T = 990:

| chains | bound | words of 990 or less | how |
|---|---|---|---|
| 1 to 3 | 993.1702 | none | bound |
| 4 | 991.1013 | none | bound |
| 5 | 989.99996 | none | fixing (78,708 chains, 10,000 blocks), complete search |
| 6 | 989.6666 | none | fixing (2,083,217 chains, 36,346 blocks), complete search |
| 7 | 989.3333 | 990, none of 989 | fixing (14,991,691 chains, 59,049 blocks), complete search with pruning |
| 8 | 990.1414 | none | bound (at the prices of 7 chains) |
| 9 to 15 | 990.9494 | none | bound (at the prices of 7 chains) |

So inside these limits the smallest 2 cost of class A on these pieces is 990, and only words of 7 chains reach it.
The word has chains of 6, 5, 1, 24, 1, 5 and 6 groups, with blocks of 2, 2, 3, 3, 2 and 2 big trails between them; it
starts and ends with a chain. W-0062 has five chains (18, 6, 6, 6 and 12 groups) and blocks of 4, 3, 3 and 4 big
trails. More than 15 chains are impossible: a block between two chains holds at least one of the 14 big trails.

W-0062 itself is not inside the limits below. Its plan on this base is `reproduce/plan/n10-4034855.plan`, which
writes W-0062 letter for letter. In its order, with the cuts that `tl10.py` chooses (2 cost 992, as W-0062), one link
between two big trails has W 4, and item 4 of the list below allows at most 3. Its other links are inside the
limits. The step `w0062` of `run.sh` prints its chains, blocks and the W of every link (`startplan.py`,
`prep.py --start`, `planinfo.py`).

## The limits

Each result above holds for class A with these choices fixed:

1. Group states of slack 2: a state's cost M is at most 2 above the cheapest state of its group (at most 14), plus
   every loop. The window fact is checked only for these states.
2. Links between small trails of W at most 8, and links of W 9 to 12 whose excess over the cheapest possible arc is at
   most 4 (`--xbud 4`). Links of W 13 or more are not in the data file.
3. Links between a small and a big trail of W at most 6 (`--wsb 6`).
4. Links between big trails of W at most 3 (`--wbb 3`).
5. The base word of `reproduce/` as it is spelled there.
6. Group prices boxed at 20 1/3 in the master. This only weakens a bound.
7. A node limit of 200,000 per start state in `cpr`. Start states over it get proved lower bounds, so this only
   costs sharpness.
8. `fix.py` stops when more than 3 million chains (20 million at 7 chains) or 300,000 block paths per stage pass. A stop
   is reported as "too wide", never as "none".
9. Class A: every object is crossed once, every big trail is written in one piece.

I also widened one limit at a time at target 989 (a word of 4,034,853 letters would need 2 cost 988, so this decides
4,034,853 as well). With `--xbud 5`, `6` and `8` (every W 9 to 12 link of the data file) the bounds for 1 to 8 and more
chains did not move. With `--wsb 7` (`prep.py --wsb 7`) the bounds stayed above 989 up to 8 chains; for 9 chains the
bound was exactly 989.0000 and for 10 to 15 chains 988.6667, and fixing and the complete search found no word of 989 or
less (2,248,431 chains and 69,394 blocks; 13,251,785 chains and 144,581 blocks). On another spelling of the same base
word, with the two letters of every loop exchanged (not in this repository), no number of chains reached 989 either.

What was not run: links between big trails of W 4. There are 367,236,444 trail-different paths of up to 7 big cuts
then, and the next level has 811 million, so the explicit path list does not fit; a block search over (big cut, set of
trails) would be needed, and I have not finished one. Also not run: two wider limits together, states of slack 3
(this needs the window fact there first), and words outside class A (a big trail in two segments, a group crossed
twice).

## What is proved and what is computed

Proved by the arguments above: every word of class A inside the limits is a route; the bound holds for every price
vector; the lower bounds of `cpr.c` hold given the window fact; fixing keeps every piece of a word of T or less;
the complete search is exhaustive over the kept pieces.

Computed, by one implementation each: the window fact (`t_win.py`; an earlier program of mine that counted it by
another method gave the same, and it is not in this folder), the data file, every bound in the table, the piece
counts, and the answers of the complete search. The plan of 990 does not depend on any of this being right: it is a
plan, and the word it writes is checked by three programs.

Not validated: the path list against an independent search for blocks. The "none" answers rest on the fixing keeping
every piece, and the controls below test that only on the pieces of known plans.

## Controls

- `t_cpr.py`: random prices, every chain below a threshold listed by a plain Python search that uses only red and p
  at least 0, against `cpr` in mode 1 (the same set and the same values) and mode 0 (the same minimum per start state).
  Seeds 1, 2 and 4 (seed 4 with three prizes above the cap): PASS.
- `t_lb.py`: a node limit of 300 against a run that no start state reaches: no lower bound above the value, and the
  exact values equal. PASS with 26,439 start states over the limit.

The planted controls need a known word inside the limits, and W-0062 is not one (see above). They use
`control-992.plan`, another word of 4,034,855 letters on the same base: one of the 25 plans of 992 that
`../chain10.py` finds, with chains of 24, 6, 6, 6 and 6 groups and blocks of 4, 4, 3 and 3 big trails. Its word
passes `tools/delcheck.c` with no permutation missing. It is not W-0062, also after renaming the letters or reading
it backwards. With the letters renamed 0, 1, 2, ... in the order of their first occurrence, W-0062 has the SHA-256
`9e0d4557ed9f0b317cf64ae427b7624c902c8933916e4c87e85175eb9b4eace4` (the hash on the Almanac), the control word
`84926716801b004235c72b9e82b202190d23d978134af7ffb7ec22d77777357a`, and the control word read backwards
`fc86df413526d850feec5cb2e8c7fb84427f423098282b9bbbefe335b923af8a`. `startplan.py` and `prep.py --start` turn it into
the start plan of the data file.

- It is a route of the model (chains 480 + 112 + 116 + 112 + 114 = 934, blocks 58), and the programme on its pieces
  alone is 992.0000. Fixing at 992 with the prices of 5 chains keeps every chain of it. (These two ran in the
  original runs; `run.sh` does not repeat them.)
- `plant.py` (step `control`): in the list kept for 5 chains at 990, all blocks and the four short chains of this plan
  are present; its chain of 24 groups is not (it costs 480, while a chain of 24 groups at the bound costs 478). With
  that chain added at 478, `search.py` finds a route of 990, in the plan's order.
- The 7-chain run is itself a positive case: the search returned a route, `agm.py` values it at 990, and the word has
  the predicted length.
- `search.py --prune` repeats "none" at 5 and 6 chains.

## Running it

`run.sh WORK [STEP ...]` runs the steps from the top of the repository and prints `ok` or `DIFFERENT` against the
numbers here. Python 3 with numpy, a C compiler with OpenMP; `PYTHON`, `THREADS` (4) and `CC` (gcc) choose them.
Times are wall time on 4 threads of a desktop machine while other jobs ran; memory is the peak of the process.

| step | what | time, memory, disk |
|---|---|---|
| `base` | the base word and its table (`reproduce/tools/geng.py`) | 1 s |
| `data` | `prep.py`: `WORK/n10.dat.npz` | 40 s, 5.2 GB, 205 MB |
| `cpr` | `gcc -O2 -fopenmp -o WORK/cpr cpr.c -lm` | 1 s |
| `tests` | `t_win.py`, `count_paths.py`, `t_cpr.py` (seeds 1, 2, 4), `t_lb.py` | 7 minutes, 0.8 GB |
| `bounds` | `bound.py` at the prices of `prices/` for 1 to 3, 4, 5, 6, 7, 8 and 9 to 15 chains | 10 minutes, 1 GB |
| `m5`, `m6` | `fix.py` and `search.py --prune` at 990: "none" | 4 and 6 minutes, 0.8 and 3.3 GB |
| `m7` | the same for 7 chains: the plan of 990, compared with `plan/trailsearch-10-4034854.plan` | 29 minutes, 18 GB |
| `render` | the word from the plan, and its SHA-256 | 1 s |
| `control` | the planted control on the pieces of `m5` (after `m5`) | 2.5 minutes, 5.2 GB |
| `w0062` | the plan of W-0062 in this model: chains 18, 6, 6, 6, 12; one big-big link of W 4 | 46 s, 5.2 GB |
| `master` | `master.py` for 7 chains from the prices of 5 chains (needs Gurobi) | about 20 minutes |

The prices in `prices/` are those of the original runs (`m1_3`, `m4`, `m5`, `m6`, `m7`; 8 and 9 to 15 chains used
`m7`). Other prices give other bounds; the table needs prices at least as good. The master with other settings, or
another version of Gurobi, finds other prices.

## Files

| file | what it is |
|---|---|
| `prep.py` | the data of a base word: states, small-small links with their excess, small-big and big-big links |
| `agm.py` | the arrangement model: the groups, their exact tables and loops, an order valued exactly and written as a plan (on `../countn.py`, `../top.py`, `../grp.py`, `../gt.py`, `../fdp.py`, `../tl10.py`) |
| `route10.py` | the shared parts: the chain graph for `cpr`, the big side, the path list, the stage passes, the traces |
| `cpr.c` | the chain pricer |
| `master.py` | the master: prices and bounds (Gurobi) |
| `bound.py` | one bound search at given prices |
| `fix.py` | fixing; the optional integer programme |
| `search.py` | the complete search over the kept pieces, and the plan |
| `count_paths.py` | the number of trail-different paths of big cuts |
| `startplan.py`, `plant.py` | the start plan for the controls, the planted control |
| `planinfo.py` | the chains, blocks and link W of a start plan |
| `control-992.plan` | the plan of 992 of the controls (a word of 4,034,855 letters) |
| `t_win.py`, `t_cpr.py`, `t_lb.py` | the window fact, `cpr` against a plain search, `cpr`'s lower bounds |
| `prices/` | the prices of the runs in the table (JSON: `gam` for the 48 groups, `tau` for the 14 big trails, the bound found there, the chain numbers and limits) |
| `run.sh` | the steps with the numbers they must print |

These are my working scripts with headers added and with these edits: file names, the folder of the pricer and the
cache of the group tables are arguments or come from the folder of the script; the prices can be read from JSON;
`fix.py` imports Gurobi only for the integer programme; `t_win.py` reads the data file of `prep.py` instead of the
file of the earlier program. The programs that ran the searches had other names (`ch10.py` is `route10.py`, `rm.py`
`master.py`, `bs.py` `bound.py`, `im.py` `fix.py`, `dp.py` `search.py`, `ctl.py` `plant.py`, `bcount.py`
`count_paths.py`). The block search for big-big W 4 and the designs I dropped on the way (links as explicit columns,
blocks priced as walks that could repeat a trail) are not here.
