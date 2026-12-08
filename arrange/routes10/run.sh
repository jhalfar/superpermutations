#!/bin/bash
# run.sh WORK [STEP ...] - the steps of README.md, with the numbers they must print.  Run it from anywhere; WORK is the
# folder for everything that is written.  Each step prints its last lines and "ok" or "DIFFERENT" against the README.
#
#   base      reproduce/tools/geng.py: the base word of the n = 10 selection and its table           (1 s)
#   data      prep.py: WORK/n10.dat.npz                                                                (40 s, 5 GB)
#   cpr       the chain pricer from cpr.c: WORK/cpr (WORK/cpr.exe on Windows)
#   tests     t_win.py, count_paths.py, t_cpr.py (seeds 1, 2 and 4), t_lb.py                          (about 7 min)
#   bounds    bound.py at the published prices: 1-3, 4, 5, 6, 7, 8 and 9-15 chains                    (about 10 min)
#   m5 m6 m7  fix.py and search.py --prune at target 990 for 5, 6 or 7 chains; m7 writes the plan of 990
#             (m5 4 min; m6 6 min; m7 about 30 min and 18 GB)
#   render    reproduce/tools/applyplan.py: the word from plan/trailsearch-10-4034854.plan, and its hashes (1 s)
#   control   planted control on the pieces of m5 with control-992.plan (startplan.py, prep.py --start, plant.py,
#             search.py); needs the step m5 first                                                      (3 min, 5 GB)
#   w0062     the plan of W-0062 (reproduce/plan/n10-4034855.plan) here: chains, blocks, link W     (1 min, 5 GB)
#   master    master.py for 7 chains from the prices of 5 chains (needs Gurobi; about 20 min): new prices
#
# Default steps: base data cpr tests bounds render.  Environment: PYTHON (python3), THREADS (4), CC (gcc).
#
# Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE.
set -u
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
H=$(cd "$(dirname "$0")" && pwd)
R=$(cd "$H/../.." && pwd)
W=${1:?usage: bash run.sh WORK [STEP ...]}
shift
mkdir -p "$W/run" || exit 2
W=$(cd "$W" && pwd)
PY=${PYTHON:-python3}
T=${THREADS:-4}
case "$(uname -s)" in MINGW* | MSYS* | CYGWIN*) EXE=cpr.exe ;; *) EXE=cpr ;; esac
export CPR=$W/$EXE
D=$W/n10.dat.npz
STEPS=${*:-base data cpr tests bounds render}

# check LOG TEXT: "ok" when the log holds TEXT, else "DIFFERENT"
check() {
  if grep -qF -- "$2" "$1"; then echo "  ok: $2"; else echo "  DIFFERENT: expected \"$2\" in $1"; fi
}

for s in $STEPS; do
  echo "== $s ($(date '+%F %T'))"
  case $s in
  base)
    $PY "$R/reproduce/tools/geng.py" "$R/reproduce/selections/n10-selection.txt" "$W/n10-base.txt" --table "$W/n10-base.tsv" > "$W/base.log" 2>&1
    tail -1 "$W/base.log"
    check "$W/base.log" "base word 4036801 letters"
    sha256sum "$W/n10-base.txt" | tee "$W/base.sha"
    check "$W/base.sha" "0ccfcddc26ed6a3268d38dabd8398c308cdf3a14e0d957c88fa554c9ecbd48c3"
    ;;
  data)
    $PY "$H/prep.py" "$W/n10-base.txt" "$D" > "$W/data.log" 2>&1
    cat "$W/data.log"
    check "$W/data.log" "states 42672"
    check "$W/data.log" "END (done)"
    ;;
  cpr)
    ${CC:-gcc} -O2 -fopenmp -o "$CPR" "$H/cpr.c" -lm && echo "  ok: built $CPR"
    ;;
  tests)
    $PY "$H/t_win.py" "$D" > "$W/t_win.log" 2>&1
    tail -2 "$W/t_win.log"
    check "$W/t_win.log" "has a red sum >= 4 (slack 2, W <= 12): TRUE"
    $PY "$H/count_paths.py" "$D" "$W/run/cnt" > "$W/count_paths.log" 2>&1
    grep -E "^chain graph|^big side|^paths of 14" "$W/count_paths.log"
    check "$W/count_paths.log" "5396160 state arcs"
    check "$W/count_paths.log" "(total 2806209)"
    for args in "1" "2" "4 0.15 3"; do
      set -- $args
      $PY "$H/t_cpr.py" "$W/run/cnt.graph.bin" "$W/run/tc$1" $args > "$W/t_cpr_$1.log" 2>&1
      head -1 "$W/t_cpr_$1.log"
      check "$W/t_cpr_$1.log" "RESULT PASS"
    done
    $PY "$H/t_lb.py" "$W/run/cnt.graph.bin" "$W/run/tl" 1 300 > "$W/t_lb.log" 2>&1
    tail -2 "$W/t_lb.log"
    check "$W/t_lb.log" "PASS"
    ;;
  bounds)
    # 5 chains: the bound is 989.99996, printed as 990.0000 with four decimals; it is not above 990, so step m5 decides it
    for spec in "1:3 m1_3 993.1702" "4 m4 991.1013" "5 m5 990.0000" "6 m6 989.6666" "7 m7 989.3333" "8 m7 990.1414" "9:15 m7 990.9494"; do
      set -- $spec
      tag=b${1/:/_}
      $PY "$H/bound.py" "$D" "$W/run/$tag" --m "$1" --duals "$H/prices/$2.json" --xnodes 200000 --threads "$T" > "$W/$tag.log" 2>&1
      grep -E "^bound search" "$W/$tag.log"
      check "$W/$tag.log" "Lagrangian bound $3"
    done
    ;;
  m5 | m6 | m7)
    m=${s#m}
    mc=3000000; [ "$m" = 7 ] && mc=20000000
    $PY "$H/fix.py" "$D" "$W/run/F$m" --m "$m" --duals "$H/prices/m$m.json" --xnodes 200000 --target 990 --nomip --maxcols $mc --threads "$T" > "$W/F${m}_fix.log" 2>&1
    grep -E "^stage|^blocks after" "$W/F${m}_fix.log"
    check "$W/F${m}_fix.log" "END (passes and counts only)"
    $PY "$H/search.py" "$D" "$W/run/F$m" "$W/run/F$m.pieces.pkl" --target 990 --prune --threads "$T" --base "$W/n10-base.txt" > "$W/F${m}_search.log" 2>&1
    grep -E "^pieces|^cheapest|^PLAN|^RESULT" "$W/F${m}_search.log"
    if [ "$m" = 7 ]; then
      check "$W/F${m}_search.log" "PLAN valued exactly for its order: 990, length 4034854"
      cmp "$W/run/F7.len4034854.v990.plan" "$R/plan/trailsearch-10-4034854.plan" && echo "  ok: the plan is plan/trailsearch-10-4034854.plan"
    else
      check "$W/F${m}_search.log" "END (none)"
    fi
    ;;
  render)
    $PY "$R/reproduce/tools/applyplan.py" "$W/n10-base.txt" "$W/n10-base.tsv" "$R/plan/trailsearch-10-4034854.plan" "$W/superpermutation-10-4034854.txt" > "$W/render.log" 2>&1
    cat "$W/render.log"
    check "$W/render.log" "length 4034854"
    sha256sum "$W/superpermutation-10-4034854.txt" | tee "$W/render.sha"
    check "$W/render.sha" "707d9d6b5c911d1590a09d72283d760f2c5fc953d12b4f0d11a61e8d28db11d7"
    ;;
  control)
    $PY "$H/startplan.py" "$W/n10-base.txt" "$H/control-992.plan" "$W/start992.pkl" > "$W/control.log" 2>&1
    $PY "$H/prep.py" "$W/n10-base.txt" "$W/n10s.dat.npz" --start "$W/start992.pkl" >> "$W/control.log" 2>&1
    $PY "$H/plant.py" "$W/n10s.dat.npz" "$W/run/ctl" "$W/run/F5.pieces.pkl" "$W/run/F5ctl.pieces.pkl" >> "$W/control.log" 2>&1
    if [ -f "$W/run/F5ctl.pieces.pkl" ]; then
      $PY "$H/search.py" "$W/n10s.dat.npz" "$W/run/F5ctl" "$W/run/F5ctl.pieces.pkl" --target 990 --prune --threads "$T" >> "$W/control.log" 2>&1
    fi
    grep -E "^start plan|^in the fixed|^missing|^planted|^CONTROL|^cheapest|^RESULT" "$W/control.log"
    check "$W/control.log" "cheapest complete route over the pieces: value 990"
    ;;
  w0062)
    $PY "$H/startplan.py" "$W/n10-base.txt" "$R/reproduce/plan/n10-4034855.plan" "$W/w0062.pkl" > "$W/w0062.log" 2>&1
    $PY "$H/prep.py" "$W/n10-base.txt" "$W/n10w.dat.npz" --start "$W/w0062.pkl" >> "$W/w0062.log" 2>&1
    $PY "$H/planinfo.py" "$W/n10w.dat.npz" >> "$W/w0062.log" 2>&1
    grep -E "^start plan|links:" "$W/w0062.log"
    check "$W/w0062.log" "chains of [18, 6, 6, 6, 12] groups, blocks of [4, 3, 3, 4] big trails"
    check "$W/w0062.log" "big-big links: W [1, 1, 1, 2, 2, 2, 2, 3, 3, 4]"
    ;;
  master)
    $PY "$H/master.py" "$D" "$W/run/M7" --m 7 --tl 1200 --xnodes 200000 --xevery 6 --keepbox --gu 20.333333 --center "$H/prices/m5.json" --threads "$T" > "$W/M7.log" 2>&1
    grep -E "RESULT|^END" "$W/M7.log"
    ;;
  *)
    echo "unknown step $s"; exit 2
    ;;
  esac
done
