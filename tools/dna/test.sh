#!/bin/bash
# test.sh - builds dnascan and detour, then checks the JSON and the pictures of dna.py against the bot's own output
# for W-0062, W-0205 and W-0206 (golden/). Needs gcc and Python 3.10+; Pillow only for the pictures.
#
# Part of github.com/jhalfar/superpermutations.  Apache License 2.0, see LICENSE and NOTICE.
#
# usage: bash tools/dna/test.sh
HERE=$(cd "$(dirname "$0")" && pwd)
PY=${PYTHON:-$(command -v python3 || command -v python)}
[ -n "$PY" ] || { echo "Python 3 is needed"; exit 1; }
export PYTHONDONTWRITEBYTECODE=1
"$PY" -I "$HERE/dna.py" build || exit 1
exec "$PY" -I "$HERE/test.py"
