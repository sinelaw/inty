#!/usr/bin/env bash
# The whole leanmin pipeline: minimize the proofs under lean/Inty, drop
# unreachable theorems, rebuild, and check that no statement or definition
# changed. Run from anywhere; edits lean/Inty/*.lean in place (commit first).
#
#   tools/leanmin/run.sh [--resume] [--remove-dead] [extra `minimize` flags...]
#
#   --resume       continue an interrupted run (jobs already saved are skipped)
#   --remove-dead  delete unreachable theorems (by default they are only
#                  reported: one a proof doesn't use may still be API worth
#                  keeping, see RESULTS.md)
# e.g. tools/leanmin/run.sh --jobs 8 --no-automation
set -euo pipefail
cd "$(dirname "$0")/../.."          # lean/
OUT=.lake/leanmin
mkdir -p "$OUT"
RESUME="" DEAD=0 ARGS=()
for a in "$@"; do
  case "$a" in
    --resume) RESUME=--resume ;;
    --remove-dead) DEAD=1 ;;
    *) ARGS+=("$a") ;;
  esac
done
MIN=(python3 tools/leanmin/leanmin.py)

echo "== building the project and leanmin"
lake build
(cd tools/leanmin && lake build)

if [[ -z "$RESUME" || ! -f "$OUT/before.json" ]]; then
  echo "== recording every statement and definition"
  "${MIN[@]}" snapshot "$OUT/before.json"
fi

echo "== minimizing proofs (log: $OUT/minimize.log)"
"${MIN[@]}" minimize $RESUME --results "$OUT/results" --report "$OUT/report.json" \
  "${ARGS[@]}" 2>&1 | tee "$OUT/minimize.log"

echo "== rebuilding"
lake build

echo "== unreachable theorems"
if [[ $DEAD == 1 ]]; then
  "${MIN[@]}" dead --remove --report "$OUT/dead.json"
  lake build
else
  "${MIN[@]}" dead --report "$OUT/dead.json"
fi

echo "== checking no statement or definition changed"
"${MIN[@]}" snapshot "$OUT/after.json"
"${MIN[@]}" compare "$OUT/before.json" "$OUT/after.json"
echo "== done: report in $OUT/report.json; review with git diff"
