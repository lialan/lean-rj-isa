#!/bin/bash
# SPDX-License-Identifier: MIT
# U-MFMA checks (unit p2-mfma), run by scripts/ci.sh (on nod). Fast: committed fixtures only, no
# recorder, no rocjitsu launch (scripts/mfma_full.sh replays the full corpus on demand).
#   1. tools/exec_gen/mfma.py --check: RjIsa/Exec/Gen/Cdna4/Mfma.lean is what the generator emits
#      from the inventory and the lean-rj-arith MFMA entries;
#   2. isatest_o1 replays the committed MFMA fixture shards (every record of the classes with the
#      `mfma` budget, tools/isarec/budgets/mfma.json): no failure, no gap, and every budgeted class
#      passes at the callback and the issue boundary in semantics modes 0, 1, 2, 3 and 7.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fix=oracle/isarec/fixtures

step "generated MFMA forms are up to date (tools/exec_gen/mfma.py --check)"
python3 -I tools/exec_gen/mfma.py --check

step "O1 replay of the MFMA fixtures (isatest_o1)"
lake build isatest_o1
for s in MFMA-00 MFMA-01; do gzip -dc "$fix/$s.jsonl.gz" > "$tmp/$s.jsonl"; done
.lake/build/bin/isatest_o1 --partial --manifest $fix/manifest.json \
  --comparator oracle/isarec/comparator.json --results "$tmp/results.json" "$tmp"/*.jsonl \
  > "$tmp/o1.log" || { cat "$tmp/o1.log"; exit 1; }
grep -E '^isatest_o1:' "$tmp/o1.log"
python3 -I tools/exec_gen/check_o1_mfma.py "$tmp/results.json"

echo "PASSED: mfma"
