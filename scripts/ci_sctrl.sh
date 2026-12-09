#!/bin/bash
# SPDX-License-Identifier: MIT
# U-SCTRL checks, run by scripts/ci.sh (on nod). Fast: no recorder, no rocjitsu launch.
#   1. the generated SCTRL forms (RjIsa/Exec/Gen/Cdna4/Sctrl.lean) equal a fresh
#      tools/exec_gen/sctrl.py run;
#   2. isatest_o1 replays the committed SOP*, SMEM and DS fixture shards: every SCTRL record
#      passes (no failure, gap or not-started record; the family has no decided gap), and every
#      class with a U-SCTRL budget (tools/isarec/budgets/sctrl.json) passes at the callback
#      boundary in each semantics mode 0, 1, 2, 3, 7 and at the issue boundary
#      (tools/exec_gen/check_sctrl_o1.py --fixtures).
# The full-corpus check (not run here) is check_sctrl_o1.py on the isatest_o1 --results of the
# SOP*, SMEM, DS and MUBUF shards of oracle/isarec/records with the manifest
# inventory/isa/cdna4/o1_manifest.json.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fix=oracle/isarec/fixtures

step "generated SCTRL forms: regenerate and compare"
python3 -I tools/exec_gen/sctrl.py --check

step "O1 replay of the SCTRL fixture shards (isatest_o1)"
lake build isatest_o1
for f in "$fix"/SOP*-*.jsonl.gz "$fix"/SMEM-*.jsonl.gz "$fix"/DS-*.jsonl.gz; do
  [ -e "$f" ] || continue
  gzip -dc "$f" > "$tmp/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_o1 --partial --manifest $fix/manifest.json \
  --comparator oracle/isarec/comparator.json --results "$tmp/results.json" "$tmp"/*.jsonl \
  > "$tmp/o1.log" || { cat "$tmp/o1.log"; exit 1; }
grep -E '^isatest_o1:' "$tmp/o1.log"

python3 -I tools/exec_gen/check_sctrl_o1.py --fixtures "$tmp/results.json" > "$tmp/check.log" ||
  { grep -E '^FAIL|^SCTRL' "$tmp/check.log"; exit 1; }
grep -E '^SCTRL' "$tmp/check.log"

echo "PASSED: sctrl"
