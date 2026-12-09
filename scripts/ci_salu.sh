#!/bin/bash
# SPDX-License-Identifier: MIT
# U-SALU checks, run by scripts/ci.sh (on nod). Fast: no recorder, no rocjitsu launch.
#   1. the generated SALU forms (RjIsa/Exec/Gen/Cdna4/Salu.lean) equal a fresh
#      tools/exec_gen/salu.py run on the pinned rocjitsu sources;
#   2. isatest_o1 replays the committed SOP fixture shards (every record of a class with a U-SALU
#      budget is a fixture): every SALU record passes and every budgeted class passes at the
#      callback boundary (tools/exec_gen/check_salu_o1.py --fixtures).
# The full-corpus check (not run here) is check_salu_o1.py on the isatest_o1 --results of the SOP
# shards of oracle/isarec/records with the manifest inventory/isa/cdna4/o1_manifest.json.
#
#   RJ  emulation/rocjitsu of the pinned rocm-systems checkout
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fix=oracle/isarec/fixtures

step "generated SALU forms: regenerate and compare"
python3 -I tools/exec_gen/salu.py "$RJ" --check

step "O1 replay of the SALU fixture shards (isatest_o1)"
lake build isatest_o1
for f in "$fix"/SOP1-*.jsonl.gz "$fix"/SOP2-*.jsonl.gz "$fix"/SOPC-*.jsonl.gz "$fix"/SOPK-*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_o1 --partial --manifest $fix/manifest.json \
  --comparator oracle/isarec/comparator.json --results "$tmp/results.json" "$tmp"/*.jsonl \
  > "$tmp/o1.log" || { cat "$tmp/o1.log"; exit 1; }
grep -E '^isatest_o1:' "$tmp/o1.log"
python3 -I tools/exec_gen/check_salu_o1.py --fixtures "$tmp/results.json" > "$tmp/check.log" ||
  { grep -E '^FAIL|^SALU' "$tmp/check.log"; exit 1; }
grep -E '^SALU' "$tmp/check.log"

echo "PASSED: salu"
