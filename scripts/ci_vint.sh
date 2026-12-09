#!/bin/bash
# SPDX-License-Identifier: MIT
# U-VINT checks, run by scripts/ci.sh (on nod). Fast: no recorder, no rocjitsu launch.
#   1. the generated VINT descriptors (RjIsa/Exec/Gen/Cdna4/Vint*.lean) equal a fresh
#      tools/exec_gen/vint.py run on the pinned rocjitsu sources;
#   2. isatest_o1 replays the committed VOP1/VOP2/VOP3/VOPC/DS fixture shards (every record of a
#      class with a U-VINT budget is a fixture): no VINT record fails, the only VINT gaps are the
#      DPP/SDWA modifier paths, and every budgeted class passes at both boundaries in modes 0, 1,
#      2, 3 and 7 (tools/exec_gen/check_o1_vint.py --fixtures --require-modes).
# The full-corpus check (not run here) is check_o1_vint.py --require-modes on the isatest_o1
# --results of those shards of oracle/isarec/records with inventory/isa/cdna4/o1_manifest.json.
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

step "generated VINT descriptors: regenerate and compare"
python3 -I tools/exec_gen/vint.py --rj "$RJ" --check

step "O1 replay of the VINT fixture shards (isatest_o1)"
lake build isatest_o1
for f in "$fix"/VOP1-*.jsonl.gz "$fix"/VOP2-*.jsonl.gz "$fix"/VOP3-*.jsonl.gz \
    "$fix"/VOPC-*.jsonl.gz "$fix"/DS-*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_o1 --partial --manifest $fix/manifest.json \
  --comparator oracle/isarec/comparator.json --results "$tmp/results.json" "$tmp"/*.jsonl \
  > "$tmp/o1.log" || { cat "$tmp/o1.log"; exit 1; }
grep -E '^isatest_o1:' "$tmp/o1.log"
python3 -I tools/exec_gen/check_o1_vint.py --fixtures --require-modes "$tmp/results.json" \
  > "$tmp/check.log" || { grep -E '^FAIL' "$tmp/check.log"; exit 1; }
grep -cE '^(VOP|DS|gap)' "$tmp/check.log" | sed 's/^/shape lines: /'

echo "PASSED: vint"
