#!/bin/bash
# SPDX-License-Identifier: MIT
# U-VFP checks, run by scripts/ci.sh (on nod). Fast: no recorder, no rocjitsu launch
# (scripts/vfp_full.sh is the on-demand full-corpus check, scripts/run_ffi_rocjitsu.sh the
# end-to-end one).
#   1. tools/exec_gen/vfp.py --check: the generated forms (RjIsa/Exec/Gen/Cdna4/Vfp*.lean), their
#      frame lemmas (RjIsa/Verify/ExecVfpGen*.lean, ExecVfpForms.lean) and the family table
#      (RjIsa/Exec/Families/Vfp.lean) match the ExecSpec, the forms inventory and the class
#      constructors in $RJ;
#   2. isatest_o1 replays the committed O1 fixture shards that hold VFP classes, and
#      tools/exec_gen/vfp_o1.py --fixtures checks the VFP records: no failure, only the decided
#      model gaps. Records of other families in the same shards are not judged here.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fix=oracle/isarec/fixtures

step "generated forms and frame lemmas are up to date (tools/exec_gen/vfp.py --check)"
python3 -I tools/exec_gen/vfp.py --check --rj "$RJ"

step "O1 replay of the VFP fixture shards (isatest_o1)"
lake build isatest_o1
shards=$(python3 -I tools/exec_gen/vfp_o1.py --shards $fix/manifest.json)
for s in $shards; do gzip -dc "$fix/$s.jsonl.gz" > "$tmp/$s.jsonl"; done
.lake/build/bin/isatest_o1 --partial --manifest $fix/manifest.json \
  --comparator oracle/isarec/comparator.json --results "$tmp/results.json" "$tmp"/*.jsonl \
  > "$tmp/o1.log" 2>&1 || true
[ -s "$tmp/results.json" ] || { cat "$tmp/o1.log"; exit 1; }
grep -E '^isatest_o1:' "$tmp/o1.log" || true
python3 -I tools/exec_gen/vfp_o1.py --fixtures --results "$tmp/results.json"

echo "PASSED: vfp"
