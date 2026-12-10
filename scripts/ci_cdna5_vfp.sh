#!/bin/bash
# SPDX-License-Identifier: MIT
# p8-vfp (cdna5 VFP) checks, run by scripts/ci.sh (on nod). Fast: no recorder, no rocjitsu launch
# (`python3 -I tools/o1_cdna5/o1.py family VFP --evidence --require-pass` is the full-corpus run).
#   1. tools/exec_gen/vfp.py --check: the cdna4 output (RjIsa/Exec/Gen/Cdna4/Vfp*.lean, frame
#      lemmas, RjIsa/Exec/Families/Vfp.lean) regenerates byte for byte;
#   2. tools/exec_gen/vfp.py --arch cdna5 --check: the cdna5 forms
#      (RjIsa/Exec/Families/Cdna5/Gen/Vfp*.lean) and table (RjIsa/Exec/Families/Cdna5/Vfp.lean)
#      match the cdna5 ExecSpec, forms inventory and class constructors in $RJ;
#   3. isatest_o1_cdna5 replays the VFP classes of the committed cdna5 fixture shards
#      (VOP1/VOP2/VOP3/VOP3P), and tools/exec_gen/vfp_o1.py --arch cdna5 --fixtures checks them:
#      every class has a form, no record fails, every gap is a decided gap of
#      inventory/isa/cdna5/evidence/config/vfp.json in its cells.
#
#   RJ  emulation/rocjitsu of the pinned rocm-systems checkout
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fix=oracle/isarec/fixtures/cdna5

step "cdna4 VFP output regenerates byte for byte (tools/exec_gen/vfp.py --check)"
python3 -I tools/exec_gen/vfp.py --check --rj "$RJ"

step "cdna5 VFP forms are up to date (tools/exec_gen/vfp.py --arch cdna5 --check)"
python3 -I tools/exec_gen/vfp.py --arch cdna5 --check --rj "$RJ"

step "O1 replay of the cdna5 VFP fixture records (isatest_o1_cdna5)"
lake build isatest_o1_cdna5
classes=$(python3 -I -c 'import json; f = json.load(open("inventory/isa/cdna5/families.json"))["classes"]; print(",".join(str(c) for c in sorted(int(k) for k, v in f.items() if v == "VFP")))')
for f in "$fix"/VOP1-*.jsonl.gz "$fix"/VOP2-*.jsonl.gz "$fix"/VOP3-*.jsonl.gz \
    "$fix"/VOP3P-*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_o1_cdna5 --partial --manifest $fix/manifest.json \
  --comparator oracle/isarec/comparator_cdna5.json --classes "$classes" \
  --results "$tmp/results.json" "$tmp"/*.jsonl > "$tmp/o1.log" 2>&1 || true
[ -s "$tmp/results.json" ] || { cat "$tmp/o1.log"; exit 1; }
grep -E '^isatest_o1_cdna5:' "$tmp/o1.log" || true
python3 -I tools/exec_gen/vfp_o1.py --arch cdna5 --fixtures --results "$tmp/results.json"

echo "PASSED: cdna5 vfp"
