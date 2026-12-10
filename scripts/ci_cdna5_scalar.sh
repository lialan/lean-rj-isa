#!/bin/bash
# SPDX-License-Identifier: MIT
# cdna5 SALU / SCTRL / BARRIER checks (p8-scalar), run by scripts/ci.sh (on nod). Fast: no
# recorder, no rocjitsu launch.
#   1. the generators leave cdna4 byte for byte (tools/exec_gen/salu.py and sctrl.py --check) and
#      the cdna5 modules equal a fresh --arch cdna5 run
#      (RjIsa/Exec/Families/Cdna5/Gen/{Salu,Sctrl}.lean);
#   2. isatest_o1_cdna5 replays the committed cdna5 fixture shards that hold the three families'
#      classes, restricted to those classes: no failure, no record without a form, no gap a decided
#      gap does not name, and a passing record for every class the fixtures hold
#      (tools/exec_gen/check_cdna5_scalar_o1.py).
# The full-corpus check (not run here) is tools/o1_cdna5/o1.py family SALU|SCTRL|BARRIER.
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

step "generators: cdna4 unchanged, cdna5 modules up to date"
python3 -I tools/exec_gen/salu.py "$RJ" --check
python3 -I tools/exec_gen/salu.py "$RJ" --arch cdna5 --check
python3 -I tools/exec_gen/sctrl.py --check
python3 -I tools/exec_gen/sctrl.py --arch cdna5 --check

step "O1 replay of the cdna5 scalar fixture shards (isatest_o1_cdna5)"
lake build isatest_o1_cdna5
classes=$(python3 -I -c 'import json
f = json.load(open("inventory/isa/cdna5/families.json"))["classes"]
print(",".join(sorted((k for k, v in f.items() if v in ("SALU", "SCTRL", "BARRIER")), key=int)))')
for f in "$fix"/SOP*-*.jsonl.gz "$fix"/SMEM-*.jsonl.gz "$fix"/VDS-*.jsonl.gz \
         "$fix"/VGLOBAL-*.jsonl.gz "$fix"/VFLAT-*.jsonl.gz; do
  [ -e "$f" ] || continue
  gzip -dc "$f" > "$tmp/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_o1_cdna5 --partial --manifest $fix/manifest.json \
  --comparator oracle/isarec/comparator_cdna5.json --classes "$classes" \
  --results "$tmp/results.json" "$tmp"/*.jsonl > "$tmp/o1.log" || { cat "$tmp/o1.log"; exit 1; }
grep -E '^isatest_o1_cdna5:' "$tmp/o1.log"
python3 -I tools/exec_gen/check_cdna5_scalar_o1.py "$tmp/results.json"

echo "PASSED: cdna5 scalar"
