#!/bin/bash
# SPDX-License-Identifier: MIT
# On-demand full-corpus O1 check of the U-VFP classes (on nod, not part of scripts/ci.sh; needs
# the full corpus from `python3 -I tools/isarec/gen.py run`):
#   1. every corpus shard holding a VFP class is replayed with isatest_o1, in parallel;
#   2. tools/exec_gen/vfp_o1.py checks the results: no failure, only the decided gaps, and
#      prints the per-class/mode counts (by shape) with the callback and issue boundaries apart;
#   3. the same shards replayed with `--no-nan-allowance`: the VFP records that need the NaN
#      allowance (modes 0, 1 and 7), reported.
#
#   ISAREC_RECORDS   record directory (default oracle/isarec/records, gitignored)
#   VFP_OUT          output directory (default: a temporary one, removed on exit)
#   JOBS             parallel replays (default 16)
#   VFP_EVIDENCE     when set, a passing run writes the isa_status evidence rows
#                    (inventory/isa/cdna4/evidence/vfp.jsonl; then run tools/isa_status.py)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${ISAREC_RECORDS:=oracle/isarec/records}"
: "${JOBS:=16}"
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
man=inventory/isa/cdna4/o1_manifest.json
if [ -n "${VFP_OUT:-}" ]; then out=$VFP_OUT; mkdir -p "$out"; else
  out=$(mktemp -d); trap 'rm -rf "$out"' EXIT; fi
lake build isatest_o1
shards=$(python3 -I tools/exec_gen/vfp_o1.py --shards "$man")
for s in $shards; do gzip -dc "$ISAREC_RECORDS/$s.jsonl.gz" > "$out/$s.jsonl"; done
run() {
  local mode=$1 s=$2
  .lake/build/bin/isatest_o1 --partial --manifest "$man" --comparator oracle/isarec/comparator.json \
    $([ "$mode" = exact ] && echo --no-nan-allowance) --failed "$out/$s.$mode.failed" \
    --results "$out/$s.$mode.json" "$out/$s.jsonl" > "$out/$s.$mode.log" 2>&1 || true
}
export -f run
export out man
printf '%s\n' $shards | xargs -P "$JOBS" -I{} bash -c 'run allow {}'
printf '%s\n' $shards | xargs -P "$JOBS" -I{} bash -c 'run exact {}'
ev=()
[ -n "${VFP_EVIDENCE:-}" ] && ev=(--records "$ISAREC_RECORDS" --evidence inventory/isa/cdna4/evidence/vfp.jsonl)
python3 -I tools/exec_gen/vfp_o1.py --results "$out"/*.allow.json --exact "$out"/*.exact.json "${ev[@]}"
