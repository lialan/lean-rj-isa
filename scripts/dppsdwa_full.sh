#!/bin/bash
# SPDX-License-Identifier: MIT
# On-demand full-corpus O1 check of the DPP/SDWA modifier paths (on nod, not part of scripts/ci.sh;
# needs the full corpus from `python3 -I tools/isarec/gen.py run`):
#   1. tools/exec_gen/check_o1_dppsdwa.py --split: the records of the modifier-path classes whose
#      src0 selects DPP (250) or SDWA (249), one subset file per path and shard;
#   2. each subset is replayed with isatest_o1 --subset, with and without the NaN allowance, in
#      parallel;
#   3. check_o1_dppsdwa.py --check: no failure, gap or unreplayed record, modes 2 and 3 exact,
#      every path passing at the callback boundary in modes 0, 1, 2, 3 and 7 and at the issue
#      boundary; prints the per-family/path/mode counts.
#
#   ISAREC_RECORDS     record directory (default oracle/isarec/records, gitignored)
#   DPPSDWA_OUT        output directory (default: a temporary one, removed on exit)
#   JOBS               parallel replays (default 16)
#   DPPSDWA_EVIDENCE   when set, a passing run writes the isa_status evidence rows
#                      (inventory/isa/cdna4/evidence/dppsdwa.jsonl; then run tools/isa_status.py)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${ISAREC_RECORDS:=oracle/isarec/records}"
: "${JOBS:=16}"
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
man=inventory/isa/cdna4/o1_manifest.json
if [ -n "${DPPSDWA_OUT:-}" ]; then out=$DPPSDWA_OUT; rm -rf "$out"; mkdir -p "$out"; else
  out=$(mktemp -d); trap 'rm -rf "$out"' EXIT; fi
lake build isatest_o1
python3 -I tools/exec_gen/check_o1_dppsdwa.py --split "$out" "$ISAREC_RECORDS"/*.jsonl.gz
run() {
  local f=$1 mode=$2
  local b=${f%.jsonl}
  .lake/build/bin/isatest_o1 --subset --manifest "$man" --comparator oracle/isarec/comparator.json \
    $([ "$mode" = exact ] && echo --no-nan-allowance) --failed "$b.$mode.failed" \
    --results "$b.$mode.json" "$f" > "$b.$mode.log" 2>&1 || true
}
export -f run
export man
ls "$out"/dpp/*.jsonl "$out"/sdwa/*.jsonl | xargs -P "$JOBS" -I{} bash -c 'run {} allow'
ls "$out"/dpp/*.jsonl "$out"/sdwa/*.jsonl | xargs -P "$JOBS" -I{} bash -c 'run {} exact'
ev=()
[ -n "${DPPSDWA_EVIDENCE:-}" ] && ev=(--evidence inventory/isa/cdna4/evidence/dppsdwa.jsonl)
python3 -I tools/exec_gen/check_o1_dppsdwa.py --check "$out" --table "$out/table.tsv" "${ev[@]}"
