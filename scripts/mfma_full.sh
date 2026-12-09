#!/bin/bash
# SPDX-License-Identifier: MIT
# On-demand U-MFMA full-corpus check (unit p2-mfma; not run by scripts/ci.sh): replays the MFMA
# shards of the full O1 corpus (oracle/isarec/records, `python3 -I tools/isarec/gen.py run`)
# against the committed manifest, one class at a time for the per-class replay time, and checks
# the results with tools/exec_gen/check_o1_mfma.py --full --table.
#   MFMA_FULL_OUT   output directory (default: a temporary one, removed on exit)
#   MFMA_EVIDENCE   when set, also write the tools/isa_status.py evidence rows to this file
#                   (committed: inventory/isa/cdna4/evidence/mfma.jsonl; then run tools/isa_status.py)
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
if [ -n "${MFMA_FULL_OUT:-}" ]; then
  out=$MFMA_FULL_OUT
  mkdir -p "$out"
else
  out=$(mktemp -d)
  trap 'rm -rf "$out"' EXIT
fi
rec=oracle/isarec/records
man=inventory/isa/cdna4/o1_manifest.json
lake build isatest_o1
split='
import json, os, sys
out, shard = sys.argv[1], sys.argv[2]
files = {}
for line in sys.stdin:
    c = json.loads(line)["class"]
    if c not in files:
        os.makedirs(os.path.join(out, str(c)), exist_ok=True)
        files[c] = open(os.path.join(out, str(c), shard + ".jsonl"), "w")
    files[c].write(line)
'
for s in MFMA-00 MFMA-01; do
  [ -f "$rec/$s.jsonl.gz" ] || { echo "missing $rec/$s.jsonl.gz: run tools/isarec/gen.py run"; exit 1; }
  gzip -dc "$rec/$s.jsonl.gz" | python3 -I -c "$split" "$out" "$s"
done
: > "$out/times"
for c in $(ls "$out" | grep -E '^[0-9]+$' | sort -n); do
  d=$out/$c
  t0=$(date +%s%N)
  .lake/build/bin/isatest_o1 --subset --manifest "$man" --comparator oracle/isarec/comparator.json \
    --results "$out/$c.results.json" "$d"/*.jsonl > "$out/$c.log" || { cat "$out/$c.log"; exit 1; }
  t1=$(date +%s%N)
  echo "$c $(cat "$d"/*.jsonl | wc -l) records $(( (t1 - t0) / 1000000 )) ms" >> "$out/times"
done
sort -n "$out/times"
ev=()
if [ -n "${MFMA_EVIDENCE:-}" ]; then
  ev=(--records "$rec" --evidence "$MFMA_EVIDENCE")
fi
python3 -I tools/exec_gen/check_o1_mfma.py --full --table "${ev[@]}" "$out"/*.results.json
