#!/bin/bash
# SPDX-License-Identifier: MIT
# On-demand full O1 corpus check (on nod; not part of scripts/ci.sh):
#   1. build the recorder against the pinned rocjitsu build (oracle/isarec/build.sh);
#   2. regenerate the full corpus into $ISAREC_RECORDS and require the committed manifest
#      (inventory/isa/cdna4/o1_manifest.json) to match it: identity, shard digests and counts;
#   3. replay every record with isatest_o1, one process per shard in parallel.
# With --update, step 2 rewrites the committed manifest instead of comparing against it.
#
#   RJB              the pinned rocjitsu Release build (read-only)
#   ISAREC_BUILD     recorder build directory (default ~/rjisa-builds/isarec)
#   ISAREC_RECORDS   record directory (default oracle/isarec/records, gitignored)
#   JOBS             parallel jobs (default: nproc)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${ISAREC_RECORDS:=oracle/isarec/records}"
: "${JOBS:=$(nproc)}"
export RJB PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
man=inventory/isa/cdna4/o1_manifest.json
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }

step "build the recorder"
oracle/isarec/build.sh

if [ "${1:-}" = "--update" ]; then
  step "record the corpus and rewrite $man"
  python3 -I tools/isarec/gen.py run --jobs "$JOBS" --records "$ISAREC_RECORDS"
else
  step "record the corpus and compare with $man"
  python3 -I tools/isarec/gen.py run --jobs "$JOBS" --records "$ISAREC_RECORDS" \
    --manifest "$tmp/manifest.json"
  python3 -I tools/isarec/gen.py check --records "$ISAREC_RECORDS"
fi

step "replay every record (isatest_o1)"
lake build isatest_o1
mkdir "$tmp/shards" "$tmp/out"
for f in "$ISAREC_RECORDS"/*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/shards/$(basename "$f" .gz)"
done
ls "$tmp/shards"/*.jsonl | xargs -P "$JOBS" -I{} sh -c \
  '.lake/build/bin/isatest_o1 --partial --manifest "$1" --comparator oracle/isarec/comparator.json \
     --results "$2/$(basename "$3").json" "$3" > "$2/$(basename "$3").log" 2>&1 || touch "$2/FAILED"' \
  _ "$man" "$tmp/out" {}
cat "$tmp/out"/*.log | grep -v '^  ' || true
if [ -e "$tmp/out/FAILED" ]; then
  grep -h '^  ' "$tmp/out"/*.log | head -40
  echo "FAILED: isarec full replay"
  exit 1
fi
python3 -I - "$tmp/out" <<'EOF'
import glob, json, sys
t = {}
for p in glob.glob(sys.argv[1] + "/*.json"):
    r = json.load(open(p))
    for k in ("records", "decode_ok", "round_trip_ok", "failures"):
        t[k] = t.get(k, 0) + r[k]
    for k, v in r["verdicts"].items():
        t["verdict " + k] = t.get("verdict " + k, 0) + v
print("isarec full replay:", json.dumps(t, sort_keys=True))
EOF
echo "PASSED: isarec full"
