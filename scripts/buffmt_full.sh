#!/bin/bash
# SPDX-License-Identifier: MIT
# On-demand full buffer-format check (on nod; not part of scripts/ci.sh; docs/buffmt.md):
#   1. build the direct oracle against the pinned rocjitsu build (oracle/buffmt/build.sh);
#   2. regenerate the full corpus into $BUFFMT_RECORDS and require the committed manifest
#      (inventory/isa/cdna4/buffmt_manifest.json) to match it: identity, shard digests and counts;
#   3. replay every record with isatest_buffmt and check the results;
#   4. cross-check the MTBUF and MUBUF format records of the full O1 memory corpus
#      ($ISAREC_MEM_RECORDS, from scripts/isarec_mem_full.sh) with isatest_buffmt --mem.
# With --update, step 2 rewrites the committed manifest and the fixtures instead of comparing.
#
#   RJB                 the pinned rocjitsu Release build (read-only)
#   BUFFMT_BUILD        oracle build directory (default ~/rjisa-builds/buffmt)
#   BUFFMT_RECORDS      record directory (default oracle/buffmt/records, gitignored)
#   ISAREC_MEM_RECORDS  O1 memory record directory (default oracle/isarec/records_mem)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${BUFFMT_BUILD:=$HOME/rjisa-builds/buffmt}"
: "${BUFFMT_RECORDS:=oracle/buffmt/records}"
: "${ISAREC_MEM_RECORDS:=oracle/isarec/records_mem}"
export RJB BUFFMT_BUILD PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
man=inventory/isa/cdna4/buffmt_manifest.json
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }

step "build the direct oracle"
oracle/buffmt/build.sh

if [ "${1:-}" = "--update" ]; then
  step "record the corpus and the fixtures, rewrite their manifests"
  python3 -I tools/buffmt/gen.py run --records "$BUFFMT_RECORDS"
  python3 -I tools/buffmt/gen.py fixtures
else
  step "record the corpus and compare with $man"
  python3 -I tools/buffmt/gen.py run --records "$BUFFMT_RECORDS" --manifest "$tmp/manifest.json"
  python3 -I tools/buffmt/gen.py check --records "$BUFFMT_RECORDS"
fi

step "replay every record (isatest_buffmt)"
lake build isatest_buffmt
mkdir "$tmp/shards"
for f in "$BUFFMT_RECORDS"/*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/shards/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_buffmt --manifest "$man" --results "$tmp/results.json" \
  "$tmp/shards"/*.jsonl
python3 -I tools/buffmt/gen.py check-results "$tmp/results.json"

step "O1 memory corpus: MTBUF and MUBUF format records (isatest_buffmt --mem)"
if ! ls "$ISAREC_MEM_RECORDS"/MTBUF-*.jsonl.gz > /dev/null 2>&1; then
  echo "no O1 memory corpus at $ISAREC_MEM_RECORDS (run scripts/isarec_mem_full.sh first)"
  exit 1
fi
mkdir "$tmp/mem"
for f in "$ISAREC_MEM_RECORDS"/MTBUF-*.jsonl.gz "$ISAREC_MEM_RECORDS"/MUBUF-*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/mem/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_buffmt --mem --partial --manifest inventory/isa/cdna4/o1_mem_manifest.json \
  "$tmp/mem"/*.jsonl

echo "PASSED: buffmt full"
