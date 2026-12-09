#!/bin/bash
# SPDX-License-Identifier: MIT
# On-demand full atomic checks (on nod; not part of scripts/ci.sh):
#   1. build the direct atomic oracle against the pinned rocjitsu build (oracle/atomic/build.sh);
#   2. record the full direct corpus into $ATOMIC_RECORDS and require the committed manifest
#      (inventory/isa/cdna4/atomic_manifest.json) to match it: identity, shard digests, counts;
#   3. replay every case with isatest_atomic;
#   4. cross-check the full O1 memory corpus ($ISAREC_MEM_RECORDS, recorded by
#      scripts/isarec_mem_full.sh): tools/atomic/memcheck.py extracts every atomic backing access
#      and LDS region, isatest_atomic recomputes each with the Lean semantics.
# With --update, step 2 rewrites the committed manifest and the fixtures instead of comparing.
#
#   RJ                  emulation/rocjitsu of the pinned rocm-systems checkout
#   RJB                 the pinned rocjitsu Release build (read-only)
#   ATOMIC_BUILD        harness build directory (default ~/rjisa-builds/atomic)
#   ATOMIC_RECORDS      direct corpus directory (default oracle/atomic/records, gitignored)
#   ISAREC_MEM_RECORDS  O1 memory corpus (default oracle/isarec/records_mem, gitignored)
#   JOBS                parallel jobs (default: nproc)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${ATOMIC_RECORDS:=oracle/atomic/records}"
: "${ISAREC_MEM_RECORDS:=oracle/isarec/records_mem}"
: "${JOBS:=$(nproc)}"
export RJ RJB PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
man=inventory/isa/cdna4/atomic_manifest.json
exe=.lake/build/bin/isatest_atomic
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }

step "build the direct atomic oracle"
oracle/atomic/build.sh

if [ "${1:-}" = "--update" ]; then
  step "record the corpus, rewrite $man and the fixtures"
  python3 -I tools/atomic/gen.py run --jobs "$JOBS" --records "$ATOMIC_RECORDS"
  python3 -I tools/atomic/gen.py fixtures
else
  step "record the corpus and compare with $man"
  python3 -I tools/atomic/gen.py run --jobs "$JOBS" --records "$ATOMIC_RECORDS" \
    --manifest "$tmp/manifest.json"
  python3 -I tools/atomic/gen.py check --records "$ATOMIC_RECORDS"
fi

step "replay every case (isatest_atomic)"
lake build isatest_atomic
mkdir "$tmp/direct"
for f in "$ATOMIC_RECORDS"/*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/direct/$(basename "$f" .gz)"
done
$exe --manifest "$man" --results "$tmp/direct.json" "$tmp"/direct/*.jsonl

step "memory-corpus cross-check (full O1 memory corpus)"
python3 -I tools/isarec/gen_mem.py check --records "$ISAREC_MEM_RECORDS"
python3 -I tools/atomic/memcheck.py --records "$ISAREC_MEM_RECORDS" \
  --manifest inventory/isa/cdna4/o1_mem_manifest.json --out "$tmp/mem"
for f in "$tmp"/mem/*.jsonl.gz; do
  gzip -d "$f"
done
$exe --manifest "$tmp/mem/manifest.json" "$tmp"/mem/*.jsonl

echo "PASSED: atomic_full"
