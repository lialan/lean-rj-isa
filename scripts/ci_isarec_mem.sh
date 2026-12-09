#!/bin/bash
# SPDX-License-Identifier: MIT
# O1 memory oracle checks (docs/memory_oracle.md), run by scripts/ci.sh (on nod); no corpus
# generation (scripts/isarec_mem_full.sh is the on-demand full check):
#   1. the committed memory corpus manifest (inventory/isa/cdna4/o1_mem_manifest.json) matches the
#      tree: inputs, generator, recorder sources, plan, seed, rocjitsu build id, compiler, target,
#      comparator options, and the planned classes are families.json's MEM_* classes;
#   2. the committed fixtures (oracle/isarec/fixtures/mem) match their manifest, shard by shard;
#   3. the identity self-test detects a changed input field, a replaced record, a removed shard
#      and results reused after a comparator change;
#   4. isatest_o1_mem replays every fixture record (identity, Lean decode, register round trip at
#      both boundaries, memory round trip, verdicts) and its results pass check-results;
#      tools/isarec/mem_verdicts.py: every class with a Lean form (RjIsa.Exec.Table.memClasses,
#      the ones inventory/isa/cdna4/o1_mem_verdicts.json was written for) passes at the callback
#      and the issue boundary (decided issue gaps aside, docs/memory.md "Completion"), and every
#      other class is not-started at both;
#   5. isatest_o1_mem refuses a fixture record whose corpus identity was altered.
#
#   RJB               the pinned rocjitsu Release build (read-only)
#   ISAREC_MEM_BUILD  memory recorder build directory (optional; its build.json saves rehashing RJB)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
export RJB PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fix=oracle/isarec/fixtures/mem
cmp=oracle/isarec/comparator_mem.json

step "O1 memory corpus manifest vs tree"
python3 -I tools/isarec/gen_mem.py check --manifest-only

step "O1 memory fixtures vs their manifest"
python3 -I tools/isarec/gen_mem.py check --manifest $fix/manifest.json --records $fix

step "O1 memory identity self-test"
python3 -I tools/isarec/test_identity_mem.py

step "O1 memory fixture replay (isatest_o1_mem)"
lake build isatest_o1_mem
for f in $fix/*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_o1_mem --manifest $fix/manifest.json --comparator $cmp \
  --results "$tmp/results.json" "$tmp"/*.jsonl
python3 -I tools/isarec/gen_mem.py check-results "$tmp/results.json" --manifest $fix/manifest.json
python3 -I tools/isarec/mem_verdicts.py "$tmp/results.json" \
  --expect inventory/isa/cdna4/o1_mem_verdicts.json

step "O1 memory replay refuses a record of another corpus identity"
mkdir "$tmp/bad"
first=$(ls "$tmp"/*.jsonl | head -1)
for f in "$tmp"/*.jsonl; do cp "$f" "$tmp/bad/"; done
sed -i '1s/"corpus":"[0-9a-f]*"/"corpus":"00000000000000000000000000000000"/' "$tmp/bad/$(basename "$first")"
if .lake/build/bin/isatest_o1_mem --manifest $fix/manifest.json --comparator $cmp \
    "$tmp/bad"/*.jsonl > "$tmp/bad.log"; then
  echo "isatest_o1_mem accepted a record of another corpus identity"
  exit 1
fi
grep -q "corpus identity" "$tmp/bad.log"

echo "PASSED: isarec_mem"
