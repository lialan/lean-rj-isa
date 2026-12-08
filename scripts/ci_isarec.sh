#!/bin/bash
# SPDX-License-Identifier: MIT
# O1 oracle checks, run by scripts/ci.sh (on nod); no corpus generation (scripts/isarec_full.sh
# is the on-demand full check):
#   1. the committed corpus manifest (inventory/isa/cdna4/o1_manifest.json) matches the tree:
#      inputs, generator, recorder sources, plan, seed, rocjitsu build id, compiler, target,
#      comparator options;
#   2. the committed fixtures (oracle/isarec/fixtures) match their manifest, shard by shard;
#   3. the identity self-test detects a changed input field, a replaced record, a removed shard
#      and results reused after a comparator change;
#   4. isatest_o1 replays every fixture record (identity, Lean decode, record -> Lean state ->
#      record round trip, comparison driver) and its results pass check-results;
#   5. isatest_o1 refuses a fixture record whose corpus identity was altered.
#
#   RJB            the pinned rocjitsu Release build (read-only)
#   ISAREC_BUILD   recorder build directory (optional; its build.json saves rehashing RJB)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
export RJB PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fix=oracle/isarec/fixtures

step "O1 corpus manifest vs tree"
python3 -I tools/isarec/gen.py check --manifest-only

step "O1 fixtures vs their manifest"
python3 -I tools/isarec/gen.py check --manifest $fix/manifest.json --records $fix

step "O1 identity self-test"
python3 -I tools/isarec/test_identity.py

step "O1 fixture replay (isatest_o1)"
lake build isatest_o1
for f in $fix/*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_o1 --manifest $fix/manifest.json --comparator oracle/isarec/comparator.json \
  --results "$tmp/results.json" "$tmp"/*.jsonl
python3 -I tools/isarec/gen.py check-results "$tmp/results.json" --manifest $fix/manifest.json

step "O1 replay refuses a record of another corpus identity"
mkdir "$tmp/bad"
first=$(ls "$tmp"/*.jsonl | head -1)
for f in "$tmp"/*.jsonl; do cp "$f" "$tmp/bad/"; done
sed -i '1s/"corpus":"[0-9a-f]*"/"corpus":"00000000000000000000000000000000"/' "$tmp/bad/$(basename "$first")"
if .lake/build/bin/isatest_o1 --manifest $fix/manifest.json \
    --comparator oracle/isarec/comparator.json "$tmp/bad"/*.jsonl > "$tmp/bad.log"; then
  echo "isatest_o1 accepted a record of another corpus identity"
  exit 1
fi
grep -q "corpus identity" "$tmp/bad.log"

echo "PASSED: isarec"
