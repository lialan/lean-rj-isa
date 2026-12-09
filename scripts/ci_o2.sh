#!/bin/bash
# SPDX-License-Identifier: MIT
# O2 region oracle checks (docs/machine.md, "O2 region oracle"), run by scripts/ci.sh (on nod); no
# recording (scripts/o2_full.sh records and replays the full corpus):
#   1. the assembled regions (inventory/isa/cdna4/o2_regions.json) match tools/region/regions.py,
#      the fixture manifest (oracle/region/fixtures/manifest.json) matches the tree (regions,
#      generator, recorder sources, rocjitsu build id, target) and the fixture shards match it;
#   2. isatest_o2 replays every fixture record on the wave machine (RjIsa.Machine) and every
#      record passes (tools/region/gen.py check-results);
#   3. isatest_o2 refuses a record whose corpus identity was altered.
#
#   RJB          the pinned rocjitsu Release build (read-only)
#   O2REC_BUILD  recorder build directory (optional; its build.json saves rehashing RJB)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
export RJB PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fix=oracle/region/fixtures

step "O2 fixtures vs the tree and their manifest"
python3 -I tools/region/gen.py check --fixtures

step "O2 fixture replay (isatest_o2)"
lake build isatest_o2
for f in $fix/*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_o2 --manifest $fix/manifest.json --results "$tmp/results.json" \
  "$tmp"/*.jsonl
python3 -I tools/region/gen.py check-results "$tmp/results.json" --fixtures

step "O2 replay refuses a record of another corpus identity"
mkdir "$tmp/bad"
for f in "$tmp"/*.jsonl; do cp "$f" "$tmp/bad/"; done
first=$(ls "$tmp/bad"/*.jsonl | head -1)
sed -i '1s/"corpus":"[0-9a-f]*"/"corpus":"00000000000000000000000000000000"/' "$first"
if .lake/build/bin/isatest_o2 --manifest $fix/manifest.json "$tmp/bad"/*.jsonl > "$tmp/bad.log"; then
  echo "isatest_o2 accepted a record of another corpus identity"
  exit 1
fi
grep -q "corpus identity" "$tmp/bad.log"

echo "PASSED: o2"
