#!/bin/bash
# SPDX-License-Identifier: MIT
# Buffer-format checks (docs/buffmt.md), run by scripts/ci.sh (on nod); no full corpus
# (scripts/buffmt_full.sh is the on-demand full check):
#   1. the committed full-corpus manifest (inventory/isa/cdna4/buffmt_manifest.json) matches the
#      tree: generator, oracle sources, seed, kinds, rocjitsu build id, compiler;
#   2. the committed fixtures (oracle/buffmt/fixtures) match their manifest, shard by shard; when
#      the oracle is built ($BUFFMT_BUILD/buffmt) they also regenerate bit for bit;
#   3. isatest_buffmt replays every fixture record bit for bit and its results pass
#      check-results;
#   4. isatest_buffmt refuses a fixture record of another corpus identity;
#   5. isatest_buffmt --mem cross-checks the MTBUF and MUBUF format records of the committed O1
#      memory fixtures (oracle/isarec/fixtures/mem): zero mismatches, at least one record of each.
#
#   RJB            the pinned rocjitsu Release build (read-only)
#   BUFFMT_BUILD   oracle build directory (default ~/rjisa-builds/buffmt; optional)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${BUFFMT_BUILD:=$HOME/rjisa-builds/buffmt}"
export RJB BUFFMT_BUILD PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fix=oracle/buffmt/fixtures
memfix=oracle/isarec/fixtures/mem

step "buffer-format corpus manifest vs tree"
python3 -I tools/buffmt/gen.py check --manifest-only

if [ -x "$BUFFMT_BUILD/buffmt" ]; then
  step "buffer-format fixtures vs their manifest, regenerated"
  python3 -I tools/buffmt/gen.py check --manifest $fix/manifest.json --records $fix --regen
else
  step "buffer-format fixtures vs their manifest (no oracle at $BUFFMT_BUILD: not regenerated)"
  python3 -I tools/buffmt/gen.py check --manifest $fix/manifest.json --records $fix
fi

step "buffer-format fixture replay (isatest_buffmt)"
lake build isatest_buffmt
mkdir "$tmp/fix"
for f in $fix/*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/fix/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_buffmt --manifest $fix/manifest.json --results "$tmp/results.json" \
  "$tmp/fix"/*.jsonl | grep -v '^    '
python3 -I tools/buffmt/gen.py check-results "$tmp/results.json" --manifest $fix/manifest.json

step "buffer-format replay refuses a record of another corpus identity"
mkdir "$tmp/bad"
cp "$tmp/fix"/*.jsonl "$tmp/bad/"
first=$(ls "$tmp/bad"/*.jsonl | head -1)
sed -i '1s/"corpus":"[0-9a-f]*"/"corpus":"00000000000000000000000000000000"/' "$first"
if .lake/build/bin/isatest_buffmt --manifest $fix/manifest.json "$tmp/bad"/*.jsonl \
    > "$tmp/bad.log"; then
  echo "isatest_buffmt accepted a record of another corpus identity"
  exit 1
fi
grep -q "corpus identity" "$tmp/bad.log"

step "O1 memory fixtures: MTBUF and MUBUF format records (isatest_buffmt --mem)"
mkdir "$tmp/mem"
for f in $memfix/MTBUF-*.jsonl.gz $memfix/MUBUF-*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/mem/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_buffmt --mem --partial --manifest $memfix/manifest.json \
  --results "$tmp/mem.json" "$tmp/mem"/*.jsonl | grep -v '^    '
python3 -I - "$tmp/mem.json" <<'EOF'
import json, sys
r = json.load(open(sys.argv[1]))
kinds = r["kinds"]
bad = [f"{r['mismatches']} mismatches"] if r["mismatches"] else []
for k in ("mem-req", "mem-store", "mem-bytes", "mem-load"):
    if kinds.get(k, {}).get("items", 0) == 0:
        bad.append(f"no {k} items")
if bad:
    sys.exit("buffmt --mem: " + ", ".join(bad))
EOF

echo "PASSED: buffmt"
