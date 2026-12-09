#!/bin/bash
# SPDX-License-Identifier: MIT
# Launch-state checks (docs/launch.md), run by scripts/ci.sh (on nod); no native run
# (scripts/launch_full.sh rebuilds the exporter and re-records):
#   1. the manifest (inventory/isa/cdna4/launch_manifest.json) matches the tree: exporter source,
#      config, every code object, the fixture file and every committed record;
#   2. isatest_launch replays every fixture (oracle/launch/fixtures.json) against its record
#      (oracle/launch/records) with no mismatch;
#   3. isatest_launch reports a mismatch for every tampered record (tools/launch/tamper.py).
#
#   RJ  emulation/rocjitsu of the pinned rocm-systems checkout
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
export RJ PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
exe=.lake/build/bin/isatest_launch
rec=oracle/launch/records

step "launch manifest vs tree"
python3 -I tools/launch/launch_fixtures.py check --records $rec

step "replay every fixture (isatest_launch)"
lake build isatest_launch
python3 -I tools/launch/launch_fixtures.py unpack --out "$tmp/objects"
mkdir "$tmp/records"
for f in $rec/*.json.gz; do
  gzip -dc "$f" > "$tmp/records/$(basename "$f" .gz)"
done
if ! $exe --fixtures oracle/launch/fixtures.json --objects "$tmp/objects" --records "$tmp/records" \
    > "$tmp/replay.log"; then
  grep -v '^ok ' "$tmp/replay.log" | head -40
  exit 1
fi
tail -1 "$tmp/replay.log"

step "isatest_launch reports tampered records"
for t in sgpr:enables_all_3d vgpr:multiwave exec:vector_add_partial memory:pilot_alu \
    kernarg:raw_psb_2d wave:lds_full_37wg outcome:truncated; do
  kind=${t%%:*} name=${t#*:}
  mkdir "$tmp/$kind"
  python3 -I tools/launch/tamper.py "$kind" "$tmp/records/$name.json" "$tmp/$kind/$name.json"
  if $exe --fixtures oracle/launch/fixtures.json --objects "$tmp/objects" --records "$tmp/$kind" \
      --only "$name" > "$tmp/$kind.log" 2>&1; then
    echo "isatest_launch accepted a record with a tampered $kind ($name)"
    exit 1
  fi
  grep -q "^mismatch $name" "$tmp/$kind.log"
done
echo "PASSED: launch"
