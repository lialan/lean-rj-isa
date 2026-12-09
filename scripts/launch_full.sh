#!/bin/bash
# SPDX-License-Identifier: MIT
# On-demand full launch-state check (on nod; not part of scripts/ci.sh):
#   1. build the native exporter (oracle/launch/src/launch_export.cpp) against the pinned rocjitsu
#      build with tools/baseline/build_harness.py;
#   2. record every fixture with it and require the records, the exporter build (rocjitsu build
#      id, compiler) and everything else in the manifest to match the committed ones;
#   3. replay the fresh records with isatest_launch.
# With --update, step 2 rebuilds the code objects (tools/launch/launch_fixtures.py objects) and the
# fixture file, re-records into oracle/launch/records and rewrites the manifest instead.
#
#   RJ            emulation/rocjitsu of the pinned rocm-systems checkout
#   RJB           the pinned rocjitsu Release build (read-only)
#   LAUNCH_BUILD  exporter build directory (default ~/rjisa-builds/launch)
#   JOBS          parallel exporter runs (default: nproc)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${LAUNCH_BUILD:=$HOME/rjisa-builds/launch}"
: "${JOBS:=$(nproc)}"
export RJ RJB PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fx=tools/launch/launch_fixtures.py

step "build the exporter"
python3 -I tools/baseline/build_harness.py --rjb "$RJB" --rj "$RJ" \
  --source oracle/launch/src/launch_export.cpp --out "$LAUNCH_BUILD"

if [ "${1:-}" = "--update" ]; then
  step "rebuild objects and fixtures, re-record, rewrite the manifest"
  python3 -I $fx objects
  python3 -I $fx fixtures
  rm -f oracle/launch/records/*.json.gz
  python3 -I $fx record --exporter "$LAUNCH_BUILD/native_launch" --records oracle/launch/records \
    --jobs "$JOBS"
  python3 -I $fx manifest --records oracle/launch/records --build-json "$LAUNCH_BUILD/build.json"
  records=oracle/launch/records
else
  step "re-record and compare with the manifest"
  python3 -I $fx record --exporter "$LAUNCH_BUILD/native_launch" --records "$tmp/fresh" \
    --jobs "$JOBS"
  python3 -I $fx check --records "$tmp/fresh" --build-json "$LAUNCH_BUILD/build.json"
  records=$tmp/fresh
fi

step "replay (isatest_launch)"
lake build isatest_launch
python3 -I $fx unpack --out "$tmp/objects"
mkdir "$tmp/records"
for f in "$records"/*.json.gz; do
  gzip -dc "$f" > "$tmp/records/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_launch --fixtures oracle/launch/fixtures.json --objects "$tmp/objects" \
  --records "$tmp/records" | tail -1

echo "PASSED: launch_full"
