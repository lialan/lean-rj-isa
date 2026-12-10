#!/bin/bash
# SPDX-License-Identifier: MIT
# gfx1250 launch-state checks (docs/launch.md, "gfx1250"), run by scripts/ci.sh (on nod):
#   1. the gfx1250 fixture file regenerates identically (from the synthetic table and the
#      committed O3 recordings) and the manifest (inventory/isa/cdna5/launch_manifest.json)
#      matches the tree: exporter source, config, every object, the fixtures, every record;
#   2. the generalised exporter (oracle/launch/src/launch_export5.cpp, built against the pinned
#      rocjitsu build) reproduces every cdna4 launch record (oracle/launch/records) byte for byte
#      with its default target, and the cdna4 manifest accepts its records;
#   3. it reproduces every gfx1250 record (oracle/launch/records5) byte for byte, and the
#      manifest accepts its build.
#
#   RJ, RJB        the pinned rocjitsu source and Release build (read-only)
#   LAUNCH5_BUILD  exporter build directory (default ~/rjisa-builds/launch5)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${LAUNCH5_BUILD:=$HOME/rjisa-builds/launch5}"
export RJ RJB PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
l5() { python3 -I tools/o3/launch5.py "$@"; }

step "gfx1250 launch fixtures regenerate; manifest vs tree"
l5 check --records oracle/launch/records5

step "build the generalised exporter (launch_export5)"
python3 -I tools/baseline/build_harness.py --rjb "$RJB" --rj "$RJ" \
  --source oracle/launch/src/launch_export5.cpp --out "$LAUNCH5_BUILD" > "$tmp/build.log"
exe=$LAUNCH5_BUILD/native_launch

# same_records DIR_COMMITTED DIR_FRESH: every committed record equals the fresh one (uncompressed).
same_records() {
  local n=0 f b
  for f in "$1"/*.json.gz; do
    b=$(basename "$f")
    if ! cmp -s <(gzip -dc "$f") <(gzip -dc "$2/$b"); then
      echo "record differs: $b"
      return 1
    fi
    n=$((n + 1))
  done
  [ "$(ls "$2" | wc -l)" = "$n" ] || { echo "record count differs"; return 1; }
  echo "$n records identical"
}

step "cdna4: launch_export5 (default target) reproduces every cdna4 record byte for byte"
mkdir "$tmp/cdna4"
python3 -I tools/launch/launch_fixtures.py record --exporter "$exe" --records "$tmp/cdna4" \
  --jobs 6 > "$tmp/cdna4.log"
same_records oracle/launch/records "$tmp/cdna4"
python3 -I tools/launch/launch_fixtures.py check --records "$tmp/cdna4"

step "gfx1250: launch_export5 --target gfx1250 reproduces every gfx1250 record"
mkdir "$tmp/cdna5"
l5 record --exporter "$exe" --records "$tmp/cdna5" --jobs 6 > "$tmp/cdna5.log"
same_records oracle/launch/records5 "$tmp/cdna5"
l5 check --records "$tmp/cdna5" --build-json "$LAUNCH5_BUILD/build.json"

echo "PASSED: launch_cdna5"
