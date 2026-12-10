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
#      manifest accepts its build;
#   4. isatest_launch replays every gfx1250 fixture (oracle/launch/fixtures_cdna5.json, the Lean
#      launch on DeviceConfig.mi455x) against its record with no mismatch, and reports a mismatch
#      for every tampered record (tools/launch/tamper.py, tools/o3/tamper5.py).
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

step "isatest_launch replays every gfx1250 fixture"
lake build isatest_launch
lean=.lake/build/bin/isatest_launch
fix5=oracle/launch/fixtures_cdna5.json
l5 unpack --out "$tmp/objects5" > /dev/null
mkdir "$tmp/records5"
for f in oracle/launch/records5/*.json.gz; do
  gzip -dc "$f" > "$tmp/records5/$(basename "$f" .gz)"
done
if ! $lean --fixtures $fix5 --objects "$tmp/objects5" --records "$tmp/records5" \
    > "$tmp/replay5.log"; then
  grep -v '^ok ' "$tmp/replay5.log" | head -40
  exit 1
fi
tail -1 "$tmp/replay5.log"

step "isatest_launch reports tampered gfx1250 records"
tampered=0
for t in sgpr:enables_all_3d vgpr:multiwave exec:multiwave memory:enables_all_3d \
    kernarg:enables_all_3d wave:lds_full_40wg outcome:truncated ttmp8:enables_all_3d \
    ttmp6:cluster_2x2x2_3d rank:cluster_16 scratch:scratch_waves lane31:multiwave \
    wait12:o3_ds_2addr_test cluster:cluster_2x1x1 aperture:o3_cluster_load_test; do
  kind=${t%%:*} name=${t#*:}
  case $kind in
    sgpr|vgpr|exec|memory|kernarg|wave|outcome) tool=tools/launch/tamper.py ;;
    *) tool=tools/o3/tamper5.py ;;
  esac
  mkdir "$tmp/t-$kind"
  python3 -I $tool "$kind" "$tmp/records5/$name.json" "$tmp/t-$kind/$name.json"
  if $lean --fixtures $fix5 --objects "$tmp/objects5" --records "$tmp/t-$kind" --only "$name" \
      > "$tmp/t-$kind.log" 2>&1; then
    echo "isatest_launch accepted a gfx1250 record with a tampered $kind ($name)"
    exit 1
  fi
  grep -q "^mismatch $name" "$tmp/t-$kind.log"
  tampered=$((tampered + 1))
done
echo "$tampered tampered records reported"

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
