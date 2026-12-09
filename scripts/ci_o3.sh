#!/bin/bash
# SPDX-License-Identifier: MIT
# O3 kernel oracle checks, run by scripts/ci.sh (on nod); no recording (scripts/o3_full.sh is the
# on-demand rebuild and re-record):
#   1. the fixture list (inventory/isa/cdna4/o3_fixtures.json and the generated section of
#      docs/o3.md) regenerates identically from the launch manifest and the pinned build;
#   2. the committed recordings (oracle/kernel/recordings) match their manifest
#      (inventory/isa/cdna4/o3_manifest.json), whose identity matches the tree; every recording
#      passes its expected outcome and the upstream golden check; relational fixtures equal their
#      references; the native_baseline recording equals oracle/baseline's frozen run;
#   3. the Python check refuses a replaced recording;
#   4. isatest_o3 parses every recording (round trip), round-trips every wave through WaveState,
#      self-compares, detects every injected difference, checks the relational pairs, and runs
#      the plugged-in machine (RjIsaTest.O3.Run, the dispatch machine) with --require-runnable:
#      every fixture passes but the UNSUPPORTED ones, which must be not runnable (the reasons are
#      in docs/o3.md, "The machine"); its results pass check-results; with the replay machine
#      every fixture passes;
#   5. isatest_o3 refuses a recording of another corpus identity.
#
#   RJ, RJB          the pinned rocjitsu source and Release build (read-only)
#   KERNELREC_BUILD  recorder build directory (optional; its build.json saves rehashing RJB)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
export RJ RJB PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
rec=oracle/kernel/recordings
o3() { python3 -I tools/kernel/o3.py "$@"; }
isatest() {
  .lake/build/bin/isatest_o3 --manifest inventory/isa/cdna4/o3_manifest.json \
    --fixtures inventory/isa/cdna4/o3_fixtures.json --comparator oracle/kernel/comparator.json "$@"
}

step "O3 fixture list regenerates identically"
o3 fixtures --check

step "O3 recordings vs manifest, expected outcomes, relational pairs"
o3 check
o3 baseline-crosscheck

step "O3 check refuses a replaced recording"
mkdir "$tmp/swap"
cp $rec/*.json.gz "$tmp/swap/"
first=$(ls $rec/*.json.gz | head -1)
second=$(ls $rec/*.json.gz | sed -n 2p)
cp "$second" "$tmp/swap/$(basename "$first")"
if o3 check --records "$tmp/swap" > "$tmp/swap.log" 2>&1; then
  echo "o3.py check accepted a replaced recording"
  exit 1
fi
grep -q "sha256 differs" "$tmp/swap.log"

step "O3 test driver (isatest_o3) with the dispatch machine"
lake build isatest_o3
mkdir "$tmp/r"
for f in $rec/*.json.gz; do
  gzip -dc "$f" > "$tmp/r/$(basename "$f" .gz)"
done
# The fixtures the model does not support (docs/o3.md, "The machine"): each must be not runnable.
UNSUPPORTED=(
  "scratch_spill_probe@XcdFanoutKfdTest.FanoutRunsAPrivateMemoryKernelAcrossEveryXcd"
  "vector_add@VectorAddStressTest.FanoutWithoutAcquireKeepsStalePeerCaches"
)
unsupported=()
for u in "${UNSUPPORTED[@]}"; do unsupported+=(--unsupported "$u"); done
isatest --results "$tmp/results.json" --require-runnable "${unsupported[@]}" "$tmp/r"/*.json \
  | tee "$tmp/machine.log"
supported=$(( $(ls $rec/*.json.gz | wc -l) - ${#UNSUPPORTED[@]} ))
grep -q "machine rjisa-dispatch: \[(not-runnable, ${#UNSUPPORTED[@]}), (pass, $supported)\]; failures 0" \
  "$tmp/machine.log"
o3 check-results "$tmp/results.json"
isatest --replay "$tmp/r"/*.json > "$tmp/replay.log"
grep -q "machine replay: \[(pass, $(ls $rec/*.json.gz | wc -l))\]; failures 0" "$tmp/replay.log"

step "O3 test driver refuses a recording of another corpus identity"
mkdir "$tmp/bad"
cp "$tmp/r"/*.json "$tmp/bad/"
victim=$(ls "$tmp/bad"/*.json | head -1)
sed -i '1s/"corpus":"[0-9a-f]*"/"corpus":"00000000000000000000000000000000"/' "$victim"
if isatest --replay "$tmp/bad"/*.json > "$tmp/bad.log"; then
  echo "isatest_o3 accepted a recording of another corpus identity"
  exit 1
fi
grep -q "corpus identity" "$tmp/bad.log"

echo "PASSED: o3"
