#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Re-run the native gfx950 baseline launch and check every digest recorded in
# oracle/baseline/manifest.json (exit status 1 on any difference).
#
#   RJ   pinned rocjitsu source (rocm-systems e74d2436, emulation/rocjitsu)
#   RJB  pinned full Release build of $RJ (read-only)
#   RJISA_BASELINE_BUILD  harness build directory (default ~/rjisa-builds/p0-baseline/harness)
#
# scripts/run_native_baseline.sh            rebuild the harness, run, check
# scripts/run_native_baseline.sh --freeze   rebuild, run, rewrite the manifest and artifacts
set -euo pipefail

: "${RJ:?set RJ to the pinned rocjitsu source}"
: "${RJB:?set RJB to the pinned rocjitsu build}"
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
BUILD=${RJISA_BASELINE_BUILD:-$HOME/rjisa-builds/p0-baseline/harness}
MODE=check
if [[ ${1:-} == --freeze ]]; then
    MODE=freeze
fi

python3 -I "$ROOT/tools/baseline/build_harness.py" --rjb "$RJB" --rj "$RJ" \
    --source "$ROOT/oracle/baseline/harness/native_launch.cpp" --out "$BUILD"
python3 -I "$ROOT/tools/baseline/native_baseline.py" "$MODE" --root "$ROOT" --harness-dir "$BUILD"
