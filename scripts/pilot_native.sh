#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Re-run the native gfx950 pilot fixture (oracle/pilot, issue P9) and check every digest and
# per-form count recorded in oracle/pilot/manifest.json (exit status 1 on any difference).
#
#   RJ   pinned rocjitsu source (rocm-systems e74d2436, emulation/rocjitsu)
#   RJB  pinned full Release build of $RJ (read-only)
#   RJISA_PILOT_BUILD  build directory (default ~/rjisa-builds/p1-pilot): the harness in
#                      harness/ (tools/baseline/build_harness.py), the kernel in kernel/
#
# scripts/pilot_native.sh            rebuild the harness and the kernel, run, check
# scripts/pilot_native.sh --freeze   rebuild, run, rewrite oracle/pilot/manifest.json and the artifacts
#
# oracle/pilot/pilot_native.py compare --exe HARNESS --out DIR [--env K=V ...] replays the
# acceptance launch with another harness binary against the manifest.
set -euo pipefail

: "${RJ:?set RJ to the pinned rocjitsu source}"
: "${RJB:?set RJB to the pinned rocjitsu build}"
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
BUILD=${RJISA_PILOT_BUILD:-$HOME/rjisa-builds/p1-pilot}
MODE=check
if [[ ${1:-} == --freeze ]]; then
    MODE=freeze
fi

python3 -I "$ROOT/tools/baseline/build_harness.py" --rjb "$RJB" --rj "$RJ" \
    --source "$ROOT/oracle/baseline/harness/native_launch.cpp" --out "$BUILD/harness"
python3 -I "$ROOT/oracle/pilot/pilot_native.py" "$MODE" --root "$ROOT" \
    --harness-dir "$BUILD/harness" --build-dir "$BUILD/kernel"
