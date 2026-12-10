#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the gfx1250 barrier recorder (oracle/barrier5) against the pinned read-only rocjitsu build
# with tools/isarec/build_recorder.py.
#   RJB              pinned rocjitsu Release build (default: the build-rocjitsu-e74d2436 tree)
#   BARRIER5_BUILD   output directory (default: ~/rjisa-builds/barrier5); bin/barrier5rec
#   JOBS             parallel compile jobs (default 6)
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${BARRIER5_BUILD:=$HOME/rjisa-builds/barrier5}"
python3 -I tools/isarec/build_recorder.py --rjb "$RJB" --src oracle/barrier5/src \
  --out "$BARRIER5_BUILD/bin" --name barrier5rec -j "${JOBS:-6}"
