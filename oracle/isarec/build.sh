#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the O1 recorder (oracle/isarec/src) against the pinned read-only rocjitsu build.
#   RJB            pinned rocjitsu Release build (default: the build-rocjitsu-e74d2436 tree)
#   ISAREC_BUILD   output directory (default: ~/rjisa-builds/isarec); holds isarec + build.json
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${ISAREC_BUILD:=$HOME/rjisa-builds/isarec}"
exec python3 -I tools/isarec/build_recorder.py --rjb "$RJB" --src oracle/isarec/src \
  --out "$ISAREC_BUILD" "$@"
