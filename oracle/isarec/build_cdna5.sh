#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the gfx1250 O1 recorder (oracle/isarec/src/cdna5) against the pinned read-only rocjitsu
# build.
#   RJB                 pinned rocjitsu Release build (default: the build-rocjitsu-e74d2436 tree)
#   ISAREC_CDNA5_BUILD  output directory (default: ~/rjisa-builds/isarec-cdna5); holds isarec5 +
#                       build.json
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${ISAREC_CDNA5_BUILD:=$HOME/rjisa-builds/isarec-cdna5}"
exec python3 -I tools/isarec/build_recorder.py --rjb "$RJB" --src oracle/isarec/src/cdna5 \
  --out "$ISAREC_CDNA5_BUILD" --name isarec5 "$@"
