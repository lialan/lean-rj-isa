#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the O1 memory recorder (oracle/isarec/mem) against the pinned read-only rocjitsu build,
# exactly as oracle/isarec/build.sh builds the ALU recorder.
#   RJB                pinned rocjitsu Release build (default: the build-rocjitsu-e74d2436 tree)
#   ISAREC_MEM_BUILD   output directory (default: ~/rjisa-builds/isarec-mem); isarec + build.json
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${ISAREC_MEM_BUILD:=$HOME/rjisa-builds/isarec-mem}"
exec python3 -I tools/isarec/build_recorder.py --rjb "$RJB" --src oracle/isarec/mem \
  --out "$ISAREC_MEM_BUILD" "$@"
