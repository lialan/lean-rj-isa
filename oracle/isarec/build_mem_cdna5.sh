#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the gfx1250 (cdna5) O1 memory recorder (oracle/isarec/mem/cdna5) against the pinned
# read-only rocjitsu build, as build_mem.sh builds the cdna4 one.
#   RJB                      pinned rocjitsu Release build (default: build-rocjitsu-e74d2436)
#   ISAREC_MEM_CDNA5_BUILD   output directory (default: ~/rjisa-builds/isarec-mem-cdna5)
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${ISAREC_MEM_CDNA5_BUILD:=$HOME/rjisa-builds/isarec-mem-cdna5}"
exec python3 -I tools/isarec/build_recorder.py --rjb "$RJB" --src oracle/isarec/mem/cdna5 \
  --out "$ISAREC_MEM_CDNA5_BUILD" "$@"
