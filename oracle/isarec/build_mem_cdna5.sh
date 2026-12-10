#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the gfx1250 (cdna5) O1 memory recorder (oracle/isarec/mem/cdna5) against the pinned
# read-only rocjitsu build, as build_mem.sh builds the cdna4 one.
#   RJB                      pinned rocjitsu Release build (default: build-rocjitsu-e74d2436)
#   ISAREC_MEM_CDNA5_BUILD   output directory (required). The shared
#                            ~/rjisa-builds/isarec-mem-cdna5 (read by gen_mem.py --arch cdna5 by
#                            default) is refused unless ISAREC_ALLOW_SHARED=1 (the integrator,
#                            e.g. on a pin change).
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${ISAREC_MEM_CDNA5_BUILD:?set ISAREC_MEM_CDNA5_BUILD to the recorder build directory}"
shared=$HOME/rjisa-builds/isarec-mem-cdna5
if [ "$(realpath -m "$ISAREC_MEM_CDNA5_BUILD")" = "$(realpath -m "$shared")" ] &&
    [ "${ISAREC_ALLOW_SHARED:-}" != 1 ]; then
  echo "build_mem_cdna5.sh: $shared is the shared recorder build; use a private" \
    "ISAREC_MEM_CDNA5_BUILD (or ISAREC_ALLOW_SHARED=1)" >&2
  exit 1
fi
exec python3 -I tools/isarec/build_recorder.py --rjb "$RJB" --src oracle/isarec/mem/cdna5 \
  --out "$ISAREC_MEM_CDNA5_BUILD" "$@"
