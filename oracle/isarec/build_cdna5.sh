#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the gfx1250 O1 recorder (oracle/isarec/src/cdna5) against the pinned read-only rocjitsu
# build.
#   RJB                 pinned rocjitsu Release build (default: the build-rocjitsu-e74d2436 tree)
#   ISAREC_CDNA5_BUILD  output directory (required); holds isarec5 + build.json. The shared
#                       ~/rjisa-builds/isarec-cdna5 (read by gen.py --arch cdna5 by default) is
#                       refused unless ISAREC_ALLOW_SHARED=1 (the integrator, e.g. on a pin
#                       change).
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${ISAREC_CDNA5_BUILD:?set ISAREC_CDNA5_BUILD to the recorder build directory}"
shared=$HOME/rjisa-builds/isarec-cdna5
if [ "$(realpath -m "$ISAREC_CDNA5_BUILD")" = "$(realpath -m "$shared")" ] &&
    [ "${ISAREC_ALLOW_SHARED:-}" != 1 ]; then
  echo "build_cdna5.sh: $shared is the shared recorder build; use a private ISAREC_CDNA5_BUILD" \
    "(or ISAREC_ALLOW_SHARED=1)" >&2
  exit 1
fi
exec python3 -I tools/isarec/build_recorder.py --rjb "$RJB" --src oracle/isarec/src/cdna5 \
  --out "$ISAREC_CDNA5_BUILD" --name isarec5 "$@"
