#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the gfx1250 (cdna5) O2 region recorder (oracle/region/rec/cdna5) against the pinned
# read-only rocjitsu build, as build_rec.sh builds the gfx950 one.
#   RJB           pinned rocjitsu Release build (default: the build-rocjitsu-e74d2436 tree)
#   O2REC5_BUILD  output directory (required); isarec + build.json. The shared
#                 ~/rjisa-builds/o2rec-cdna5 (read by gen.py --arch cdna5 by default) is refused
#                 unless O2REC_ALLOW_SHARED=1 (the integrator, e.g. on a pin change; P171).
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${O2REC5_BUILD:?set O2REC5_BUILD to the recorder build directory}"
shared=$HOME/rjisa-builds/o2rec-cdna5
if [ "$(realpath -m "$O2REC5_BUILD")" = "$(realpath -m "$shared")" ] &&
    [ "${O2REC_ALLOW_SHARED:-}" != 1 ]; then
  echo "build_rec_cdna5.sh: $shared is the shared recorder build; use a private O2REC5_BUILD" \
    "(or O2REC_ALLOW_SHARED=1)" >&2
  exit 1
fi
exec python3 -I tools/isarec/build_recorder.py --rjb "$RJB" --src oracle/region/rec/cdna5 \
  --out "$O2REC5_BUILD" "$@"
