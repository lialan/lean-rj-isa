#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the O2 region recorder (oracle/region/rec) against the pinned read-only rocjitsu build,
# as oracle/isarec/build_mem.sh builds the O1 memory recorder.
#   RJB          pinned rocjitsu Release build (default: the build-rocjitsu-e74d2436 tree)
#   O2REC_BUILD  output directory (required); isarec + build.json. The shared ~/rjisa-builds/o2rec
#                (read by gen.py by default) is refused unless O2REC_ALLOW_SHARED=1 (the
#                integrator, e.g. on a pin change; P171).
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${O2REC_BUILD:?set O2REC_BUILD to the recorder build directory}"
shared=$HOME/rjisa-builds/o2rec
if [ "$(realpath -m "$O2REC_BUILD")" = "$(realpath -m "$shared")" ] &&
    [ "${O2REC_ALLOW_SHARED:-}" != 1 ]; then
  echo "build_rec.sh: $shared is the shared recorder build; use a private O2REC_BUILD" \
    "(or O2REC_ALLOW_SHARED=1)" >&2
  exit 1
fi
exec python3 -I tools/isarec/build_recorder.py --rjb "$RJB" --src oracle/region/rec \
  --out "$O2REC_BUILD" "$@"
