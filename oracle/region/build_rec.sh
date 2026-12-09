#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the O2 region recorder (oracle/region/rec) against the pinned read-only rocjitsu build,
# as oracle/isarec/build_mem.sh builds the O1 memory recorder.
#   RJB          pinned rocjitsu Release build (default: the build-rocjitsu-e74d2436 tree)
#   O2REC_BUILD  output directory (default: ~/rjisa-builds/o2rec); isarec + build.json
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${O2REC_BUILD:=$HOME/rjisa-builds/o2rec}"
exec python3 -I tools/isarec/build_recorder.py --rjb "$RJB" --src oracle/region/rec \
  --out "$O2REC_BUILD" "$@"
