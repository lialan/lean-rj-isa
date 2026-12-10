#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the gfx1250 (cdna5) O2 region recorder (oracle/region/rec/cdna5) against the pinned
# read-only rocjitsu build, as build_rec.sh builds the gfx950 one.
#   RJB           pinned rocjitsu Release build (default: the build-rocjitsu-e74d2436 tree)
#   O2REC5_BUILD  output directory (default: ~/rjisa-builds/o2rec-cdna5); isarec + build.json
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${O2REC5_BUILD:=$HOME/rjisa-builds/o2rec-cdna5}"
exec python3 -I tools/isarec/build_recorder.py --rjb "$RJB" --src oracle/region/rec/cdna5 \
  --out "$O2REC5_BUILD" "$@"
