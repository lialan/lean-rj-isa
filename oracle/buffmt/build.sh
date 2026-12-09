#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the direct buffer-format oracle (oracle/buffmt/src) against the pinned read-only rocjitsu
# build (docs/buffmt.md).
#   RJB            pinned rocjitsu Release build (default: the build-rocjitsu-e74d2436 tree)
#   BUFFMT_BUILD   output directory (default: ~/rjisa-builds/buffmt); holds buffmt + build.json
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${BUFFMT_BUILD:=$HOME/rjisa-builds/buffmt}"
exec python3 -I tools/buffmt/build.py --rjb "$RJB" --src oracle/buffmt/src --out "$BUFFMT_BUILD" "$@"
