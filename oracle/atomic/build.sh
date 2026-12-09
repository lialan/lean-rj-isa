#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the direct atomic oracle (oracle/atomic/src) against the pinned read-only rocjitsu build,
# with the compiler and flags CMake gave the rocjitsu tests (tools/atomic/build_oracle.py).
#   RJB            pinned rocjitsu Release build (default: the build-rocjitsu-e74d2436 tree)
#   ATOMIC_BUILD   output directory (default: ~/rjisa-builds/atomic); atomic_oracle + build.json
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${ATOMIC_BUILD:=$HOME/rjisa-builds/atomic}"
exec python3 -I tools/atomic/build_oracle.py --rjb "$RJB" --src oracle/atomic/src \
  --out "$ATOMIC_BUILD" "$@"
