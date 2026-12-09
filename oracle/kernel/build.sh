#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the O3 kernel recorder (oracle/kernel/src) against the pinned read-only rocjitsu build,
# as oracle/isarec/build.sh builds the O1 recorder (tools/isarec/build_recorder.py).
#   RJB             pinned rocjitsu Release build (default: the build-rocjitsu-e74d2436 tree)
#   KERNELREC_BUILD output directory (default: ~/rjisa-builds/kernelrec); the recorder is
#                   bin/kernelrec, its build record bin/build.json
# The SimulatedKfd path (driver kfd-scratch) starts rocjitsu's memory keeper, which rocjitsu looks
# up relative to the binary that links it (memory_backing.cpp:181-208): the installed layout
# ../libexec/rocjitsu/rocjitsu-memory is a symlink to the pinned build's helper.
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${KERNELREC_BUILD:=$HOME/rjisa-builds/kernelrec}"
python3 -I tools/isarec/build_recorder.py --rjb "$RJB" --src oracle/kernel/src \
  --out "$KERNELREC_BUILD/bin" --name kernelrec "$@"
mkdir -p "$KERNELREC_BUILD/libexec/rocjitsu"
ln -sfn "$RJB/tools/rocjitsu-memory" "$KERNELREC_BUILD/libexec/rocjitsu/rocjitsu-memory"
