#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the gfx1250 O3 recorder (oracle/kernel/cdna5, docs/o3.md "gfx1250") against the pinned
# read-only rocjitsu build with tools/isarec/build_recorder.py, and the rjhip HIP host library
# (oracle/kernel/rjhip) the gfx1250 corpus programs link against.
#   RJB              pinned rocjitsu Release build (default: the build-rocjitsu-e74d2436 tree)
#   KERNELREC5_BUILD output directory (default: ~/rjisa-builds/kernelrec5); bin/kernelrec5,
#                    bin/build.json, lib/librjhip.a and lib/rjhip.json
#   ROCM             ROCm install whose HIP headers declare the API rjhip serves (default /opt/rocm)
#   JOBS             parallel compile jobs (default 6)
set -euo pipefail
cd "$(dirname "$0")/../../.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${KERNELREC5_BUILD:=$HOME/rjisa-builds/kernelrec5}"
: "${ROCM:=/opt/rocm}"
python3 -I tools/isarec/build_recorder.py --rjb "$RJB" --src oracle/kernel/cdna5 \
  --out "$KERNELREC5_BUILD/bin" --name kernelrec5 -j "${JOBS:-6}"
mkdir -p "$KERNELREC5_BUILD/lib"
"$ROCM/lib/llvm/bin/amdclang++" -std=c++20 -O2 -fPIC -Wall -Wextra -Wno-unused-parameter \
  -D__HIP_PLATFORM_AMD__ -I"$ROCM/include" -c oracle/kernel/rjhip/rjhip.cpp \
  -o "$KERNELREC5_BUILD/lib/rjhip.o"
rm -f "$KERNELREC5_BUILD/lib/librjhip.a"
ar rcs "$KERNELREC5_BUILD/lib/librjhip.a" "$KERNELREC5_BUILD/lib/rjhip.o"
# rjhip.json: the source the library was built from (tools/o3/o3_cdna5.py checks it).
printf '{"source_sha256": "%s", "library_sha256": "%s", "compiler": "%s"}\n' \
  "$(sha256sum oracle/kernel/rjhip/rjhip.cpp | cut -d' ' -f1)" \
  "$(sha256sum "$KERNELREC5_BUILD/lib/librjhip.a" | cut -d' ' -f1)" \
  "$("$ROCM/lib/llvm/bin/amdclang++" --version | head -1)" > "$KERNELREC5_BUILD/lib/rjhip.json"
