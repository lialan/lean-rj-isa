#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the RegionExecutor port (oracle O2) against the pinned rocjitsu tree.
#
#   oracle/region/build.sh [BUILD_DIR] [TARGET...]
#
# BUILD_DIR defaults to ~/rjisa-builds/region; TARGETs default to rj_region_run and
# rj_kernel_equiv_tests. Idempotent: it creates the rocm-systems worktree at the pin when it is
# missing, links src/ and tests/ into it, applies patches/*.patch once, configures BUILD_DIR when
# it has no cache, and builds. Environment:
#   RJISA_ROCM      pinned rocm-systems worktree (default ~/rjisa-rocm-e74d2436)
#   RJISA_ROCM_REPO rocm-systems clone holding the pin (default ~/rj-arith-upstream/rocm-systems)
#   JOBS            ninja parallelism (default: ninja's)
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
PIN=e74d2436033fa1b00b26d3fbff0d9a7fbd70b9d3
TREE=${RJISA_ROCM:-$HOME/rjisa-rocm-e74d2436}
REPO=${RJISA_ROCM_REPO:-$HOME/rj-arith-upstream/rocm-systems}
BUILD=${1:-$HOME/rjisa-builds/region}
[ $# -gt 0 ] && shift
TARGETS=("$@")
[ ${#TARGETS[@]} -gt 0 ] || TARGETS=(rj_region_run rj_kernel_equiv_tests)
RJT=$TREE/emulation/rocjitsu

say() { echo "build.sh: $*"; }

# 1. The pinned tree.
if [ ! -d "$TREE" ]; then
  say "creating worktree $TREE at $PIN"
  git -C "$REPO" worktree add --detach "$TREE" "$PIN"
fi
have=$(git -C "$TREE" rev-parse HEAD)
[ "$have" = "$PIN" ] || { say "$TREE is at $have, want $PIN"; exit 1; }

# Every build dir of one source tree shares third_party/flatbuffers-build: one build at a time.
exec 9>"$TREE.build.lock"
flock 9

# 2. Sources: symlinks into the tree, so the build compiles this checkout.
link() {
  local from=$1 to=$2
  if [ -e "$to" ] && [ ! -L "$to" ]; then
    say "$to exists and is not a symlink; refusing to replace it"
    exit 1
  fi
  ln -sfn "$from" "$to"
}
link "$HERE/src" "$RJT/tools/kernel_equiv"
link "$HERE/tests" "$RJT/tests/kernel_equiv"

# 3. Patches to the pinned tree (applied once).
for p in "$HERE"/patches/*.patch; do
  if git -C "$TREE" apply --reverse --check "$p" 2>/dev/null; then
    continue
  fi
  say "applying $(basename "$p")"
  git -C "$TREE" apply "$p"
done

# 4. Configure (once per build dir).
if [ ! -f "$BUILD/CMakeCache.txt" ]; then
  mkdir -p "$BUILD"
  say "configuring $BUILD"
  CC=gcc-13 CXX=g++-13 cmake -S "$RJT" -B "$BUILD" -G Ninja \
    -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_CXX_FLAGS="-I$HOME/drmshim" \
    -DBUILD_TESTING=ON \
    -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
else
  src=$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$BUILD/CMakeCache.txt")
  [ "$src" = "$RJT" ] || { say "$BUILD was configured for $src, not $RJT"; exit 1; }
fi

# 5. Build.
say "building ${TARGETS[*]} in $BUILD"
ninja -C "$BUILD" ${JOBS:+-j "$JOBS"} "${TARGETS[@]}"
say "done: $BUILD/tools/kernel_equiv"
