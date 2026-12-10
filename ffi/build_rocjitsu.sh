#!/bin/bash
# SPDX-License-Identifier: MIT
# Build rocjitsu with the lean-rj-isa execution backend (docs/ffi.md, "Building").
#
#   ffi/build_rocjitsu.sh ROCM_SYSTEMS BUILD_DIR [NINJA_TARGET...]
#
# ROCM_SYSTEMS is a rocm-systems checkout at the pinned commit (inventory/upstream.lock.json),
# for example `git -C ~/rj-arith-upstream/rocm-systems worktree add --detach DIR <commit>`.
# A clean checkout gets ffi/patches/*.patch applied; an already patched one must hold exactly
# those patches. The backend sources (ffi/include, ffi/runtime, ffi/rocjitsu) are copied to
# BUILD_DIR/rjisa-ffi, so the build does not refer to this checkout, which may be a worktree that
# goes away. The build is configured as the pinned Release build (gcc-13, Ninja,
# compile_commands.json, -I$HOME/drmshim) plus RJ_LEAN_BACKEND_DIR=BUILD_DIR/rjisa-ffi, then the
# targets are built (default rocjitsu_tests, whose link the FFI harness reuses).
set -euo pipefail
FFI=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
ROOT=$(dirname "$FFI")
SRC=${1:?usage: build_rocjitsu.sh ROCM_SYSTEMS BUILD_DIR [TARGET...]}
B=${2:?usage: build_rocjitsu.sh ROCM_SYSTEMS BUILD_DIR [TARGET...]}
shift 2
targets=("$@")
[ ${#targets[@]} -gt 0 ] || targets=(rocjitsu_tests)

pin=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["rocm_systems"]["commit"])' \
  "$ROOT/inventory/upstream.lock.json")
head=$(git -C "$SRC" rev-parse HEAD)
[[ $head == "$pin"* || $pin == "$head"* ]] || { echo "build_rocjitsu: $SRC is at $head, the pin is $pin"; exit 1; }
if git -C "$SRC" diff --quiet; then
  for p in "$FFI"/patches/*.patch; do
    git -C "$SRC" apply "$p"
    echo "build_rocjitsu: applied $(basename "$p")"
  done
else
  for p in "$FFI"/patches/*.patch; do
    git -C "$SRC" apply --reverse --check "$p" ||
      { echo "build_rocjitsu: $SRC has changes other than $(basename "$p")"; exit 1; }
  done
  echo "build_rocjitsu: $SRC already holds the patches"
fi

SNAP=$B/rjisa-ffi
mkdir -p "$SNAP"
for d in include runtime rocjitsu; do
  rsync -a --delete "$FFI/$d/" "$SNAP/$d/"
done
echo "build_rocjitsu: backend sources $(git -C "$ROOT" rev-parse --short HEAD) copied to $SNAP"
# CMake rewrites .ninja_log with its CMAKE_MAKE_PROGRAM after generating; a different ninja on PATH
# then finds a log of another version and rebuilds everything, so both are the ninja on PATH.
CC=gcc-13 CXX=g++-13 cmake -S "$SRC/emulation/rocjitsu" -B "$B" -G Ninja -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_MAKE_PROGRAM="$(command -v ninja)" \
  -DCMAKE_EXPORT_COMPILE_COMMANDS=ON -DCMAKE_CXX_FLAGS="-I$HOME/drmshim" -DRJ_LEAN_BACKEND_DIR="$SNAP"
start=$(date +%s)
ninja -C "$B" -j "${RJISA_JOBS:-28}" "${targets[@]}"
echo "build_rocjitsu: built ${targets[*]} in $(( $(date +%s) - start )) s"
