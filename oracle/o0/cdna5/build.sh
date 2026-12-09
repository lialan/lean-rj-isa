#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the gfx1250 (cdna5) O0 probe against the pinned, prebuilt rocjitsu (read-only) into
# $O0_BUILD, with the compile and link flags of the shared oracle/o0/build_args.py.
#   RJ        emulation/rocjitsu of the pinned rocm-systems checkout
#   RJB       the pinned rocjitsu Release build (compile_commands.json, build.ninja, objects)
#   O0_BUILD  output directory (default ~/rjisa-builds/o0-cdna5)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${O0_BUILD:=$HOME/rjisa-builds/o0-cdna5}"
mkdir -p "$O0_BUILD"
python3 -I "$here/gen_fields.py" "$RJ" "$O0_BUILD/fields_dump.inc"
mapfile -t cflags < <(python3 -I "$here/../build_args.py" "$RJB" compile)
mapfile -t lflags < <(python3 -I "$here/../build_args.py" "$RJB" link)
g++-13 "${cflags[@]}" -I"$O0_BUILD" -c "$here/probe.cpp" -o "$O0_BUILD/probe.o"
g++-13 "$O0_BUILD/probe.o" "${lflags[@]}" -o "$O0_BUILD/probe"
echo "built $O0_BUILD/probe"
