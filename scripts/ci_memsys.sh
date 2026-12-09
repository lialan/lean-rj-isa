#!/bin/bash
# SPDX-License-Identifier: MIT
# U-MEMSYS checks (docs/memory.md, "Completion"), run by scripts/ci.sh on nod:
#   1. RjIsa/Mem/Gen/Cdna4Meta.lean (the issue metadata of every cdna4 memory class) is what
#      tools/mem/gen_mem_meta.py generates from the pinned rocjitsu sources;
#   2. the memory model and its lemmas build (RjIsa.Mem.Issue, RjIsa.Verify.MemSys); their
#      `#guard`s run during the build.
# The issue-boundary comparison of the memory corpus runs in scripts/ci_isarec_mem.sh (fixtures)
# and scripts/isarec_mem_full.sh (full corpus).
#
#   RJ     emulation/rocjitsu of the pinned rocm-systems checkout
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
step() { echo "-- $*"; }

step "memory issue metadata vs the pinned constructors"
python3 -I tools/mem/gen_mem_meta.py "$RJ" --check

step "memory model and lemmas"
lake build RjIsa.Mem.Issue RjIsa.Verify.MemSys

echo "PASSED: memsys"
