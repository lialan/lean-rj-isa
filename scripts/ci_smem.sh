#!/bin/bash
# SPDX-License-Identifier: MIT
# SMEM checks (U-ADDR SMEM, docs/memory.md), run by scripts/ci.sh (on nod). Fast, no recorder:
#   1. tools/mem/smem_bodies.py: every MEM_SMEM execute_impl is one of the three SMEM templates
#      (load, store, atomic) and the Lean class body and table arm of every class match it;
#   2. the check detects a seeded wrong class body (a dword count) and a seeded wrong atomic
#      operation.
# The O1 replay of the SMEM classes is part of scripts/ci_isarec_mem.sh (fixtures) and
# scripts/isarec_mem_full.sh (full corpus).
#
#   RJ   emulation/rocjitsu of the pinned rocm-systems checkout
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }

step "SMEM class bodies vs upstream"
python3 -I tools/mem/smem_bodies.py "$RJ"

step "SMEM body check detects seeded wrong bodies"
seed() {
  rm -rf "$tmp/RjIsa"
  mkdir -p "$tmp/RjIsa/Exec/Hand/Cdna4/Mem" "$tmp/RjIsa/Exec/Families"
  cp RjIsa/Exec/Families/MemSmem.lean "$tmp/RjIsa/Exec/Families/"
  sed "$1" RjIsa/Exec/Hand/Cdna4/Mem/Smem.lean > "$tmp/RjIsa/Exec/Hand/Cdna4/Mem/Smem.lean"
  if python3 -I tools/mem/smem_bodies.py "$RJ" "$tmp" > "$tmp/seed.log"; then
    echo "smem_bodies.py accepted a seeded wrong body ($1)"
    exit 1
  fi
  grep -q "^error: " "$tmp/seed.log"
}
seed 's/^def sLoadDwordx2 \(.*\) smemLoad c 2 i$/def sLoadDwordx2 \1 smemLoad c 4 i/'
seed 's/^def sAtomicUmaxX2 \(.*\) smemAtomic c \.umax 2 2 i$/def sAtomicUmaxX2 \1 smemAtomic c .smax 2 2 i/'

echo "PASSED: smem"
