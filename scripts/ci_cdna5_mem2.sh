#!/bin/bash
# SPDX-License-Identifier: MIT
# cdna5 VGLOBAL / VFLAT / VSCRATCH / VIMAGE checks (p8-mem2), on nod. Fast: no recorder, no
# rocjitsu launch.
#   1. the FLAT descriptor table is up to date with the class bodies
#      (tools/mem2/gen_flat_spec.py --check: RjIsa/Mem/Cdna5/FlatSpec.lean);
#   2. RjIsa.Verify.Cdna5Mem2 (descriptor tables, memory bodies, private FLAT addresses, tensor
#      DMA walk and checks, cluster multicast) and RjIsa.Verify.ExecCdna5Pilot (class 1622
#      issues) build;
#   3. the committed cdna5 fixtures (ALU and memory) replay restricted to the four families'
#      classes: every class has a form, no failure and no gap a decided gap does not name at the
#      callback, issue, tensor and deferred boundaries, a passing record for every class the
#      fixtures hold, and passing tensor and deferred records where the fixtures hold them
#      (tools/mem2/check_o1.py).
# The full-corpus check (not run here) is tools/o1_cdna5/o1.py family MEM_VGLOBAL|MEM_VFLAT|
# MEM_VSCRATCH|VIMAGE.
#
#   RJB  the pinned rocjitsu Release build (read-only; the O1 corpus checks)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
export RJB PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
o1() { python3 -I tools/o1_cdna5/o1.py "$@"; }

step "FLAT descriptor table vs the class bodies"
python3 -I tools/mem2/gen_flat_spec.py --check

step "build RjIsa.Verify.Cdna5Mem2, RjIsa.Verify.ExecCdna5Pilot, isatest_o1_cdna5, isatest_o1_mem_cdna5"
lake build RjIsa.Verify.Cdna5Mem2 RjIsa.Verify.ExecCdna5Pilot isatest_o1_cdna5 isatest_o1_mem_cdna5

classes=$(python3 -I tools/mem2/check_o1.py --list)
for corpus in fixtures mem-fixtures; do
  step "O1 replay of the $corpus restricted to the p8-mem2 classes"
  o1 run --corpus $corpus --no-build --classes "$classes" --out "$tmp/$corpus" \
    > "$tmp/$corpus.log" || { cat "$tmp/$corpus.log"; exit 1; }
  grep "^replayed\|^records" "$tmp/$corpus.log"
done
python3 -I tools/mem2/check_o1.py "$tmp/fixtures/results.json" "$tmp/mem-fixtures/results.json"

echo "PASSED: cdna5 mem2"
