#!/bin/bash
# SPDX-License-Identifier: MIT
# V5 case-study checks (docs/v5.md), on nod. Reads only the tree (no FFI run directories):
#   1. build the V5 theorem modules (issue level, wave machine, loop) and isatest_o2;
#   2. tools/v6_report.py --check: each theorem's file has the theorem and names its classes,
#      every form has O1 evidence, every theorem depends only on propext, Classical.choice and
#      Quot.sound, the shadow snapshot (inventory/isa/cdna4/v6_shadow.json) and the O2 fixtures
#      are usable, and reports/v6.md has the recomputed V6 verdicts and axioms.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
step() { echo "-- $*"; }

mods=(V5.Pr243196 V5.Pr230701 V5.Pr243098 V5.Pr241946 V5.Pr248230 V5.Pr230701Div
  V5.Pr243196Div V5.Pr237629 V5.LoopCount V5.SaxpyInsts Machine.V5 Machine.V5Rel
  Machine.LoopCount Machine.Saxpy)

step "build the V5 theorems and isatest_o2"
lake build "${mods[@]/#/+RjIsa.Logic.Examples.}" isatest_o2

step "V6 report (tools/v6_report.py --check)"
python3 -I tools/v6_report.py --check
