#!/bin/bash
# SPDX-License-Identifier: MIT
# V5 case-study checks (docs/v5.md), on nod:
#   1. build the V5 theorem modules;
#   2. every V5 equivalence depends only on propext, Classical.choice and Quot.sound;
#   3. tools/v6_report.py --check: each theorem's file has the theorem and names its classes,
#      every form has O1 evidence, and reports/v6.md has the recomputed V6 verdicts.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }

mods=(Pr243196 Pr230701 Pr243098 Pr241946 Pr248230)
thms=(Pr243196.equiv Pr230701.equiv Pr243098.equiv126 Pr243098.equiv12 Pr241946.equiv
  Pr248230.equiv)

step "build the V5 theorems"
lake build "${mods[@]/#/+RjIsa.Logic.Examples.V5.}"

step "axioms of the V5 equivalences"
{
  for m in "${mods[@]}"; do echo "import RjIsa.Logic.Examples.V5.$m"; done
  for t in "${thms[@]}"; do echo "#print axioms RjIsa.Logic.Examples.V5.$t"; done
} > "$tmp/Axioms.lean"
lake env lean "$tmp/Axioms.lean" | tee "$tmp/axioms.out"
[ "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$tmp/axioms.out")" \
  = "${#thms[@]}" ] || { echo "ci_v5: unexpected axioms"; exit 1; }

step "V6 report (tools/v6_report.py --check)"
python3 -I tools/v6_report.py --check
