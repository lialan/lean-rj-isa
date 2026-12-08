#!/bin/bash
# SPDX-License-Identifier: MIT
# lean-rj-isa CI (run on nod). Each step names what it checks; the first failure stops the run.
#
#   RJ     emulation/rocjitsu of the pinned rocm-systems checkout (inventory/upstream.lock.json)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH

fail=0
step() { echo "== $*"; }

step "pinned upstream checkout"
want=$(python3 -I -c 'import json;print(json.load(open("inventory/upstream.lock.json"))["rocm_systems"]["commit"])')
have=$(git -C "$RJ" rev-parse HEAD)
[ "$want" = "$have" ] || { echo "RJ is at $have, lock wants $want"; exit 1; }

step "scripts keep the executable bit"
bad=$(git ls-files -s 'scripts/*.sh' | awk '$1 != "100755" {print $4}')
[ -z "$bad" ] || { echo "scripts without the executable bit: $bad"; exit 1; }

step "lake build"
lake build

step "isalint"
lake exe isalint

step "upstream citations"
python3 -I tools/check_lean_citations.py "$RJ"

# Unit checks: every executable scripts/ci_<unit>.sh, in name order.
for s in scripts/ci_*.sh; do
  [ -x "$s" ] || continue
  step "$(basename "$s" .sh)"
  "$s"
done

echo "PASSED: $fail failing check(s)"
exit $fail
