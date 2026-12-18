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

step "pinned Lean compiler and arithmetic dependency"
[[ $(cat lean-toolchain) == leanprover/lean4:v4.37.0 ]]
[[ $(lean --githash) == 8ace68f13a4e75a6379035dc8cb6366221ca8c1d ]]
pin=$(python3 -I - <<'PYTHON'
import json
from pathlib import Path
import re

lock = json.load(open("inventory/upstream.lock.json"))
arith = lock["lean_rj_arith"]
manifest = json.load(open("lake-manifest.json"))
dep, = manifest["packages"]
pin = arith["commit"]
tc = Path("lean-toolchain").read_text().strip()
if (manifest["name"].strip("«»") != "lean-rj-isa" or dep["name"].strip("«»") != "lean-rj-arith"
        or dep["type"] != "git" or dep["inherited"] or dep["url"] != arith["url"]
        or not re.fullmatch("[0-9a-f]{40}", pin) or dep["rev"] != pin or dep["inputRev"] != pin
        or tc != lock["lean_toolchain"]):
    raise SystemExit("Lake manifest or toolchain differs from inventory/upstream.lock.json")
print(pin)
PYTHON
)
lake env lean --version
dep=.lake/packages/lean-rj-arith
cmp lean-toolchain "$dep/lean-toolchain"
[[ $(git -C "$dep" rev-parse HEAD) == "$pin" ]]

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
