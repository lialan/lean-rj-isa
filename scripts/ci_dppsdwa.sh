#!/bin/bash
# SPDX-License-Identifier: MIT
# U-DPPSDWA checks, run by scripts/ci.sh (on nod). Fast: no recorder, no rocjitsu launch
# (scripts/dppsdwa_full.sh is the on-demand full-corpus check, scripts/run_ffi_rocjitsu.sh the
# end-to-end one).
#   1. tools/exec_gen/dppsdwa.py --check: the generated modifier descriptors
#      (RjIsa/Exec/Gen/Cdna4/DppSdwa.lean) and VFP SDWA translations
#      (RjIsa/Exec/Gen/Cdna4/DppSdwaVfp.lean) match the ExecSpec, the forms inventory and the
#      execute_modifier_impl bodies in $RJ;
#   2. the modifier-path records of the committed O1 fixture shards (src0 = 250 DPP, 249 SDWA of
#      the classes with a modifier path) replayed with isatest_o1 --subset, with and without the
#      NaN allowance, and checked by tools/exec_gen/check_o1_dppsdwa.py --fixtures: no failure,
#      no gap other than the decided U-VFP helper gaps, modes 2 and 3 exact.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fix=oracle/isarec/fixtures

step "generated modifier descriptors and SDWA translations are up to date (dppsdwa.py --check)"
python3 -I tools/exec_gen/dppsdwa.py --check --rj "$RJ"

step "O1 replay of the modifier-path fixture records (isatest_o1)"
lake build isatest_o1
python3 -I tools/exec_gen/check_o1_dppsdwa.py --split "$tmp" $fix/*.jsonl.gz
for p in dpp sdwa; do
  [ -d "$tmp/$p" ] || { echo "no $p records in the fixtures"; exit 1; }
  for m in allow exact; do
    for f in "$tmp/$p"/*.jsonl; do
      b=${f%.jsonl}
      .lake/build/bin/isatest_o1 --subset --manifest $fix/manifest.json \
        --comparator oracle/isarec/comparator.json $([ $m = exact ] && echo --no-nan-allowance) \
        --results "$b.$m.json" "$f" > "$b.$m.log" 2>&1 || true
      [ -s "$b.$m.json" ] || { cat "$b.$m.log"; exit 1; }
    done
  done
done
python3 -I tools/exec_gen/check_o1_dppsdwa.py --check "$tmp" --fixtures

echo "PASSED: dppsdwa"
