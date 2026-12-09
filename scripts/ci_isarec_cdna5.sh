#!/bin/bash
# SPDX-License-Identifier: MIT
# cdna5 (gfx1250) O1 oracle checks (on nod); no corpus generation (scripts/isarec_cdna5_full.sh is
# the on-demand full check). The cdna5 corpus is native only: no Lean replay yet.
#   1. the committed corpus manifest (inventory/isa/cdna5/o1_manifest.json) matches the tree:
#      inputs, generator, budgets, recorder sources, plan, seed, rocjitsu build id, compiler,
#      target, comparator options;
#   2. the per-family budgets (tools/isarec/budgets/cdna5) match the budget rules;
#   3. the committed fixtures (oracle/isarec/fixtures/cdna5) match their manifest, shard by shard;
#   4. every fixture record is structurally valid (validate) and every gate witness is present;
#   5. the identity self-test detects a changed input field, a replaced record, a removed shard,
#      a changed budget and results reused after a comparator change.
#
#   RJB                 the pinned rocjitsu Release build (read-only)
#   ISAREC_CDNA5_BUILD  recorder build directory (optional; its build.json saves rehashing RJB)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
export RJB
step() { echo "-- $*"; }
gen() { python3 -I tools/isarec/gen.py --arch cdna5 "$@"; }
fix=oracle/isarec/fixtures/cdna5

step "cdna5 O1 corpus manifest vs tree"
gen check --manifest-only

step "cdna5 O1 budgets vs budget rules"
gen budgets --check

step "cdna5 O1 fixtures vs their manifest"
gen check --manifest $fix/manifest.json --records $fix

step "cdna5 O1 fixture records: structure and gate witnesses"
gen validate --records $fix
gates=$(gen gate --records $fix | grep -o '"control":"gate_[a-z0-9_]*' | sed 's/.*"gate_//' \
  | sort -u | tr '\n' ' ')
for g in w32 span_cross span_end setreg; do
  case " $gates" in
    *" $g"*) ;;
    *) echo "cdna5 fixtures lack the gate witness family gate_$g (have: $gates)"; exit 1 ;;
  esac
done

step "cdna5 O1 identity self-test"
python3 -I tools/isarec/test_identity_cdna5.py

echo "PASSED: isarec cdna5"
