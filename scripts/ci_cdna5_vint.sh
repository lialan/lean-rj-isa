#!/bin/bash
# SPDX-License-Identifier: MIT
# cdna5 VINT checks (unit p8-vint), on nod:
#   1. cdna4 is frozen: tools/exec_gen/vint.py regenerates RjIsa/Exec/Gen/Cdna4/Vint*.lean byte for
#      byte; the cdna5 descriptors (RjIsa/Exec/Families/Cdna5/Gen/Vint*.lean) equal a fresh
#      `vint.py --arch cdna5` run on the pinned rocjitsu sources;
#   2. the family table, its V1 lemmas (RjIsa.Verify.Cdna5Vint), the cdna5 family join
#      (RjIsa.Exec.Table, `listed_tables5`) and the cdna4 VINT lemmas build;
#   3. the VINT family O1 command on the full cdna5 corpus: every VINT class has a form and a
#      passing record, no record fails, no open gap (tools/o1_cdna5/o1.py family VINT
#      --require-pass); the evidence file it writes equals the committed one.
#
#   RJ                     emulation/rocjitsu of the pinned rocm-systems checkout
#   ISAREC_CDNA5_RECORDS   the full cdna5 O1 corpus (default: o1.py's, oracle/isarec/records_cdna5
#                          of this checkout, else of the main checkout)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
step() { echo "-- $*"; }

step "generated VINT descriptors: cdna4 byte-identical, cdna5 fresh"
python3 -I tools/exec_gen/vint.py --rj "$RJ" --check
python3 -I tools/exec_gen/vint.py --arch cdna5 --rj "$RJ" --check

step "build: family table, V1 lemmas, cdna5 family join, cdna4 VINT lemmas"
lake build RjIsa.Exec.Families.Cdna5.Vint RjIsa.Verify.Cdna5Vint RjIsa.Exec.Table \
  RjIsa.Verify.ExecVint RjIsa.Verify.ExecCdna5Pilot

step "O1: VINT family on the full cdna5 corpus"
records=${ISAREC_CDNA5_RECORDS:-}
ev=inventory/isa/cdna5/evidence/vint.jsonl
cp "$ev" "$ev.ci"
trap 'mv -f "$ev.ci" "$ev"' EXIT
python3 -I tools/o1_cdna5/o1.py family VINT ${records:+--records "$records"} --jobs 8 --evidence \
  --require-pass | tail -5
cmp -s "$ev" "$ev.ci" || { echo "FAIL: $ev differs from a fresh run"; exit 1; }

echo "PASSED: cdna5 vint"
