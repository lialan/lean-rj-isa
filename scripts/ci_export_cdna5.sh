#!/bin/bash
# SPDX-License-Identifier: MIT
# gfx1250 rj_isa_diff export checks (docs/logic.md, "rj_isa_diff export on gfx1250"), on nod.
# Reads only the tree:
#   1. export_lean.py --arch cdna4 gen --check: the explicit cdna4 path regenerates the gfx950
#      modules byte for byte (scripts/ci_export.sh checks the default path the same way);
#   2. export_lean.py --arch cdna5 gen --check: the fixtures under oracle/isadiff/cdna5 have their
#      manifest hashes and the generated modules (RjIsa/Logic/Export/Cdna5/Gen/*.lean, the
#      Cdna5/Gen.lean index, the export5 block of RjIsa.lean) are byte-identical to a regeneration;
#   3. build the generated gfx1250 goals and their proofs.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
step() { echo "-- $*"; }

step "cdna4 export unchanged (export_lean.py --arch cdna4 gen --check)"
python3 -I tools/isadiff/export_lean.py --arch cdna4 gen --check

step "regenerate the gfx1250 exported goals (export_lean.py --arch cdna5 gen --check)"
python3 -I tools/isadiff/export_lean.py --arch cdna5 gen --check

step "build the gfx1250 exported goals and their proofs"
lake build RjIsa.Logic.Export.Cdna5.Gen RjIsa.Logic.Export.Cdna5.Proofs
