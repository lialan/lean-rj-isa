#!/bin/bash
# SPDX-License-Identifier: MIT
# rj_isa_diff export checks (docs/logic.md, "rj_isa_diff export"), on nod. Reads only the tree:
#   1. tools/isadiff/export_lean.py gen --check: the fixtures under oracle/isadiff have their
#      manifest hashes, every listed refusal is still refused for its reason, and the generated
#      modules (RjIsa/Logic/Export/Gen/*.lean, the Gen.lean index, the export block of
#      RjIsa.lean) are byte-identical to a regeneration;
#   2. build the generated goals and the proofs of the ones with a hand-stated V5 theorem.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
step() { echo "-- $*"; }

step "regenerate the exported goals (export_lean.py gen --check)"
python3 -I tools/isadiff/export_lean.py gen --check

step "build the exported goals and their proofs"
lake build RjIsa.Logic.Export.Gen RjIsa.Logic.Export.Proofs
