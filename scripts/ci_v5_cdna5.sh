#!/bin/bash
# SPDX-License-Identifier: MIT
# gfx1250 V5 and V6 checks (docs/v5.md, "V5 on gfx1250"), on nod. Reads only the tree:
#   1. build the gfx1250 V5 theorems (issue level, wave machine) and the cdna5 program logic;
#   2. cdna4 unchanged: tools/v6_report.py --arch cdna4 regenerates reports/v6.md byte for byte
#      (scripts/ci_v5.sh checks its verdicts and axioms);
#   3. tools/v6_report.py --arch cdna5 --check: each gfx1250 theorem's file has the theorem and
#      names its classes, every form has cdna5 O1 evidence, every theorem depends only on
#      propext, Classical.choice and Quot.sound, and reports/v6_cdna5.md has the recomputed
#      verdicts (pending while p8-ffi5's snapshot or a gfx1250 O2 replay is missing) and axioms.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }

step "build the gfx1250 V5 theorems"
lake build RjIsa.Logic.Cdna5.Wave RjIsa.Logic.Cdna5.MachineWave RjIsa.Logic.Cdna5.MachineLift \
  RjIsa.Logic.Examples.Cdna5.Pr247220 RjIsa.Logic.Examples.Cdna5.Machine

step "cdna4 V6 report unchanged (v6_report.py --arch cdna4, byte for byte)"
python3 -I tools/v6_report.py --arch cdna4 --out "$tmp/v6.md" > /dev/null
cmp "$tmp/v6.md" reports/v6.md

step "gfx1250 V6 report (v6_report.py --arch cdna5 --check)"
python3 -I tools/v6_report.py --arch cdna5 --check
