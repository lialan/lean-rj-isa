#!/bin/bash
# SPDX-License-Identifier: MIT
# On-demand full cdna5 (gfx1250) Lean O1 replay (on nod; not part of scripts/ci.sh):
#   1. ALU: every record of the full O1 corpus (tools/o1_cdna5/o1.py run --corpus full; the
#      corpus is checked against inventory/isa/cdna5/o1_manifest.json and recorded when it
#      differs): 0 failures, every record decodes and round-trips, check-results passes;
#      per-family verdict roll-up;
#   2. the comparator's seeded faults on the full ALU corpus are detected;
#   3. memory: every record of the full O1 memory corpus (o1.py run --corpus mem, against
#      inventory/isa/cdna5/o1_mem_manifest.json): 0 failures.
# Family evidence is written by `o1.py family FAMILY --evidence` (scripts/evidence_refresh.sh).
#
#   O1_CDNA5_OUT   work directory (default build/o1_cdna5/full; results.json per step)
#   JOBS           parallel replays (default 8)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${O1_CDNA5_OUT:=build/o1_cdna5/full}"
: "${JOBS:=8}"
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
step() { echo "-- $*"; }
o1() { python3 -I tools/o1_cdna5/o1.py "$@"; }

step "build"
lake build isatest_o1_cdna5 isatest_o1_mem_cdna5

step "full ALU corpus"
o1 run --corpus full --no-build --jobs "$JOBS" --out "$O1_CDNA5_OUT/alu"

for seed in wrong-mask no-hazard-drop; do
  step "seeded fault $seed on the full ALU corpus"
  o1 run --corpus full --no-build --no-check --jobs "$JOBS" --out "$O1_CDNA5_OUT/seed-$seed" \
    --seed $seed | grep "^seed"
done

step "full memory corpus"
o1 run --corpus mem --no-build --jobs "$JOBS" --out "$O1_CDNA5_OUT/mem"

echo "PASSED: o1_cdna5 full"
