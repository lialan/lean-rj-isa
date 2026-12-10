#!/bin/bash
# SPDX-License-Identifier: MIT
# The full gfx1250 (cdna5) O2 region oracle, on nod: build the recorder
# (oracle/region/build_rec_cdna5.sh), record every case of tools/region/gen_cdna5_regions.py with
# every seed into oracle/region/records/cdna5 (manifest inventory/isa/cdna5/o2_manifest.json),
# check the records against the manifest, cross-check them against rj_region_run
# (inventory/isa/cdna5/o2_crosscheck.json: 0 mismatches, 0 policy failures) and write the native
# witnesses and family coverage (inventory/isa/cdna5/o2_witnesses.json).
#   --fixtures   also re-record the committed fixtures (inventory/isa/cdna5/o2_fixtures) and
#                cross-check them (o2_crosscheck_fixtures.json)
#   --assemble   re-assemble the regions first (llvm-mc -mcpu=gfx1250; o2_regions.json)
#
#   RJB            the pinned rocjitsu Release build (read-only)
#   O2REC5_BUILD   recorder build directory (default ~/rjisa-builds/o2rec-cdna5)
#   RJ_REGION_RUN  rj_region_run (default ~/rjisa-builds/region/tools/kernel_equiv/rj_region_run)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${O2REC5_BUILD:=$HOME/rjisa-builds/o2rec-cdna5}"
export RJB O2REC5_BUILD PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
gen() { python3 -I tools/region/gen.py --arch cdna5 "$@"; }
fixtures=0
for a in "$@"; do
  case "$a" in
    --fixtures) fixtures=1 ;;
    --assemble) gen assemble ;;
    *) echo "usage: $0 [--fixtures] [--assemble]"; exit 2 ;;
  esac
done
step() { echo "-- $*"; }

step "build the cdna5 region recorder"
oracle/region/build_rec_cdna5.sh -j 6

step "record the full cdna5 O2 corpus"
gen run 2> >(grep -v "^\[rj warn\]" >&2 || true)
gen check
step "cross-check the full cdna5 O2 corpus (rj_region_run)"
gen crosscheck
step "native witnesses and family coverage"
gen witnesses > /dev/null

if [ $fixtures = 1 ]; then
  step "record and cross-check the cdna5 O2 fixtures"
  gen run --fixtures 2> >(grep -v "^\[rj warn\]" >&2 || true)
  gen check --fixtures
  gen crosscheck --fixtures
fi

echo "PASSED: o2_full_cdna5"
