#!/bin/bash
# SPDX-License-Identifier: MIT
# The full gfx1250 (cdna5) O2 region oracle, on nod: build the recorder
# (oracle/region/build_rec_cdna5.sh), record every case of tools/region/gen_cdna5_regions.py with
# every seed into oracle/region/records/cdna5 (manifest inventory/isa/cdna5/o2_manifest.json),
# check the records against the manifest, cross-check them against rj_region_run
# (inventory/isa/cdna5/o2_crosscheck.json: 0 mismatches, 0 policy failures), write the native
# witnesses and family coverage (inventory/isa/cdna5/o2_witnesses.json) and replay every record
# on the gfx1250 machine (isatest_o2 --arch cdna5; gen.py --arch cdna5 check-results: no record
# fails, every record is a pass, a decided gap or pending).
#   --fixtures   also re-record the committed fixtures (inventory/isa/cdna5/o2_fixtures) and
#                cross-check them (o2_crosscheck_fixtures.json)
#   --assemble   re-assemble the regions first (llvm-mc -mcpu=gfx1250; o2_regions.json)
#
#   RJB            the pinned rocjitsu Release build (read-only)
#   O2REC5_BUILD   recorder build directory (default ~/rjisa-builds/o2rec-cdna5, the shared
#                  build, which is refused unless O2REC_ALLOW_SHARED=1: the integrator; P171)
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
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

replay() { # replay SET_FLAG RECORD_DIR MANIFEST
  rm -f "$tmp"/*.jsonl
  for f in "$2"/*.jsonl.gz; do
    gzip -dc "$f" > "$tmp/$(basename "$f" .gz)"
  done
  .lake/build/bin/isatest_o2 --arch cdna5 --manifest "$3" --results "$tmp/results.json" \
    "$tmp"/*.jsonl
  gen check-results "$tmp/results.json" $1
}

step "build the cdna5 region recorder and isatest_o2"
lake build isatest_o2 > /dev/null
oracle/region/build_rec_cdna5.sh -j 6

step "record the full cdna5 O2 corpus"
gen run 2> >(grep -v "^\[rj warn\]" >&2 || true)
gen check
step "cross-check the full cdna5 O2 corpus (rj_region_run)"
gen crosscheck
step "native witnesses and family coverage"
gen witnesses > /dev/null
step "replay the full cdna5 O2 corpus (isatest_o2 --arch cdna5)"
replay "" oracle/region/records/cdna5 inventory/isa/cdna5/o2_manifest.json

if [ $fixtures = 1 ]; then
  step "record, cross-check and replay the cdna5 O2 fixtures"
  gen run --fixtures 2> >(grep -v "^\[rj warn\]" >&2 || true)
  gen check --fixtures
  gen crosscheck --fixtures
  replay --fixtures inventory/isa/cdna5/o2_fixtures inventory/isa/cdna5/o2_fixtures/manifest.json
fi

echo "PASSED: o2_full_cdna5"
