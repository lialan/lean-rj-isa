#!/bin/bash
# SPDX-License-Identifier: MIT
# On-demand full gfx1250 (cdna5) O1 memory corpus check (on nod; not part of scripts/ci.sh):
#   1. build the gfx1250 memory recorder against the pinned rocjitsu build
#      (oracle/isarec/build_mem_cdna5.sh);
#   2. regenerate the full corpus into $ISAREC_MEM_CDNA5_RECORDS and require the committed
#      manifest (inventory/isa/cdna5/o1_mem_manifest.json) to match it: identity, shard digests
#      and counts.
# With --update, step 2 rewrites the committed manifest instead of comparing against it. There is
# no Lean replay for gfx1250 memory yet.
#
#   RJB                       the pinned rocjitsu Release build (read-only)
#   ISAREC_MEM_CDNA5_BUILD    recorder build directory (required): a private one, e.g.
#                             ~/rjisa-builds/<unit>-memrec5; the shared
#                             ~/rjisa-builds/isarec-mem-cdna5 is refused unless
#                             ISAREC_ALLOW_SHARED=1 (the integrator)
#   ISAREC_MEM_CDNA5_RECORDS  record directory (default oracle/isarec/records_mem_cdna5,
#                             gitignored)
#   JOBS                      parallel jobs (default: nproc)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${ISAREC_MEM_CDNA5_BUILD:?set ISAREC_MEM_CDNA5_BUILD to a private recorder build directory}"
: "${ISAREC_MEM_CDNA5_RECORDS:=oracle/isarec/records_mem_cdna5}"
: "${JOBS:=$(nproc)}"
export RJB ISAREC_MEM_CDNA5_BUILD
man=inventory/isa/cdna5/o1_mem_manifest.json
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }

step "build the gfx1250 memory recorder"
oracle/isarec/build_mem_cdna5.sh

if [ "${1:-}" = "--update" ]; then
  step "record the corpus and rewrite $man"
  python3 -I tools/isarec/gen_mem.py --arch cdna5 run --jobs "$JOBS" \
    --records "$ISAREC_MEM_CDNA5_RECORDS"
else
  step "record the corpus and compare with $man"
  python3 -I tools/isarec/gen_mem.py --arch cdna5 run --jobs "$JOBS" \
    --records "$ISAREC_MEM_CDNA5_RECORDS" --manifest "$tmp/manifest.json"
  python3 -I tools/isarec/gen_mem.py --arch cdna5 check --records "$ISAREC_MEM_CDNA5_RECORDS"
fi
echo "PASSED: isarec_mem_cdna5 full"
