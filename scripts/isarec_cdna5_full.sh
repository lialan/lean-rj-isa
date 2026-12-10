#!/bin/bash
# SPDX-License-Identifier: MIT
# On-demand full cdna5 (gfx1250) O1 corpus check (on nod; not part of scripts/ci.sh):
#   1. build the recorder against the pinned rocjitsu build (oracle/isarec/build_cdna5.sh);
#   2. regenerate the full corpus into $ISAREC_CDNA5_RECORDS and require the committed manifest
#      (inventory/isa/cdna5/o1_manifest.json) to match it: identity, shard digests and counts;
#   3. validate every record structurally.
# With --update, step 2 rewrites the committed manifest instead of comparing against it.
#
#   RJB                   the pinned rocjitsu Release build (read-only)
#   ISAREC_CDNA5_BUILD    recorder build directory (required): a private one, e.g.
#                         ~/rjisa-builds/<unit>-isarec5; the shared ~/rjisa-builds/isarec-cdna5
#                         is refused unless ISAREC_ALLOW_SHARED=1 (the integrator)
#   ISAREC_CDNA5_RECORDS  record directory (default oracle/isarec/records_cdna5, gitignored)
#   JOBS                  parallel jobs (default: nproc)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${ISAREC_CDNA5_BUILD:?set ISAREC_CDNA5_BUILD to a private recorder build directory}"
: "${ISAREC_CDNA5_RECORDS:=oracle/isarec/records_cdna5}"
: "${JOBS:=$(nproc)}"
export RJB ISAREC_CDNA5_BUILD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
gen() { python3 -I tools/isarec/gen.py --arch cdna5 "$@"; }

step "build the recorder"
oracle/isarec/build_cdna5.sh

if [ "${1:-}" = "--update" ]; then
  step "record the corpus and rewrite inventory/isa/cdna5/o1_manifest.json"
  gen run --jobs "$JOBS" --records "$ISAREC_CDNA5_RECORDS"
else
  step "record the corpus and compare with inventory/isa/cdna5/o1_manifest.json"
  gen run --jobs "$JOBS" --records "$ISAREC_CDNA5_RECORDS" --manifest "$tmp/manifest.json"
  gen check --records "$ISAREC_CDNA5_RECORDS"
fi

step "validate every record"
gen validate --records "$ISAREC_CDNA5_RECORDS"
echo "PASSED: isarec cdna5 full"
