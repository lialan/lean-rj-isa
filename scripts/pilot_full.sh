#!/bin/bash
# SPDX-License-Identifier: MIT
# On-demand full pilot check (docs/pilot.md; on nod, not part of scripts/ci.sh):
#   1. scripts/isarec_full.sh: rebuild the recorder, regenerate the full O1 corpus, require the
#      committed manifest to match it, replay every record (the pilot classes included);
#   2. the corpus shards that hold the pilot classes, replayed again: tools/pilot/check_o1_pilot.py
#      on the results, the record count that needs the NaN allowance (`--no-nan-allowance`,
#      reported), and the seeded wrong write mask detected (`--seed-wrong-mask`);
#   3. the native pilot fixture re-run and checked against oracle/pilot/manifest.json
#      (scripts/pilot_native.sh).
# The pilot through rocjitsu (lean and shadow modes, the seeded mask in shadow mode) is part of
# scripts/run_ffi_rocjitsu.sh.
#
#   RJ, RJB          pinned rocjitsu source and Release build (read-only)
#   ISAREC_RECORDS   record directory (default oracle/isarec/records, gitignored)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:?set RJ to the pinned rocjitsu source}"
: "${RJB:?set RJB to the pinned rocjitsu build}"
: "${ISAREC_RECORDS:=oracle/isarec/records}"
export RJ RJB ISAREC_RECORDS PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
man=inventory/isa/cdna4/o1_manifest.json
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "== $*"; }
o1() { .lake/build/bin/isatest_o1 --partial --manifest $man --comparator oracle/isarec/comparator.json "$@"; }

step "full O1 corpus (scripts/isarec_full.sh)"
scripts/isarec_full.sh

step "pilot classes in the full corpus"
for s in SOP2-00 VOP1-00 VOP2-00 VOP3-02; do
  gzip -dc "$ISAREC_RECORDS/$s.jsonl.gz" > "$tmp/$s.jsonl"
done
o1 --results "$tmp/results.json" "$tmp"/*.jsonl > "$tmp/o1.log" || { cat "$tmp/o1.log"; exit 1; }
python3 -I tools/pilot/check_o1_pilot.py "$tmp/results.json"
o1 --no-nan-allowance --results "$tmp/exact.json" "$tmp"/*.jsonl > "$tmp/exact.log" || true
python3 -I -c 'import json,sys; r=json.load(open(sys.argv[1])); print("records that need the NaN allowance:", r["failures"])' "$tmp/exact.json"
o1 --seed-wrong-mask "$tmp"/*.jsonl > "$tmp/seed.log" || { tail -5 "$tmp/seed.log"; exit 1; }
tail -1 "$tmp/seed.log"

step "native pilot fixture (scripts/pilot_native.sh)"
scripts/pilot_native.sh

echo "PASSED: pilot full"
