#!/bin/bash
# SPDX-License-Identifier: MIT
# cdna5 (gfx1250) Lean O1 replay checks (isatest_o1_cdna5, tools/o1_cdna5/o1.py), on nod; run by
# scripts/ci.sh. The full-corpus replay is on demand (scripts/o1_cdna5_full.sh).
#   1. the fixtures (oracle/isarec/fixtures/cdna5) match their manifest and every record replays:
#      identity, Lean decode (class, size, disassembly, every sequence instruction), record ->
#      Lean state -> record round trip, comparison at its boundary (callback, issue, sequence);
#      0 failures, a class without a form is a gap; the merged results pass check-results;
#   2. the preserved skeleton subset (oracle/o1_cdna5/preserved: records of the full corpus,
#      identity-checked against inventory/isa/cdna5/o1_manifest.json) replays with 0 failures
#      and every skeleton class has a passing record;
#   3. the comparator detects seeded faults on the preserved subset: a wrong write mask
#      (v_mov_b32 ignoring EXEC) and a dropped s_set_vgpr_msb hazard latch, and nothing else
#      fails;
#   4. the replay refuses a record of another corpus identity;
#   5. the memory fixtures (oracle/isarec/fixtures/cdna5/mem) replay with isatest_o1_mem_cdna5:
#      identity, decode, register and memory round trips, the callback, issue, deferred and
#      tensor verdicts (a class without a form is a gap; a verdict whose model has not landed
#      is not-started, e.g. the tensor issue verdict until p8-mem2), 0 failures, check-results;
#   6. the cdna5 evidence files are well formed (tools/o1_cdna5/o1.py check-evidence).
#   7. o1.py's corpus resolution and recording guard (tools/o1_cdna5/test_corpus_paths.py):
#      no implicit recording, never into the shared recorder build.
#
#   RJB   the pinned rocjitsu Release build (read-only)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
export RJB PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
o1() { python3 -I tools/o1_cdna5/o1.py "$@"; }
skeleton=0,137,142,186,187,189,292,597

step "build isatest_o1_cdna5, isatest_o1_mem_cdna5"
lake build isatest_o1_cdna5 isatest_o1_mem_cdna5

step "cdna5 O1 fixture replay"
o1 run --corpus fixtures --no-build --out "$tmp/fixtures" > "$tmp/fixtures.log" ||
  { cat "$tmp/fixtures.log"; exit 1; }
grep "^replayed\|^records" "$tmp/fixtures.log"

step "cdna5 O1 preserved skeleton subset"
o1 run --corpus preserved --no-build --out "$tmp/preserved" --expect-pass $skeleton \
  > "$tmp/preserved.log" || { cat "$tmp/preserved.log"; exit 1; }
grep "^replayed\|^records" "$tmp/preserved.log"

for seed in wrong-mask no-hazard-drop; do
  step "cdna5 O1 seeded fault $seed is detected"
  o1 run --corpus preserved --no-build --no-check --out "$tmp/seed-$seed" --seed $seed \
    > "$tmp/seed-$seed.log" || { cat "$tmp/seed-$seed.log"; exit 1; }
  grep "^seed" "$tmp/seed-$seed.log"
done

step "cdna5 O1 replay refuses a record of another corpus identity"
fix=oracle/isarec/fixtures/cdna5
gzip -dc $fix/SOPP-00.jsonl.gz > "$tmp/SOPP-00.jsonl"
sed -i '1s/"corpus":"[0-9a-f]*"/"corpus":"00000000000000000000000000000000"/' "$tmp/SOPP-00.jsonl"
if .lake/build/bin/isatest_o1_cdna5 --manifest $fix/manifest.json \
    --comparator oracle/isarec/comparator_cdna5.json --partial "$tmp/SOPP-00.jsonl" \
    > "$tmp/bad.log"; then
  echo "isatest_o1_cdna5 accepted a record of another corpus identity"
  exit 1
fi
grep -q "corpus identity" "$tmp/bad.log"

step "cdna5 O1 memory fixture replay"
o1 run --corpus mem-fixtures --no-build --out "$tmp/mem-fixtures" > "$tmp/mem-fixtures.log" ||
  { cat "$tmp/mem-fixtures.log"; exit 1; }
grep "^replayed\|^records" "$tmp/mem-fixtures.log"

step "cdna5 evidence files"
o1 check-evidence

step "o1.py corpus resolution and recording guard"
python3 -I tools/o1_cdna5/test_corpus_paths.py 2>&1 | tail -1

echo "PASSED: o1_cdna5"
