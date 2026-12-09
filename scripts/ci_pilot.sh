#!/bin/bash
# SPDX-License-Identifier: MIT
# Pilot checks (docs/pilot.md), run by scripts/ci.sh (on nod). Fast: no recorder, no rocjitsu
# launch (scripts/pilot_full.sh is the on-demand full-corpus check, scripts/run_ffi_rocjitsu.sh
# the end-to-end one).
#   1. isatest_o1 replays the committed O1 fixture shards that hold the pilot classes (127
#      s_add_u32, 265 v_mov_b32 VOP1, 551 v_add_f32 VOP2, 805 v_add_f32 VOP3; every record of
#      these classes is a fixture): no failure, every class passes at the callback and the issue
#      boundary in semantics modes 0, 1, 2, 3 and 7, and the only gaps are the DPP/SDWA modifier
#      paths of 265 and 551;
#   2. the seeded wrong write mask (`isatest_o1 --seed-wrong-mask`) is detected on those shards
#      and on the preserved records oracle/pilot/o1/VOP2-00.jsonl;
#   3. the preserved shadow mismatch record of the same seed through rocjitsu
#      (oracle/pilot/ffi/shadow_wmask.jsonl, RJISA_STUB_INJECT=551:wmask) replays bit for bit
#      through the FFI test library libRjIsaFfiTest.so (ffi_contract_test --test-lib --replay).
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
: "${CXX:=g++-13}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fix=oracle/isarec/fixtures
shards="SOP2-00 VOP1-00 VOP2-00 VOP3-02"
o1() { .lake/build/bin/isatest_o1 --partial --manifest $fix/manifest.json \
  --comparator oracle/isarec/comparator.json "$@"; }

step "O1 replay of the pilot classes (isatest_o1)"
lake build isatest_o1
for s in $shards; do gzip -dc "$fix/$s.jsonl.gz" > "$tmp/$s.jsonl"; done
o1 --results "$tmp/results.json" "$tmp"/*.jsonl > "$tmp/o1.log" || { cat "$tmp/o1.log"; exit 1; }
grep -E '^isatest_o1:|^  (form|gap) (127|265|551|805)' "$tmp/o1.log"
python3 -I tools/pilot/check_o1_pilot.py "$tmp/results.json"

step "O1 detects the seeded wrong write mask (fixture shards)"
o1 --seed-wrong-mask "$tmp"/*.jsonl > "$tmp/seed.log" || { tail -5 "$tmp/seed.log"; exit 1; }
tail -1 "$tmp/seed.log"

step "O1 detects the seeded wrong write mask (preserved records oracle/pilot/o1)"
o1 --subset --seed-wrong-mask oracle/pilot/o1/VOP2-00.jsonl > "$tmp/seed1.log" ||
  { tail -5 "$tmp/seed1.log"; exit 1; }
tail -1 "$tmp/seed1.log"
o1 --subset oracle/pilot/o1/VOP2-00.jsonl > "$tmp/seed0.log" || { cat "$tmp/seed0.log"; exit 1; }

step "the preserved shadow mismatch record replays through libRjIsaFfiTest.so"
lake build RjIsaFfiTest:shared
tlib=$(realpath .lake/build/lib/liblean_x2drj_x2disa_RjIsaFfiTest.so)
"$CXX" -std=c++20 -O1 -Wall -Wextra -Werror -Iffi/include -Iffi/runtime \
  ffi/test/ffi_contract_test.cpp ffi/runtime/rjisa_runtime.cpp -ldl -pthread -o "$tmp/ffi_contract_test"
RJ_LEAN_SHARED_LIB="$(lean --print-libdir)/libleanshared.so" RJISA_STUB_INJECT=551:wmask \
  "$tmp/ffi_contract_test" --test-lib "$tlib" --replay oracle/pilot/ffi/shadow_wmask.jsonl | tail -1

echo "PASSED: pilot"
