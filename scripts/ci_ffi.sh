#!/bin/bash
# SPDX-License-Identifier: MIT
# FFI checks, run by scripts/ci.sh (on nod). No rocjitsu build; scripts/run_ffi_rocjitsu.sh is
# the full check (patched rocjitsu, Level A and shadow runs).
#   1. the generated tables (adapter table, Lean class and entry lists, C entry table) equal a
#      fresh generator run;
#   2. `lake build RjIsaFfi:shared` builds libRjIsaFfi.so, linked against libleanshared.so;
#   3. the contract tests (ffi/test/ffi_contract_test.cpp, g++-13, dlopen of the library):
#      start-up and table identity (the pilot classes covered), a Level A call, Level B: the
#      pilot v_mov_b32 handler served, "not covered" for another class, request checks,
#      malformed replies committing nothing, worker thread reuse and teardown, ABI and wire
#      version mismatches;
#   4. the same tests under each stub injection (RJISA_STUB_INJECT=265:copy|value|mask|gap|
#      malformed, and 551:wmask, the pilot's seeded wrong write mask),
#      and a malformed request from the C side being rejected rather than served.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
: "${CXX:=g++-13}"
out=.lake/build/ffi
mkdir -p "$out"
step() { echo "-- $*"; }

step "generated tables match their generators"
python3 -I tools/ffi/gen_adapter.py --check
python3 -I tools/ffi/gen_level_a.py lean --check

step "lake build RjIsaFfi:shared"
lake build RjIsaFfi:shared
lib=$(realpath .lake/build/lib/liblean_x2drj_x2disa_RjIsaFfi.so)
readelf -d "$lib" | grep -q 'NEEDED.*\[libleanshared.so\]' || { echo "$lib does not need libleanshared.so"; exit 1; }
RJ_LEAN_SHARED_LIB="$(lean --print-libdir)/libleanshared.so"
export RJ_LEAN_SHARED_LIB

step "contract tests: build"
"$CXX" -std=c++20 -O1 -g -Wall -Wextra -Werror -Iffi/include -Iffi/runtime \
  ffi/test/ffi_contract_test.cpp ffi/runtime/rjisa_runtime.cpp -ldl -pthread -o "$out/ffi_contract_test"

step "contract tests: stub"
"$out/ffi_contract_test" "$lib"
for mode in copy value mask gap malformed; do
  step "contract tests: RJISA_STUB_INJECT=265:$mode"
  RJISA_STUB_INJECT=265:$mode "$out/ffi_contract_test" "$lib"
done
step "contract tests: RJISA_STUB_INJECT=551:wmask"
RJISA_STUB_INJECT=551:wmask "$out/ffi_contract_test" "$lib"

step "contract tests: an unparsable RJISA_STUB_INJECT fails start-up"
if RJISA_STUB_INJECT=bogus "$out/ffi_contract_test" "$lib" > "$out/bad_inject.log" 2>&1; then
  echo "start-up succeeded with RJISA_STUB_INJECT=bogus"
  exit 1
fi
grep -q 'RJISA_STUB_INJECT' "$out/bad_inject.log" || { cat "$out/bad_inject.log"; exit 1; }

echo "PASSED: ffi"
