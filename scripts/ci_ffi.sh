#!/bin/bash
# SPDX-License-Identifier: MIT
# FFI checks, run by scripts/ci.sh (on nod). No rocjitsu build; scripts/run_ffi_rocjitsu.sh is
# the full check (patched rocjitsu, Level A and lean/shadow runs).
#   1. the generated tables (adapter table, Lean class and entry lists, C entry table, the probe
#      table of the contract tests) equal a fresh generator run, and the memory request schema of
#      rjisa_wire.hpp equals RjIsaTest/O1/MemCompare.lean;
#   2. `lake build RjIsaFfi:shared RjIsaFfiTest:shared` builds the production library and the
#      test library, both linked against libleanshared.so; the production library has no
#      injection path (no RJISA_STUB_INJECT string, no injection or test symbol);
#   3. the contract tests (ffi/test/ffi_contract_test.cpp, g++-13, dlopen of the library) on the
#      production library: start-up and table identity, a Level A call, Level B (the pilot
#      handlers served, every uncovered class "not covered" for a corpus encoding of it, request
#      checks incl. wire version 1 requests, PC/causes/NaN allowances of a production body,
#      allowed-set semantics, malformed and wire version 1 replies committing nothing, worker
#      threads), also with RJISA_STUB_INJECT set (it must change nothing);
#   4. the same tests on the test library, plain and under each injection
#      (RJISA_STUB_INJECT=265:copy|value|mask|pc|causes|nanflip|event|ub|gap|malformed,
#      551:wmask), and
#      an unparsable RJISA_STUB_INJECT failing the test library's start-up.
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
python3 -I tools/ffi/gen_probe_table.py --check
python3 -I tools/ffi/check_mem_schema.py

step "lake build RjIsaFfi:shared RjIsaFfiTest:shared"
lake build RjIsaFfi:shared RjIsaFfiTest:shared
lib=$(realpath .lake/build/lib/liblean_x2drj_x2disa_RjIsaFfi.so)
tlib=$(realpath .lake/build/lib/liblean_x2drj_x2disa_RjIsaFfiTest.so)
for l in "$lib" "$tlib"; do
  readelf -d "$l" | grep -q 'NEEDED.*\[libleanshared.so\]' || { echo "$l does not need libleanshared.so"; exit 1; }
done
RJ_LEAN_SHARED_LIB="$(lean --print-libdir)/libleanshared.so"
export RJ_LEAN_SHARED_LIB

step "the production library has no injection path"
# (whole-file dumps first: `strings | grep -q` under pipefail fails on SIGPIPE)
strings "$lib" > "$out/prod.strings"
nm "$lib" > "$out/prod.nm"
strings "$tlib" > "$out/test.strings"
nm -D "$tlib" > "$out/test.nm"
if grep -c RJISA_STUB_INJECT "$out/prod.strings"; then
  echo "$lib contains the string RJISA_STUB_INJECT"
  exit 1
fi
if grep -Ei 'stubInject|RjIsaFfiTest|rjisa_lean_test_' "$out/prod.nm"; then
  echo "$lib contains injection or test-library symbols"
  exit 1
fi
grep -q RJISA_STUB_INJECT "$out/test.strings" || { echo "$tlib lacks the injection hook"; exit 1; }
grep -q ' rjisa_lean_test_exec_cdna4$' "$out/test.nm" || { echo "$tlib lacks its exec export"; exit 1; }
echo "$(basename "$lib"): no RJISA_STUB_INJECT string, $(grep -c . "$out/prod.nm") symbols, none of the test library"

step "contract tests: build"
"$CXX" -std=c++20 -O1 -g -Wall -Wextra -Werror -Iffi/include -Iffi/runtime \
  ffi/test/ffi_contract_test.cpp ffi/runtime/rjisa_runtime.cpp -ldl -pthread -o "$out/ffi_contract_test"

step "contract tests: production library"
"$out/ffi_contract_test" "$lib"
for inject in 265:value 551:wmask bogus; do
  step "contract tests: production library, RJISA_STUB_INJECT=$inject (ignored)"
  RJISA_STUB_INJECT=$inject "$out/ffi_contract_test" "$lib"
done

step "contract tests: test library"
"$out/ffi_contract_test" --test-lib "$tlib"
for mode in copy value mask pc causes nanflip event ub gap malformed; do
  step "contract tests: test library, RJISA_STUB_INJECT=265:$mode"
  RJISA_STUB_INJECT=265:$mode "$out/ffi_contract_test" --test-lib "$tlib"
done
step "contract tests: test library, RJISA_STUB_INJECT=551:wmask"
RJISA_STUB_INJECT=551:wmask "$out/ffi_contract_test" --test-lib "$tlib"

step "contract tests: an unparsable RJISA_STUB_INJECT fails the test library's start-up"
if RJISA_STUB_INJECT=bogus "$out/ffi_contract_test" --test-lib "$tlib" > "$out/bad_inject.log" 2>&1; then
  echo "start-up succeeded with RJISA_STUB_INJECT=bogus"
  exit 1
fi
grep -q 'RJISA_STUB_INJECT' "$out/bad_inject.log" || { cat "$out/bad_inject.log"; exit 1; }

echo "PASSED: ffi"
