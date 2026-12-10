#!/bin/bash
# SPDX-License-Identifier: MIT
# cdna5 FFI checks (docs/ffi.md, "Wire version 5"), on nod. No rocjitsu build;
# scripts/run_ffi_rocjitsu5.sh is the full check (patched rocjitsu and the docs/campaign5.md
# campaign). scripts/ci_ffi.sh stays the cdna4 check.
#   1. the cdna4 generator outputs equal a fresh `tools/ffi/gen_adapter.py` run byte for byte
#      (the generator gained --arch cdna5), and so do the cdna5 ones (--arch cdna5);
#   2. `lake build RjIsaFfi:shared` builds the production library with the cdna5 exports
#      (rjisa_ffi_cdna5_table, rjisa_ffi_cdna5_coverage, rjisa_lean_exec_cdna5);
#   3. the cdna5 contract test (ffi/test/ffi5_contract_test.cpp, g++-13, dlopen of the library):
#      start-up, table identity and coverage, wire version 5 probes, the sixteen VGPR-MSB bank
#      pairs of a served v_mov_b32, wave32 EXEC with a non-zero upper half, gfx1251, batch keys
#      up to 1023, every request rejection, and the cdna4 entry unchanged (a v4 request served,
#      a v5 request rejected).
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
: "${CXX:=g++-13}"
out=.lake/build/ffi
mkdir -p "$out"
step() { echo "-- $*"; }

step "generated tables match their generators (cdna4 byte for byte, cdna5)"
python3 -I tools/ffi/gen_adapter.py --check
python3 -I tools/ffi/gen_adapter.py --arch cdna5 --check

step "lake build RjIsaFfi:shared"
lake build RjIsaFfi:shared
lib=$(realpath .lake/build/lib/liblean_x2drj_x2disa_RjIsaFfi.so)
nm -D "$lib" > "$out/prod5.nm"
for sym in rjisa_ffi_cdna5_table rjisa_ffi_cdna5_coverage rjisa_lean_exec_cdna5 rjisa_lean_exec_cdna4; do
  grep -q " T $sym\$" "$out/prod5.nm" || { echo "$lib lacks $sym"; exit 1; }
done
RJ_LEAN_SHARED_LIB="$(lean --print-libdir)/libleanshared.so"
export RJ_LEAN_SHARED_LIB

step "cdna5 contract test: build"
"$CXX" -std=c++20 -O1 -g -Wall -Wextra -Werror -Iffi/include -Iffi/runtime \
  ffi/test/ffi5_contract_test.cpp ffi/runtime/rjisa_runtime.cpp -ldl -pthread \
  -o "$out/ffi5_contract_test"

step "cdna5 contract test: production library"
"$out/ffi5_contract_test" "$lib" | tee "$out/ffi5_contract.log" | tail -2
grep -q '^PASS: .* 0 failed$' "$out/ffi5_contract.log"

echo "PASSED: ffi5"
