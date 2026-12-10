#!/bin/bash
# SPDX-License-Identifier: MIT
# The full cdna5 FFI check and campaign on nod (docs/ffi.md "Level B, gfx1250 (wire version 5)",
# docs/campaign5.md). scripts/run_ffi_rocjitsu.sh stays the cdna4 check.
#   1. scripts/ci_ffi5.sh: generators (cdna4 byte for byte), library, cdna5 contract test;
#   2. ffi/build_rocjitsu.sh: the patched rocjitsu (patches 0001 and 0002) with the gtests, the
#      fuzz harness and the rocjitsu CLI, then the gfx1250 semantic corpus programs
#      (both skipped with RJISA_FFI_SKIP_BUILD=1);
#   3. the class kinds the summary classifies unserved classes with (tools/ffi/cdna5_kinds.lean);
#   4. per suite: prepare, run shadow, native and lean, verdicts;
#   5. inventory/isa/cdna5/campaign5.json and inventory/isa/cdna5/v6_shadow.json; the exit status
#      is the summary's "done when" gate.
# Environment: RJISA_ROCM_FFI5 (rocm-systems worktree at the pin, default ~/rjisa-rocm-p8-ffi5),
# RJISA_CAMPAIGN5_BUILD, RJISA_CAMPAIGN5_OUT, RJISA_CAMPAIGN5_ROCM (tools/ffi/campaign5.py),
# RJISA_CAMPAIGN5_SUITES (default "gtest simd fuzz semantics"), RJISA_JOBS (default 6).
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
export RJ
rocm=${RJISA_ROCM_FFI5:-$HOME/rjisa-rocm-p8-ffi5}
export RJISA_CAMPAIGN5_BUILD=${RJISA_CAMPAIGN5_BUILD:-$HOME/rjisa-builds/p8-ffi5-rocjitsu}
export RJISA_CAMPAIGN5_OUT=${RJISA_CAMPAIGN5_OUT:-$HOME/rjisa-builds/p8-ffi5-campaign}
jobs=${RJISA_JOBS:-6}
suites=${RJISA_CAMPAIGN5_SUITES:-gtest simd fuzz semantics}
step() { echo "-- $*"; }

step "ci_ffi5"
scripts/ci_ffi5.sh

if [ "${RJISA_FFI_SKIP_BUILD:-0}" != 1 ]; then
  step "rocjitsu with the cdna5 adapter: $RJISA_CAMPAIGN5_BUILD"
  RJISA_JOBS=$jobs ffi/build_rocjitsu.sh "$rocm" "$RJISA_CAMPAIGN5_BUILD" rocjitsu_tests \
    rj_execution_fuzz rocjitsu_bin librocjitsu.so \
    lib/rocjitsu/src/rocjitsu/hooks/librocjitsu_hooks.so tests/libhost_drm_preload.so \
    tools/rocjitsu-memory
  step "gfx1250 semantic corpus programs"
  python3 -I tools/ffi/campaign5.py build-semantics --jobs "$jobs"
fi

mkdir -p "$RJISA_CAMPAIGN5_OUT"
step "class kinds"
lake env lean tools/ffi/cdna5_kinds.lean > "$RJISA_CAMPAIGN5_OUT/kinds.txt"

for s in $suites; do
  step "suite $s"
  python3 -I tools/ffi/campaign5.py prepare "$s"
  for m in shadow native lean; do
    python3 -I tools/ffi/campaign5.py run "$s" --mode "$m" --jobs "$jobs"
  done
  python3 -I tools/ffi/campaign5.py verdicts "$s"
done

step "summary and v6"
python3 -I tools/ffi/campaign5.py v6
python3 -I tools/ffi/campaign5.py summary --gate
echo "PASSED: run_ffi_rocjitsu5"
