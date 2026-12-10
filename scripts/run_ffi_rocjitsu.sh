#!/bin/bash
# SPDX-License-Identifier: MIT
# Full FFI check (docs/ffi.md, "Running"), on nod. Not part of scripts/ci.sh: it builds rocjitsu.
#
#   1. scripts/ci_ffi.sh (libRjIsaFfi.so, libRjIsaFfiTest.so and the contract tests);
#   2. Level A: the baseline harness linked against the pinned build with every referenced
#      rj_arith entry wrapped; the gfx950 baseline launch at the CPU baseline tier must equal the
#      native baseline manifest bit for bit with the library loaded (and without it), with
#      substituted calls;
#   3. the pinned rocjitsu patched with ffi/patches (ffi/build_rocjitsu.sh) and the harness linked
#      against it; with the production library the baseline launch must equal the manifest with
#      RJ_EXECUTION_BACKEND unset, native, lean and shadow (no model gap, no fallback for an
#      effect, no allowance, no mismatch; memory requests served and compared), and with the
#      config key; the resident-page store/load kernel (tools/ffi/mem_pair.py): lean and shadow
#      equal to native, each pilot memory class served with its request and compared; the
#      events/HWREG kernel, the DPP/SDWA kernel with the docs/v5.md windows and the VGPR indexing
#      kernel (tools/ffi/ffi_kernels.py): lean and shadow equal to native, each event class served
#      with its events and compared, the HWREG classes and every DPP/SDWA modifier path served and
#      compared, every docs/v5.md class compared, v_mov_b32 with indexed sources and destinations
#      served and compared, no model gap, no mismatch;
#   4. the pilot fixture (oracle/pilot, docs/pilot.md) natively, in lean mode and in shadow mode:
#      equal to oracle/pilot/manifest.json, each pilot class served and compared exactly as often
#      as the manifest's dynamic count, no fallback, no mismatch; and in loose arithmetic
#      semantics (no manifest): lean and shadow against a native loose run, bit identical unless
#      lean mode applied a NaN allowance (then only NaN output words may differ);
#   5. with the test library (libRjIsaFfiTest.so, RJISA_STUB_INJECT): Lean serves v_mov_b32 by
#      copy; a model gap falls back; shadow mode detects and logs wrong values, wrong lane masks,
#      unexpected pending ALU causes and the pilot's seeded wrong write mask (each log replayed by
#      ffi_contract_test --test-lib --replay); PC writes of the instruction's own PC change
#      nothing; an injected event (a sleep count) is a shadow mismatch; an injected Lean
#      diagnostic is applied in lean mode and, in shadow mode, counted and logged as a
#      diagnostic difference, not a mismatch; NaN payload changes inside their allowances are
#      counted as allowed differences, not mismatches; a malformed reply is fatal in lean mode;
#      every production reply of the baseline (lean and shadow), the pilot fixture (shadow), the
#      store/load pair and the kernels equals the reference reply byte for byte
#      (RJISA_BATCH_CHECK=1, RjIsaFfi.BatchSpec); a library of wire version 3 is fatal
#      (RJISA_STUB_WIRE_VERSION=3);
#   6. lean and shadow without a library are fatal; timings.
# Every Level B report prints served, fallbacks by reason (batch misses per class among the model
# gaps), compared, allowed and mismatched.
#
#   RJ, RJB             pinned rocjitsu source and Release build (read-only)
#   RJISA_ROCM_FFI      rocm-systems checkout for the patched build (default ~/rjisa-rocm-ffi;
#                       created at the pin when missing)
#   RJISA_FFI_BUILD     patched build directory (default ~/rjisa-builds/ffi)
#   RJISA_FFI_OUT       harnesses, run outputs and reports (default ~/rjisa-builds/ffi-runs)
#   RJISA_FFI_SKIP_BUILD=1  reuse the patched build as it is
#   RJISA_FFI_REPEAT    runs per timed launch (default 5)
set -euo pipefail
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$ROOT"
: "${RJ:?set RJ to the pinned rocjitsu source}"
: "${RJB:?set RJB to the pinned rocjitsu build}"
export RJ RJB PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
SRC=${RJISA_ROCM_FFI:-$HOME/rjisa-rocm-ffi}
BUILD=${RJISA_FFI_BUILD:-$HOME/rjisa-builds/ffi}
OUT=${RJISA_FFI_OUT:-$HOME/rjisa-builds/ffi-runs}
REPEAT=${RJISA_FFI_REPEAT:-5}
HARNESS_SRC=oracle/baseline/harness/native_launch.cpp
step() { echo "== $*"; }
check() { python3 -I tools/ffi/check_ffi_launch.py --out "$OUT/runs/$1" --label "$1" --json "$OUT/runs/$1.json" "${@:2}"; }
report() { python3 -I tools/ffi/check_ffi_report.py "$@"; }
mkdir -p "$OUT/runs"

step "libRjIsaFfi.so, libRjIsaFfiTest.so and contract tests"
scripts/ci_ffi.sh
LIB=$(realpath .lake/build/lib/liblean_x2drj_x2disa_RjIsaFfi.so)
TLIB=$(realpath .lake/build/lib/liblean_x2drj_x2disa_RjIsaFfiTest.so)
LEANSHARED="$(lean --print-libdir)/libleanshared.so"
TEST=.lake/build/ffi/ffi_contract_test
lean_env=(--env "RJ_LEAN_BACKEND_LIB=$LIB" --env "RJ_LEAN_SHARED_LIB=$LEANSHARED")
test_env=(--env "RJ_LEAN_BACKEND_LIB=$TLIB" --env "RJ_LEAN_SHARED_LIB=$LEANSHARED")
replay() { RJ_LEAN_SHARED_LIB=$LEANSHARED RJISA_STUB_INJECT=$1 "$TEST" --test-lib "$TLIB" --replay "$2" | tail -1; }

step "Level A: harness with every referenced rj_arith entry wrapped (pinned build)"
python3 -I tools/ffi/build_ffi_harness.py --rjb "$RJB" --rj "$RJ" --source "$HARNESS_SRC" \
  --out "$OUT/native" > "$OUT/native.build.log"
python3 -I tools/ffi/build_ffi_harness.py --rjb "$RJB" --rj "$RJ" --source "$HARNESS_SRC" \
  --out "$OUT/levela" --levela | tee "$OUT/levela.build.log" | grep -E '^levela:|^built'

step "Level A: launches"
check native --exe "$OUT/native/native_launch" --repeat "$REPEAT"
check levela-unset --exe "$OUT/levela/native_launch" --env RJ_LEAN_BACKEND_LIB= --repeat "$REPEAT"
check levela --exe "$OUT/levela/native_launch" --repeat "$REPEAT" "${lean_env[@]}" \
  --env "RJISA_LEVELA_REPORT=$OUT/runs/levela.report.json"
report "$OUT/runs/levela.report.json" 'substituted>0' 'marshal==0' 'output==0'

step "Level B: rocjitsu with ffi/patches (build directory $BUILD)"
if [ ! -d "$SRC" ]; then
  pin=$(python3 -I -c 'import json;print(json.load(open("inventory/upstream.lock.json"))["rocm_systems"]["commit"])')
  git -C "$(dirname "$(dirname "$RJ")")" worktree add --detach "$SRC" "$pin"
fi
if [ "${RJISA_FFI_SKIP_BUILD:-0}" != 1 ]; then
  ffi/build_rocjitsu.sh "$SRC" "$BUILD" rocjitsu_tests > "$OUT/rocjitsu.build.log" 2>&1 ||
    { tail -30 "$OUT/rocjitsu.build.log"; exit 1; }
  tail -1 "$OUT/rocjitsu.build.log"
fi
python3 -I tools/ffi/build_ffi_harness.py --rjb "$BUILD" --rj "$RJ" --source "$HARNESS_SRC" \
  --out "$OUT/levelb" > "$OUT/levelb.build.log"
EXE=$OUT/levelb/native_launch
python3 -I tools/ffi/build_ffi_harness.py --rjb "$BUILD" --rj "$RJ" \
  --source ffi/test/mem_pair_launch.cpp --out "$OUT/mempair" > "$OUT/mempair.build.log"

step "Level B: native selections"
check levelb-unset --exe "$EXE" --env RJ_EXECUTION_BACKEND= --repeat "$REPEAT"
check levelb-native --exe "$EXE" --env RJ_EXECUTION_BACKEND=native

# Counters every production run must hold: no fallback for an effect, no allowance (the
# compatibility semantics frees no NaN), no mismatch.
clean=('effect_unsupported==0' 'served_allowance==0' 'shadow_mismatched==0' 'shadow_allowed==0')

step "Level B: baseline (matmul_tiled) in lean and shadow mode, production library"
check lean-pilot --exe "$EXE" --repeat "$REPEAT" "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=lean \
  --env "RJISA_FFI_REPORT=$OUT/runs/lean-pilot.report.json"
report "$OUT/runs/lean-pilot.report.json" --modes lean 'calls>0' "${clean[@]}" 'served_memory>0' \
  --class 'VMovB32Vop1:served>0' --class 'VMovB32Vop1:model_gap==0'
check shadow-pilot --exe "$EXE" --repeat "$REPEAT" "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env "RJISA_FFI_REPORT=$OUT/runs/shadow-pilot.report.json"
# Every class the baseline executes may have a form, so no fallback is required here; fallback
# coverage lives in the test-library injection runs (RJISA_STUB_INJECT=265:gap below).
report "$OUT/runs/shadow-pilot.report.json" --modes shadow "${clean[@]}" \
  'served_memory>0' --class 'VMovB32Vop1:shadow_compared>0' --class 'VMovB32Vop1:model_gap==0'

step "Level B: shadow selected by the compute unit config key"
python3 -I tools/ffi/config_with_backend.py "$RJ/configs/gfx950_mi350x.json" "$OUT/gfx950_shadow.json" shadow
check config-shadow --exe "$EXE" --config "$OUT/gfx950_shadow.json" "${lean_env[@]}" \
  --env RJ_EXECUTION_BACKEND= --env "RJISA_FFI_REPORT=$OUT/runs/config-shadow.report.json"
report "$OUT/runs/config-shadow.report.json" --modes shadow 'calls>0' "${clean[@]}"

step "Level B: the resident-page store/load pair (ffi/test/mem_pair.s) natively, in lean and in shadow mode"
python3 -I tools/ffi/mem_pair.py --exe "$OUT/mempair/native_launch" --out "$OUT/runs/mem_pair" \
  --lib "$LIB" --leanshared "$LEANSHARED"

step "Level B: the events/HWREG, DPP/SDWA and VGPR indexing kernels (ffi/test/ffi_events.s, ffi_modifiers.s, ffi_gpr_idx.s) natively, in lean and in shadow mode"
python3 -I tools/ffi/build_ffi_harness.py --rjb "$BUILD" --rj "$RJ" \
  --source ffi/test/kernel_launch.cpp --out "$OUT/kernels" > "$OUT/kernels.build.log"
python3 -I tools/ffi/ffi_kernels.py --exe "$OUT/kernels/native_launch" --out "$OUT/runs/kernels" \
  --lib "$LIB" --leanshared "$LEANSHARED"

step "Level B: the pilot fixture (oracle/pilot) natively, in lean and in shadow mode"
pcheck() { python3 -I oracle/pilot/pilot_native.py compare --exe "$EXE" --out "$OUT/runs/$1" \
  --label "$1" --json "$OUT/runs/$1.json" "${@:2}"; }
# Each pilot class served (lean) or compared (shadow) once per dynamic instruction of the manifest.
pilot_classes() {
  python3 -I -c 'import json, sys
for v in json.load(open("oracle/pilot/manifest.json"))["forms"]["classes"].values():
    print("--class %s:%s==%d --class %s:model_gap==0" % (v["class"], sys.argv[1], v["dynamic_count"], v["class"]))' "$1"
}
pcheck pilot-native --env RJ_EXECUTION_BACKEND=native
pcheck pilot-lean "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=lean \
  --env "RJISA_FFI_REPORT=$OUT/runs/pilot-lean.report.json"
# shellcheck disable=SC2046
report "$OUT/runs/pilot-lean.report.json" --modes lean "${clean[@]}" $(pilot_classes served)
pcheck pilot-shadow "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env "RJISA_FFI_REPORT=$OUT/runs/pilot-shadow.report.json"
# shellcheck disable=SC2046
report "$OUT/runs/pilot-shadow.report.json" --modes shadow "${clean[@]}" \
  $(pilot_classes shadow_compared)

step "Level B: the pilot fixture in loose arithmetic semantics (NaN payloads free)"
python3 -I tools/ffi/config_with_backend.py "$RJ/configs/gfx950_mi350x.json" "$OUT/gfx950_loose.json" - \
  --set arithmetic_semantics=loose
pvar() { python3 -I tools/ffi/pilot_variant.py --exe "$EXE" --out "$OUT/runs/$1" --label "$1" \
  --save "$OUT/runs/$1.variant.json" "${@:2}"; }
loose=(--config "$OUT/gfx950_loose.json")
pvar loose-native "${loose[@]}" --env RJ_EXECUTION_BACKEND=native
pvar loose-lean "${loose[@]}" "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=lean \
  --env "RJISA_FFI_REPORT=$OUT/runs/loose-lean.report.json" \
  --against "$OUT/runs/loose-native.variant.json" --lean-report "$OUT/runs/loose-lean.report.json"
# shellcheck disable=SC2046
report "$OUT/runs/loose-lean.report.json" --modes lean 'effect_unsupported==0' \
  $(pilot_classes served)
pvar loose-shadow "${loose[@]}" "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env "RJISA_FFI_REPORT=$OUT/runs/loose-shadow.report.json" \
  --against "$OUT/runs/loose-native.variant.json"
# shellcheck disable=SC2046
report "$OUT/runs/loose-shadow.report.json" --modes shadow 'shadow_mismatched==0' \
  $(pilot_classes shadow_compared)

step "Level B (test library): every production reply equals the reference reply (RJISA_BATCH_CHECK=1)"
# A difference answers rejected, which fails the launch (docs/ffi.md, "Wire version 4").
check lean-batchcheck --exe "$EXE" "${test_env[@]}" --env RJ_EXECUTION_BACKEND=lean \
  --env RJISA_BATCH_CHECK=1 --env "RJISA_FFI_REPORT=$OUT/runs/lean-batchcheck.report.json"
report "$OUT/runs/lean-batchcheck.report.json" --modes lean 'served>0' "${clean[@]}"
check shadow-batchcheck --exe "$EXE" "${test_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env RJISA_BATCH_CHECK=1 --env "RJISA_FFI_REPORT=$OUT/runs/shadow-batchcheck.report.json"
report "$OUT/runs/shadow-batchcheck.report.json" --modes shadow 'shadow_compared>0' "${clean[@]}"
pcheck pilot-shadow-batchcheck "${test_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env RJISA_BATCH_CHECK=1 --env "RJISA_FFI_REPORT=$OUT/runs/pilot-shadow-batchcheck.report.json"
# shellcheck disable=SC2046
report "$OUT/runs/pilot-shadow-batchcheck.report.json" --modes shadow "${clean[@]}" \
  $(pilot_classes shadow_compared)
RJISA_BATCH_CHECK=1 python3 -I tools/ffi/mem_pair.py --exe "$OUT/mempair/native_launch" \
  --out "$OUT/runs/mem_pair-batchcheck" --lib "$TLIB" --leanshared "$LEANSHARED"
RJISA_BATCH_CHECK=1 python3 -I tools/ffi/ffi_kernels.py --exe "$OUT/kernels/native_launch" \
  --out "$OUT/runs/kernels-batchcheck" --lib "$TLIB" --leanshared "$LEANSHARED"

step "Level B (test library): Lean serves v_mov_b32 by copy (RJISA_STUB_INJECT=265:copy)"
check lean-copy --exe "$EXE" "${test_env[@]}" --env RJ_EXECUTION_BACKEND=lean \
  --env RJISA_STUB_INJECT=265:copy --env "RJISA_FFI_REPORT=$OUT/runs/lean-copy.report.json"
report "$OUT/runs/lean-copy.report.json" 'served>0' "${clean[@]}"
check shadow-copy --exe "$EXE" "${test_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env RJISA_STUB_INJECT=265:copy --env "RJISA_FFI_REPORT=$OUT/runs/shadow-copy.report.json"
report "$OUT/runs/shadow-copy.report.json" 'shadow_compared>0' "${clean[@]}"

step "Level B (test library): model gaps fall back (RJISA_STUB_INJECT=265:gap)"
check lean-gap --exe "$EXE" "${test_env[@]}" --env RJ_EXECUTION_BACKEND=lean \
  --env RJISA_STUB_INJECT=265:gap --env "RJISA_FFI_REPORT=$OUT/runs/lean-gap.report.json"
report "$OUT/runs/lean-gap.report.json" 'model_gap>0' --class 'VMovB32Vop1:served==0' \
  --class 'VMovB32Vop1:model_gap>0'

step "Level B (test library): PC writes of the instruction's own PC (RJISA_STUB_INJECT=265:pc)"
check lean-pc --exe "$EXE" "${test_env[@]}" --env RJ_EXECUTION_BACKEND=lean \
  --env RJISA_STUB_INJECT=265:pc --env "RJISA_FFI_REPORT=$OUT/runs/lean-pc.report.json"
report "$OUT/runs/lean-pc.report.json" --class 'VMovB32Vop1:served>0' "${clean[@]}"
check shadow-pc --exe "$EXE" "${test_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env RJISA_STUB_INJECT=265:pc --env "RJISA_FFI_REPORT=$OUT/runs/shadow-pc.report.json"
report "$OUT/runs/shadow-pc.report.json" --class 'VMovB32Vop1:shadow_compared>0' "${clean[@]}"

step "Level B (test library): pending ALU causes without a trap enable (RJISA_STUB_INJECT=265:causes)"
check lean-causes --exe "$EXE" "${test_env[@]}" --env RJ_EXECUTION_BACKEND=lean \
  --env RJISA_STUB_INJECT=265:causes --env "RJISA_FFI_REPORT=$OUT/runs/lean-causes.report.json"
report "$OUT/runs/lean-causes.report.json" --class 'VMovB32Vop1:served>0' 'effect_unsupported==0'

for mode in value mask causes event; do
  step "Level B (test library): shadow detects a wrong reply (RJISA_STUB_INJECT=265:$mode)"
  rm -f "$OUT/runs/shadow-$mode.log"
  check "shadow-$mode" --exe "$EXE" "${test_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
    --env RJISA_STUB_INJECT=265:$mode --env "RJISA_SHADOW_LOG=$OUT/runs/shadow-$mode.log" \
    --env "RJISA_FFI_REPORT=$OUT/runs/shadow-$mode.report.json"
  report "$OUT/runs/shadow-$mode.report.json" 'shadow_mismatched>0' 'shadow_logged>0'
  head -c 600 "$OUT/runs/shadow-$mode.log"; echo
  replay 265:$mode "$OUT/runs/shadow-$mode.log"
done

step "Level B (test library): a Lean diagnostic native does not report (RJISA_STUB_INJECT=265:ub)"
check lean-ub --exe "$EXE" "${test_env[@]}" --env RJ_EXECUTION_BACKEND=lean \
  --env RJISA_STUB_INJECT=265:ub --env "RJISA_FFI_REPORT=$OUT/runs/lean-ub.report.json"
report "$OUT/runs/lean-ub.report.json" "${clean[@]}" --class 'VMovB32Vop1:ub_lean>0' \
  --class 'VMovB32Vop1:served_events>0'
rm -f "$OUT/runs/shadow-ub.log"
check shadow-ub --exe "$EXE" "${test_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env RJISA_STUB_INJECT=265:ub --env "RJISA_SHADOW_LOG=$OUT/runs/shadow-ub.log" \
  --env "RJISA_FFI_REPORT=$OUT/runs/shadow-ub.report.json"
report "$OUT/runs/shadow-ub.report.json" 'effect_unsupported==0' 'served_allowance==0' \
  'shadow_allowed==0' 'shadow_mismatched>0' 'shadow_logged>0' 'shadow_ub_logged>0' \
  --class 'VMovB32Vop1:shadow_ub_differ>0' --class 'VMovB32Vop1:shadow_ub_native==0' \
  --class 'VMovB32Vop1:shadow_mismatched>0'
head -c 400 "$OUT/runs/shadow-ub.log"; echo
replay 265:ub "$OUT/runs/shadow-ub.log"

step "Level B (test library): NaN payload changes inside their allowances (RJISA_STUB_INJECT=265:nanflip)"
pvar pilot-native-ref --env RJ_EXECUTION_BACKEND=native
pvar pilot-lean-nanflip "${test_env[@]}" --env RJ_EXECUTION_BACKEND=lean \
  --env RJISA_STUB_INJECT=265:nanflip --env "RJISA_FFI_REPORT=$OUT/runs/pilot-lean-nanflip.report.json" \
  --against "$OUT/runs/pilot-native-ref.variant.json" \
  --lean-report "$OUT/runs/pilot-lean-nanflip.report.json"
report "$OUT/runs/pilot-lean-nanflip.report.json" 'effect_unsupported==0' \
  --class 'VMovB32Vop1:served>0'
pcheck pilot-shadow-nanflip "${test_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env RJISA_STUB_INJECT=265:nanflip --env "RJISA_FFI_REPORT=$OUT/runs/pilot-shadow-nanflip.report.json"
report "$OUT/runs/pilot-shadow-nanflip.report.json" 'shadow_mismatched==0' \
  --class 'VMovB32Vop1:shadow_compared>0'

step "Level B (test library): shadow detects the pilot's seeded wrong write mask (RJISA_STUB_INJECT=551:wmask)"
rm -f "$OUT/runs/pilot-shadow-wmask.log"
pcheck pilot-shadow-wmask "${test_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env RJISA_STUB_INJECT=551:wmask --env "RJISA_SHADOW_LOG=$OUT/runs/pilot-shadow-wmask.log" \
  --env "RJISA_FFI_REPORT=$OUT/runs/pilot-shadow-wmask.report.json"
report "$OUT/runs/pilot-shadow-wmask.report.json" 'shadow_logged>0' \
  --class 'VAddF32Vop2:shadow_mismatched>0' --class 'VAddF32Vop3:shadow_mismatched==0' \
  --class 'VMovB32Vop1:shadow_mismatched==0' --class 'SAddU32Sop2:shadow_mismatched==0'
head -c 400 "$OUT/runs/pilot-shadow-wmask.log"; echo
replay 551:wmask "$OUT/runs/pilot-shadow-wmask.log"

launch() { "$EXE" --kernel-object "$RJB/kernels/matmul_tiled.o" --kernel matmul_tiled \
  --config "$RJ/configs/gfx950_mi350x.json" --n 12 --grid 256 --block 64 --cpu-limit baseline \
  --observers on --out "$OUT/runs/$1" > "$OUT/runs/$1.log" 2>&1; }

step "Level B (test library): a malformed reply is fatal (RJISA_STUB_INJECT=265:malformed)"
if RJ_EXECUTION_BACKEND=lean RJ_LEAN_BACKEND_LIB=$TLIB RJ_LEAN_SHARED_LIB=$LEANSHARED \
   RJISA_STUB_INJECT=265:malformed launch lean-malformed; then
  echo "the launch succeeded with a malformed reply"; exit 1
fi
grep -m1 'FATAL' "$OUT/runs/lean-malformed.log"

step "Level B (test library): a library of wire version 3 is fatal (RJISA_STUB_WIRE_VERSION=3)"
if RJ_EXECUTION_BACKEND=lean RJ_LEAN_BACKEND_LIB=$TLIB RJ_LEAN_SHARED_LIB=$LEANSHARED \
   RJISA_STUB_WIRE_VERSION=3 launch lean-wire3; then
  echo "the launch succeeded with a wire version 3 library"; exit 1
fi
grep -m1 'FATAL.*wire version 3' "$OUT/runs/lean-wire3.log"

step "Level B: lean and shadow need the library"
if RJ_EXECUTION_BACKEND=shadow RJ_LEAN_BACKEND_LIB= launch shadow-nolib; then
  echo "the launch succeeded without RJ_LEAN_BACKEND_LIB"; exit 1
fi
grep -m1 'FATAL' "$OUT/runs/shadow-nolib.log"

step "timings (fastest wall time of $REPEAT launches, process start to exit)"
python3 -I - "$OUT/runs" <<'EOF'
import json, os, sys
d = sys.argv[1]
t = {n: json.load(open(os.path.join(d, n + ".json")))["seconds_min"]
     for n in ("native", "levela-unset", "levela", "levelb-unset", "lean-pilot", "shadow-pilot")}
for n, v in t.items():
    print(f"  {n:14s} {v:.3f} s")
print(f"  Level A slowdown {t['levela'] / t['native']:.2f}x; lean {t['lean-pilot'] / t['levelb-unset']:.2f}x, "
      f"shadow {t['shadow-pilot'] / t['levelb-unset']:.2f}x of the patched native launch")
EOF
echo "PASSED: run_ffi_rocjitsu"
