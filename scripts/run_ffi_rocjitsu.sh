#!/bin/bash
# SPDX-License-Identifier: MIT
# Full FFI check (docs/ffi.md, "Running"), on nod. Not part of scripts/ci.sh: it builds rocjitsu.
#
#   1. scripts/ci_ffi.sh (libRjIsaFfi.so and the contract tests);
#   2. Level A: the baseline harness linked against the pinned build with every referenced
#      rj_arith entry wrapped; the gfx950 baseline launch at the CPU baseline tier must equal the
#      native baseline manifest bit for bit with the library loaded (and without it), with
#      substituted calls;
#   3. the pinned rocjitsu patched with ffi/patches (ffi/build_rocjitsu.sh) and the harness linked
#      against it; the launch must equal the manifest with RJ_EXECUTION_BACKEND unset, native,
#      lean and shadow (the pilot handlers serve v_mov_b32, the only pilot class matmul_tiled
#      reaches: no model gap, no mismatch), with the config key, and with
#      the stub's copy injection (Lean serves v_mov_b32: no mismatch, identical result); shadow
#      mode must detect and log the value and mask injections (replayed with
#      ffi_contract_test --replay); lean mode must fail on the malformed injection;
#   4. the native pilot fixture (oracle/pilot, docs/pilot.md) through the patched build: equal to
#      oracle/pilot/manifest.json natively, in lean mode (Lean applies every pilot instruction)
#      and in shadow mode, with each pilot class served and compared exactly as often as the
#      manifest's dynamic count, no model gap and no mismatch; with the pilot's seeded wrong
#      write mask (RJISA_STUB_INJECT=551:wmask) shadow mode must detect and log v_add_f32 (VOP2)
#      mismatches, replayed with ffi_contract_test --replay.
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

step "libRjIsaFfi.so and contract tests"
scripts/ci_ffi.sh
LIB=$(realpath .lake/build/lib/liblean_x2drj_x2disa_RjIsaFfi.so)
LEANSHARED="$(lean --print-libdir)/libleanshared.so"
TEST=.lake/build/ffi/ffi_contract_test
lean_env=(--env "RJ_LEAN_BACKEND_LIB=$LIB" --env "RJ_LEAN_SHARED_LIB=$LEANSHARED")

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

step "Level B: native selections"
check levelb-unset --exe "$EXE" --env RJ_EXECUTION_BACKEND= --repeat "$REPEAT"
check levelb-native --exe "$EXE" --env RJ_EXECUTION_BACKEND=native

step "Level B: lean and shadow with the pilot handlers (matmul_tiled reaches v_mov_b32)"
check lean-pilot --exe "$EXE" --repeat "$REPEAT" "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=lean \
  --env "RJISA_FFI_REPORT=$OUT/runs/lean-pilot.report.json"
report "$OUT/runs/lean-pilot.report.json" --modes lean 'calls>0' 'effect_unsupported==0' \
  --class 'VMovB32Vop1:served>0' --class 'VMovB32Vop1:model_gap==0'
check shadow-pilot --exe "$EXE" --repeat "$REPEAT" "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env "RJISA_FFI_REPORT=$OUT/runs/shadow-pilot.report.json"
report "$OUT/runs/shadow-pilot.report.json" --modes shadow 'shadow_mismatched==0' 'not_covered>0' \
  --class 'VMovB32Vop1:shadow_compared>0' --class 'VMovB32Vop1:model_gap==0'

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
report "$OUT/runs/pilot-lean.report.json" --modes lean 'effect_unsupported==0' $(pilot_classes served)
pcheck pilot-shadow "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env "RJISA_FFI_REPORT=$OUT/runs/pilot-shadow.report.json"
# shellcheck disable=SC2046
report "$OUT/runs/pilot-shadow.report.json" --modes shadow 'shadow_mismatched==0' \
  $(pilot_classes shadow_compared)

step "Level B: shadow detects the pilot's seeded wrong write mask (RJISA_STUB_INJECT=551:wmask)"
rm -f "$OUT/runs/pilot-shadow-wmask.log"
pcheck pilot-shadow-wmask "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env RJISA_STUB_INJECT=551:wmask --env "RJISA_SHADOW_LOG=$OUT/runs/pilot-shadow-wmask.log" \
  --env "RJISA_FFI_REPORT=$OUT/runs/pilot-shadow-wmask.report.json"
report "$OUT/runs/pilot-shadow-wmask.report.json" 'shadow_logged>0' \
  --class 'VAddF32Vop2:shadow_mismatched>0' --class 'VAddF32Vop3:shadow_mismatched==0' \
  --class 'VMovB32Vop1:shadow_mismatched==0' --class 'SAddU32Sop2:shadow_mismatched==0'
head -c 400 "$OUT/runs/pilot-shadow-wmask.log"; echo
RJISA_STUB_INJECT=551:wmask RJ_LEAN_SHARED_LIB=$LEANSHARED "$TEST" "$LIB" \
  --replay "$OUT/runs/pilot-shadow-wmask.log" | tail -1

step "Level B: shadow selected by the compute unit config key"
python3 -I tools/ffi/config_with_backend.py "$RJ/configs/gfx950_mi350x.json" "$OUT/gfx950_shadow.json" shadow
check config-shadow --exe "$EXE" --config "$OUT/gfx950_shadow.json" "${lean_env[@]}" \
  --env RJ_EXECUTION_BACKEND= --env "RJISA_FFI_REPORT=$OUT/runs/config-shadow.report.json"
report "$OUT/runs/config-shadow.report.json" --modes shadow 'calls>0' 'shadow_mismatched==0'

step "Level B: Lean serves v_mov_b32 (RJISA_STUB_INJECT=265:copy)"
check lean-copy --exe "$EXE" "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=lean \
  --env RJISA_STUB_INJECT=265:copy --env "RJISA_FFI_REPORT=$OUT/runs/lean-copy.report.json"
report "$OUT/runs/lean-copy.report.json" 'served>0'
check shadow-copy --exe "$EXE" "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
  --env RJISA_STUB_INJECT=265:copy --env "RJISA_FFI_REPORT=$OUT/runs/shadow-copy.report.json"
report "$OUT/runs/shadow-copy.report.json" 'shadow_compared>0' 'shadow_mismatched==0'

step "Level B: model gaps fall back (RJISA_STUB_INJECT=265:gap)"
check lean-gap --exe "$EXE" "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=lean \
  --env RJISA_STUB_INJECT=265:gap --env "RJISA_FFI_REPORT=$OUT/runs/lean-gap.report.json"
report "$OUT/runs/lean-gap.report.json" 'model_gap>0' --class 'VMovB32Vop1:served==0'

for mode in value mask; do
  step "Level B: shadow detects a wrong reply (RJISA_STUB_INJECT=265:$mode)"
  rm -f "$OUT/runs/shadow-$mode.log"
  check "shadow-$mode" --exe "$EXE" "${lean_env[@]}" --env RJ_EXECUTION_BACKEND=shadow \
    --env RJISA_STUB_INJECT=265:$mode --env "RJISA_SHADOW_LOG=$OUT/runs/shadow-$mode.log" \
    --env "RJISA_FFI_REPORT=$OUT/runs/shadow-$mode.report.json"
  report "$OUT/runs/shadow-$mode.report.json" 'shadow_mismatched>0' 'shadow_logged>0'
  head -c 600 "$OUT/runs/shadow-$mode.log"; echo
  RJISA_STUB_INJECT=265:$mode RJ_LEAN_SHARED_LIB=$LEANSHARED "$TEST" "$LIB" --replay "$OUT/runs/shadow-$mode.log" | tail -1
done

step "Level B: a malformed reply is fatal (RJISA_STUB_INJECT=265:malformed)"
if RJ_EXECUTION_BACKEND=lean RJ_LEAN_BACKEND_LIB=$LIB RJ_LEAN_SHARED_LIB=$LEANSHARED \
   RJISA_STUB_INJECT=265:malformed "$EXE" --kernel-object "$RJB/kernels/matmul_tiled.o" \
   --kernel matmul_tiled --config "$RJ/configs/gfx950_mi350x.json" --n 12 --grid 256 --block 64 \
   --cpu-limit baseline --observers on --out "$OUT/runs/lean-malformed" > "$OUT/runs/lean-malformed.log" 2>&1; then
  echo "the launch succeeded with a malformed reply"; exit 1
fi
grep -m1 'FATAL' "$OUT/runs/lean-malformed.log"

step "Level B: lean and shadow need the library"
if RJ_EXECUTION_BACKEND=shadow RJ_LEAN_BACKEND_LIB= "$EXE" --kernel-object "$RJB/kernels/matmul_tiled.o" \
   --kernel matmul_tiled --config "$RJ/configs/gfx950_mi350x.json" --n 12 --grid 256 --block 64 \
   --cpu-limit baseline --observers on --out "$OUT/runs/shadow-nolib" > "$OUT/runs/shadow-nolib.log" 2>&1; then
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
