#!/bin/bash
# SPDX-License-Identifier: MIT
# Build what the rocjitsu campaign runs (docs/campaign.md, "Building"):
#   - a patched rocjitsu (ffi/patches plus the region runner, oracle/region) in its own
#     rocm-systems worktree and build directory, with the suites' programs: rocjitsu_tests,
#     rj_execution_fuzz, rj_region_run, the rocjitsu CLI with its hooks and memory keeper, and
#     the gfx950 HIP/HSA tests the hip suite runs;
#   - the Lean backend library (RjIsaFfi:shared) and rjisa_bench (triage replays);
#   - the gfx950 build of the rocjitsu test corpus's CTS (corpus/cts), out of tree.
# The O3 recorder (kernels suite) is built by `campaign.py prepare kernels`.
#
#   scripts/campaign_build.sh
#
# Environment (defaults in brackets):
#   RJISA_CAMPAIGN_SRC     rocm-systems worktree at the pin [~/rjisa-rocm-p5-campaign]
#   RJISA_CAMPAIGN_BUILD   rocjitsu build directory [~/rjisa-builds/ffi-p5-campaign]
#   RJISA_CAMPAIGN_CTS     CTS build directory [~/rjisa-builds/campaign-p5-cts]
#   RJISA_ROCM_SYSTEMS     rocm-systems clone the worktree comes from [~/rj-arith-upstream/rocm-systems]
#   RJISA_CORPUS           rocjitsu-test-corpus checkout, read-only [~/rj-arith-upstream/rocjitsu-test-corpus]
#   ROCM_PATH              ROCm SDK root for the CTS [/opt/rocm-7.2.3]
#   RJISA_JOBS             build jobs [20]
#
# Not built, with the reason the hip suite records: tests/interposer_dup_test (g++-13 -O3
# -Werror=stringop-overflow in bits/stl_algobase.h) and tests/hsa_init_test (the host's
# /opt/rocm libhsa-runtime64 lacks hsa_amd_queue_create). The CTS build keeps going past
# fpsan_wave_test, which does not compile against ROCm 7.2.3.
set -euo pipefail
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
SRC=${RJISA_CAMPAIGN_SRC:-$HOME/rjisa-rocm-p5-campaign}
B=${RJISA_CAMPAIGN_BUILD:-$HOME/rjisa-builds/ffi-p5-campaign}
CTS=${RJISA_CAMPAIGN_CTS:-$HOME/rjisa-builds/campaign-p5-cts}
UP=${RJISA_ROCM_SYSTEMS:-$HOME/rj-arith-upstream/rocm-systems}
CORPUS=${RJISA_CORPUS:-$HOME/rj-arith-upstream/rocjitsu-test-corpus}
ROCM=${ROCM_PATH:-/opt/rocm-7.2.3}
JOBS=${RJISA_JOBS:-20}

pin=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["rocm_systems"]["commit"])' \
  "$ROOT/inventory/upstream.lock.json")
if [ ! -d "$SRC" ]; then
  git -C "$UP" worktree add --detach "$SRC" "$pin"
fi
RJT=$SRC/emulation/rocjitsu
if git -C "$SRC" diff --quiet; then
  for p in "$ROOT"/ffi/patches/*.patch "$ROOT"/oracle/region/patches/*.patch; do
    git -C "$SRC" apply "$p"
    echo "campaign_build: applied $(basename "$p")"
  done
fi
rm -rf "$RJT/tools/kernel_equiv" "$RJT/tests/kernel_equiv"
cp -a "$ROOT/oracle/region/src" "$RJT/tools/kernel_equiv"
cp -a "$ROOT/oracle/region/tests" "$RJT/tests/kernel_equiv"

RJISA_JOBS=$JOBS "$ROOT/ffi/build_rocjitsu.sh" "$SRC" "$B" rocjitsu_tests rj_execution_fuzz rj_region_run
ninja -C "$B" -j "$JOBS" tools/rocjitsu-memory tools/rocjitsu/rocjitsu tools/rocjitsu/rocjitsu_stage_configs \
  librocjitsu.so lib/rocjitsu/src/rocjitsu/hooks/librocjitsu_hooks.so tests/libhost_drm_preload.so \
  tests/hip_vector_add_test_target tests/hip_cvt_narrow_test_target tests/hip_bfe_2d_test_target \
  tests/hip_ds_transpose_acc_test_target tests/hip_hw_id_test_target tests/hip_shader_rtc_test_target \
  tests/hip_instruction_failure_test_target tests/hip_memcpy_test_target \
  tests/cdna4_to_cdna3_dispatch_test tests/hsa_dbi_nop_asm_test tests/hsa_dbi_nop_probe_test

(cd "$ROOT" && lake build RjIsaFfi:shared rjisa_bench)

cmake -S "$CORPUS/corpus/cts" -B "$CTS" -G Ninja -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_HIP_ARCHITECTURES=gfx950 -DROCM_PATH="$ROCM" > /dev/null
ninja -C "$CTS" -k 0 -j "$JOBS" || echo "campaign_build: some CTS targets did not build (see the cts suite's excluded list)"
python3 -I -c '
import json, subprocess, sys
corpus, rocm, out = sys.argv[1:4]
commit = subprocess.run(["git", "-C", corpus, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
json.dump({"corpus": corpus, "commit": commit, "rocm": rocm, "hip_architectures": "gfx950"},
          open(out, "w"), indent=1)
' "$CORPUS" "$ROCM" "$CTS/campaign-source.json"
echo "campaign_build: $B, $CTS"
