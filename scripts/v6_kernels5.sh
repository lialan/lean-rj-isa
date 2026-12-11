#!/bin/bash
# SPDX-License-Identifier: MIT
# The gfx1250 shadow kernels of the V6 report (docs/v5.md, "V6 on gfx1250"), on nod: build each
# oracle/v6/cdna5/<name>.hip with the TheRock SDK hipcc (--offload-arch=gfx1250), then run it
# through the patched rocjitsu CLI (p8-ffi5's build, docs/campaign5.md) in native and shadow mode,
# as campaign5.py runs its semantics units (RJ_FORCE_SCALAR=1; shadow: RJ_EXECUTION_BACKEND_CDNA5,
# the adapter report RJISA_FFI_REPORT_CDNA5). Each run must exit 0 (the kernel's own oracle).
# Output: $OUT/<name>/{native,shadow}/{log,report.json,shadow.log}. Then
# `tools/v6_report.py --arch cdna5 --refresh-snapshot --kernels-root $OUT` writes their counters to
# inventory/isa/cdna5/v6_shadow_kernels.json; scripts/ci_v5_cdna5.sh reruns the kernels and
# checks those counters (`--check-kernels`).
# The generated kernels oracle/v6/cdna5/auto/<Module>.hip (tools/isadiff/auto5_v6.py, docs/auto.md)
# run the same way into $OUT/auto/<Module>/; `tools/v6_report.py --arch cdna5 --refresh-auto
# --kernels-root $OUT` writes their counters to oracle/v6/cdna5/auto/v6_shadow.json.
#
#   OUT      output root (default ~/rjisa-builds/v6-kernels5)
#   KERNELS  only these kernels (names as under $OUT: `permlane16`, `auto/<Module>`; default all)
#   RJ, RJISA_CAMPAIGN5_BUILD, RJISA_CAMPAIGN5_ROCM   as tools/ffi/campaign5.py
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
: "${OUT:=$HOME/rjisa-builds/v6-kernels5}"
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${RJISA_CAMPAIGN5_BUILD:=$HOME/rjisa-builds/p8-ffi5-rocjitsu}"
: "${RJISA_CAMPAIGN5_ROCM:=$HOME/venv-torch7/lib/python3.12/site-packages/_rocm_sdk_devel}"
cli=$RJISA_CAMPAIGN5_BUILD/tools/rocjitsu/rocjitsu
config=$RJ/configs/gfx1250_mi455x.json
lib=$PWD/.lake/build/lib/liblean_x2drj_x2disa_RjIsaFfi.so
shared=$(lean --print-libdir)/libleanshared.so

# Lake sometimes builds a module twice in one run and the two builds race (P79); a rerun goes on
# from what the failed run built.
blog=$(mktemp)
for try in 1 2 3; do
  if lake build RjIsaFfi:shared > "$blog" 2>&1; then
    break
  fi
  if [ "$try" = 3 ]; then
    tail -40 "$blog" >&2
    rm -f "$blog"
    exit 1
  fi
  echo "lake build RjIsaFfi:shared failed (try $try of 3), rerunning" >&2
done
rm -f "$blog"
fail=0
for src in oracle/v6/cdna5/*.hip oracle/v6/cdna5/auto/*.hip; do
  [ -e "$src" ] || continue
  name=${src#oracle/v6/cdna5/}
  name=${name%.hip}
  if [ -n "${KERNELS:-}" ] && [[ " $KERNELS " != *" $name "* ]]; then
    continue
  fi
  mkdir -p "$OUT/$name"
  exe=$OUT/$name/$(basename "$name")
  "$RJISA_CAMPAIGN5_ROCM/bin/hipcc" -std=c++20 -O2 --offload-arch=gfx1250 "$src" -o "$exe"
  for mode in native shadow; do
    d=$OUT/$name/$mode
    rm -rf "$d"
    mkdir -p "$d"
    env=(RJ_FORCE_SCALAR=1 ROCJITSU_RUNTIME_DIR="$d"
         LD_LIBRARY_PATH="$RJISA_CAMPAIGN5_ROCM/lib" RJ_EXECUTION_BACKEND_CDNA5=$mode)
    if [ "$mode" = shadow ]; then
      env+=(RJ_LEAN_BACKEND_LIB="$lib" RJ_LEAN_SHARED_LIB="$shared"
            RJISA_FFI_REPORT_CDNA5="$d/report.json" RJISA_SHADOW_LOG_CDNA5="$d/shadow.log"
            RJISA_SHADOW_LOG_MAX=16)
    fi
    # The caller's RJ_EXECUTION_BACKEND*, RJ_LEAN_* and RJISA_* never reach the run.
    rc=0
    env $(env | grep -oE '^(RJ_EXECUTION_BACKEND|RJ_LEAN_|RJISA_)[A-Z0-9_]*' | sed 's/^/-u /') \
      "${env[@]}" timeout 1800 "$cli" --config "$config" -- "$exe" > "$d/log" 2>&1 || rc=$?
    echo "$name $mode: exit $rc ($(tail -1 "$d/log"))"
    [ "$rc" = 0 ] || fail=1
  done
done
exit $fail
