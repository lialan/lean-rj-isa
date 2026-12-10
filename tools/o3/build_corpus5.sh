#!/bin/bash
# SPDX-License-Identifier: MIT
# Build the gfx1250 O3 corpus (docs/o3.md, "gfx1250") from rocjitsu-test-corpus with
# $ROCM/lib/llvm/bin/amdclang++, every program linked against rjhip (oracle/kernel/rjhip, built
# by oracle/kernel/cdna5/build.sh) instead of the HIP runtime:
#   semantics/<test>   the 36 corpus/semantics/gfx1250 programs (its CMakeLists.txt flags:
#                      -std=c++20 -O2 --offload-arch=gfx1250), with the host object <test>.o and
#                      the device code object <test>.hsaco. A program the ROCm compiler rejects
#                      is rebuilt with FALLBACK_ROCM's compiler and headers when given (the two
#                      cluster programs: the ROCm 7.2.3 HIP headers have no
#                      hipLaunchAttributeClusterDimension); build.json names the compiler.
#                      With FALLBACK_ROCM every program is also built with that compiler alone
#                      into semantics-fallback/ (build.json "fallback_builds");
#   guitar_hero/       guitar_hero_cdna5.hsaco assembled as corpus/kernels does
#                      (cases/guitar-hero/CMakeLists.txt:126-143), and its runner;
#   hipkittens/        the gfx1250 naive BF16/FP32 GEMM runner (-O3 -fopenmp, KITTENS_GFX1250).
#                      The HipKittens headers call the six-operand
#                      __builtin_amdgcn_tensor_load_to_lds, which this compiler does not have; the
#                      naive kernel does not use it, so the build maps the builtin to
#                      __builtin_trap() and checks that the kernel contains neither s_trap nor
#                      tensor_load_to_lds;
#   rocblas_sgemm      its kernels come from the installed rocBLAS (Tensile) library; when that
#                      has no gfx1250 kernels the program is rejected with that reason.
# A program that does not build is recorded with the compiler's first error. The summary is
# <out>/build.json (schema rjisa-o3-corpus5-build/1).
#   CORPUS            rocjitsu-test-corpus checkout (default ~/rj-arith-upstream/rocjitsu-test-corpus)
#   CORPUS5_BUILD     output directory (default ~/rjisa-builds/corpus5)
#   KERNELREC5_BUILD  where lib/librjhip.a is (default ~/rjisa-builds/kernelrec5)
#   ROCM              ROCm install (default /opt/rocm)
#   FALLBACK_ROCM     a newer ROCm SDK root for programs $ROCM cannot build (default: none)
#   JOBS              parallel compiles (default 6)
set -uo pipefail
cd "$(dirname "$0")/../.."
: "${CORPUS:=$HOME/rj-arith-upstream/rocjitsu-test-corpus}"
: "${CORPUS5_BUILD:=$HOME/rjisa-builds/corpus5}"
: "${KERNELREC5_BUILD:=$HOME/rjisa-builds/kernelrec5}"
: "${ROCM:=/opt/rocm}"
: "${FALLBACK_ROCM:=}"
: "${JOBS:=6}"
CXX="$ROCM/lib/llvm/bin/amdclang++"
FCXX=${FALLBACK_ROCM:+$FALLBACK_ROCM/lib/llvm/bin/amdclang++}
LLD="$ROCM/lib/llvm/bin/ld.lld"
OBJDUMP="$ROCM/lib/llvm/bin/llvm-objdump"
RJHIP="$KERNELREC5_BUILD/lib/librjhip.a"
SEM="$CORPUS/corpus/semantics/gfx1250"
KER="$CORPUS/corpus/kernels"
OUT="$CORPUS5_BUILD"
[ -f "$RJHIP" ] || { echo "no $RJHIP: run oracle/kernel/cdna5/build.sh"; exit 2; }
rm -rf "$OUT"
mkdir -p "$OUT/semantics" "$OUT/guitar_hero" "$OUT/hipkittens" "$OUT/status"

# status <program> <built|failed|rejected> <compiler> <reason>
status() { printf '%s\t%s\t%s\t%s\n' "$1" "$2" "$3" "$4" > "$OUT/status/${1//\//__}.tsv"; }
first_error() { grep -m1 -E "error:|Error" "$1" | sed -e 's/\t/ /g' -e "s|$CORPUS/||g" | cut -c1-300; }
version() { "$1" --version | head -1; }

# build_semantic <test>: host object, device code object, executable linked with rjhip.
build_semantic() {
  local t=$1 d=$OUT/semantics log=$OUT/semantics/$1.log cxx
  local flags=(-std=c++20 -O2 --offload-arch=gfx1250 "-I$SEM/include")
  for cxx in "$CXX" ${FCXX:+"$FCXX"}; do
    if "$cxx" -x hip "${flags[@]}" -c "$SEM/test_cases/$t.hip" -o "$d/$t.o" >> "$log" 2>&1 &&
       "$cxx" -x hip "${flags[@]}" --cuda-device-only --no-gpu-bundle-output -c \
         "$SEM/test_cases/$t.hip" -o "$d/$t.hsaco" >> "$log" 2>&1 &&
       "$cxx" "$d/$t.o" "$RJHIP" -o "$d/$t" >> "$log" 2>&1; then
      status "semantics/$t" built "$(version "$cxx")" ""
      return
    fi
  done
  status "semantics/$t" failed "$(version "$CXX")" "$(first_error "$log")"
}
# build_fallback <test>: the same program built with FALLBACK_ROCM's compiler only, into
# semantics-fallback/ (status-fallback/); the recorder uses it when rocjitsu cannot decode the
# primary build's code (tools/o3/o3_cdna5.py).
build_fallback() {
  local t=$1 d=$OUT/semantics-fallback log=$OUT/semantics-fallback/$1.log
  local flags=(-std=c++20 -O2 --offload-arch=gfx1250 "-I$SEM/include")
  if "$FCXX" -x hip "${flags[@]}" -c "$SEM/test_cases/$t.hip" -o "$d/$t.o" >> "$log" 2>&1 &&
     "$FCXX" -x hip "${flags[@]}" --cuda-device-only --no-gpu-bundle-output -c \
       "$SEM/test_cases/$t.hip" -o "$d/$t.hsaco" >> "$log" 2>&1 &&
     "$FCXX" "$d/$t.o" "$RJHIP" -o "$d/$t" >> "$log" 2>&1; then
    printf '%s\t%s\t%s\t%s\n' "semantics/$t" built "$(version "$FCXX")" "" > "$OUT/status-fallback/$t.tsv"
  else
    printf '%s\t%s\t%s\t%s\n' "semantics/$t" failed "$(version "$FCXX")" "$(first_error "$log")" \
      > "$OUT/status-fallback/$t.tsv"
  fi
}
export -f build_semantic build_fallback status first_error version
export CXX FCXX SEM OUT RJHIP CORPUS
tests=$(sed -n '/^set(SEMANTIC_TESTS/,/)/p' "$SEM/CMakeLists.txt" | grep -oE '[a-z0-9_]+_test')
printf '%s\n' $tests | xargs -P "$JOBS" -I{} bash -c 'build_semantic {}'
mkdir -p "$OUT/semantics-fallback" "$OUT/status-fallback"
if [ -n "$FCXX" ]; then
  printf '%s\n' $tests | xargs -P "$JOBS" -I{} bash -c 'build_fallback {}'
fi

# guitar_hero_cdna5
G=$KER/cases/guitar-hero
log=$OUT/guitar_hero/build.log
if "$CXX" -target amdgcn-amd-amdhsa -mcpu=gfx1250 -mno-wavefrontsize64 -I "$G" -x assembler \
     -c "$G/guitar_hero_cdna5/guitar_hero_cdna5.s" -o "$OUT/guitar_hero/guitar_hero_cdna5.o" > "$log" 2>&1 &&
   "$LLD" -shared "$OUT/guitar_hero/guitar_hero_cdna5.o" -o "$OUT/guitar_hero/guitar_hero_cdna5.hsaco" >> "$log" 2>&1 &&
   "$CXX" -std=c++20 -O2 -D__HIP_PLATFORM_AMD__ -I"$ROCM/include" -I"$G" \
     "$G/guitar_hero_cdna5/runner.cpp" "$RJHIP" -o "$OUT/guitar_hero/guitar_hero_cdna5" >> "$log" 2>&1; then
  status guitar_hero_cdna5 built "$(version "$CXX")" ""
else
  n=$(grep -c "error:" "$log")
  status guitar_hero_cdna5 failed "$(version "$CXX")" "$n assembler errors, first: $(first_error "$log")"
fi

# HipKittens gfx1250 naive GEMM (cases/hipkittens/CMakeLists.txt:140-147)
H=$KER/cases/hipkittens/gemm_bf16fp32_gfx1250_naive
HK=hipkittens_gemm_bf16fp32_gfx1250_naive
log=$OUT/hipkittens/build.log
hk=(-std=c++20 -O3 -fopenmp -Wall -Wextra --offload-arch=gfx1250 -DKITTENS_GFX1250
    "-D__builtin_amdgcn_tensor_load_to_lds(...)=__builtin_trap()"
    "-I$KER/third_party/hipkittens/include")
if "$CXX" -x hip "${hk[@]}" -c "$H/runner.hip" -o "$OUT/hipkittens/runner.o" > "$log" 2>&1 &&
   "$CXX" -x hip "${hk[@]}" --cuda-device-only --no-gpu-bundle-output -c "$H/runner.hip" \
     -o "$OUT/hipkittens/$HK.hsaco" >> "$log" 2>&1 &&
   "$CXX" -fopenmp "$OUT/hipkittens/runner.o" "$RJHIP" -o "$OUT/hipkittens/$HK" >> "$log" 2>&1; then
  if "$OBJDUMP" -d --mcpu=gfx1250 "$OUT/hipkittens/$HK.hsaco" | grep -qE "s_trap|tensor_load_to_lds"; then
    status $HK failed "$(version "$CXX")" "the kernel uses the remapped tensor_load_to_lds builtin"
  else
    status $HK built "$(version "$CXX")" ""
  fi
else
  status $HK failed "$(version "$CXX")" "$(first_error "$log")"
fi

# rocBLAS sgemm: its kernels come from the installed rocBLAS (Tensile) library.
libs="$ROCM/lib/rocblas/library"
if [ "$(ls "$libs" 2>/dev/null | grep -c gfx1250)" = 0 ]; then
  status rocblas_sgemm rejected "" "no gfx1250 kernels in $(readlink -f "$ROCM")/lib/rocblas/library (it has $(ls "$libs" | grep -oE 'gfx[0-9a-z]+' | sort -u | tr '\n' ' ' | sed 's/ $//'))"
else
  status rocblas_sgemm rejected "" "rjhip does not serve the rocBLAS module-loading API"
fi

python3 -I - "$OUT" "$CORPUS" "$RJHIP" <<'PY'
import hashlib, json, os, subprocess, sys
out, corpus, rjhip = sys.argv[1:4]
def rows_of(sub):
    rows = []
    for f in sorted(os.listdir(os.path.join(out, sub))):
        with open(os.path.join(out, sub, f)) as h:
            pid, st, cxx, why = h.read().rstrip("\n").split("\t")
        rows.append({"program": pid, "status": st, "compiler": cxx, "reason": why})
    return rows
rows = rows_of("status")
head = subprocess.run(["git", "-C", corpus, "rev-parse", "HEAD"], capture_output=True,
                      text=True).stdout.strip()
doc = {"schema": "rjisa-o3-corpus5-build/1", "corpus_commit": head, "programs": rows,
       "fallback_builds": rows_of("status-fallback"),
       "rjhip_library_sha256": hashlib.sha256(open(rjhip, "rb").read()).hexdigest(),
       "counts": {s: sum(r["status"] == s for r in rows) for s in ("built", "failed", "rejected")}}
with open(os.path.join(out, "build.json"), "w") as h:
    json.dump(doc, h, indent=1, sort_keys=True)
    h.write("\n")
print(json.dumps(doc["counts"]))
PY
