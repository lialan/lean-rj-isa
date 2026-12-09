#!/bin/bash
# SPDX-License-Identifier: MIT
# Full performance measurement (tools/perf/README.md), on nod; not part of scripts/ci.sh. Builds
# the Lean library and the bench, then runs tools/perf/perf.py profile, e2e, bench and report:
# writes inventory/isa/cdna4/perf.json and reports/perf.md, then regenerates
# reports/isa/status.md (its Lean/native column).
#
#   RJ, RJB            pinned rocjitsu source and Release build (read-only)
#   RJISA_FFI_BUILD    rocjitsu built with ffi/patches and this checkout's adapter
#                      (default ~/rjisa-builds/ffi-p6-perf; ffi/build_rocjitsu.sh)
#   RJISA_PERF_OUT     measurement directory (default ~/rjisa-builds/perf)
#   RJISA_PERF_CPU     CPU the timed processes are pinned to (default 6)
#   RJISA_PERF_REPS    end-to-end repetitions per mode (default 3)
set -euo pipefail
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$ROOT"
: "${RJ:?set RJ to the pinned rocjitsu source}"
: "${RJB:?set RJB to the pinned rocjitsu Release build}"
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
out=${RJISA_PERF_OUT:-$HOME/rjisa-builds/perf}
reps=${RJISA_PERF_REPS:-3}
mkdir -p "$out"

lake build RjIsaFfi:shared
lake build rjisa_bench
python3 -I tools/perf/perf.py profile --out "$out"
python3 -I tools/perf/perf.py e2e --out "$out" --reps "$reps"
python3 -I tools/perf/perf.py bench --out "$out"
python3 -I tools/perf/perf.py report --out "$out"
python3 -I tools/isa_status.py
python3 -I tools/perf/perf.py check
