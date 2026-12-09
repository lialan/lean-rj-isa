#!/bin/bash
# SPDX-License-Identifier: MIT
# O3 full check (on nod, on demand): rebuild the recorder, regenerate the fixture list, re-record
# every fixture twice and check
#   1. the deterministic fixtures: both runs and the committed recordings are identical;
#   2. the relational fixtures: each run equals its reference under the relational rules;
#   3. every recording of both runs passes its expected outcome and the upstream golden check.
# With --update the committed recordings and manifest are rewritten from a fresh run first (then
# checked as above); commit them with the recorder change that caused it.
#
#   RJ, RJB          the pinned rocjitsu source and Release build (read-only)
#   KERNELREC_BUILD  recorder build directory (default ~/rjisa-builds/kernelrec)
#   O3_JOBS          parallel recorder runs (default 8)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${KERNELREC_BUILD:=$HOME/rjisa-builds/kernelrec}"
: "${O3_JOBS:=8}"
export RJ RJB KERNELREC_BUILD PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
o3() { python3 -I tools/kernel/o3.py "$@"; }

step "build the recorder"
oracle/kernel/build.sh

step "fixture list"
o3 fixtures

if [ "${1:-}" = "--update" ]; then
  step "re-record the committed corpus"
  o3 record --jobs "$O3_JOBS"
fi

step "record twice"
o3 record --out "$tmp/a" --jobs "$O3_JOBS"
o3 record --out "$tmp/b" --jobs "$O3_JOBS"

step "deterministic fixtures: identical across runs and with the committed recordings"
mkdir "$tmp/committed"
for f in oracle/kernel/recordings/*.json.gz; do
  gzip -dc "$f" > "$tmp/committed/$(basename "$f" .gz)"
done
o3 same "$tmp/a" "$tmp/b"
o3 same "$tmp/committed" "$tmp/a"

step "relational fixtures"
o3 relational "$tmp/a"
o3 relational "$tmp/b"

step "expected outcomes of the fresh runs"
o3 outcomes "$tmp/a"
o3 outcomes "$tmp/b"

echo "PASSED: o3 full"
