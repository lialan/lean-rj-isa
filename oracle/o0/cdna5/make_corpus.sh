#!/bin/bash
# SPDX-License-Identifier: MIT
# Regenerate the gfx1250 (rocjitsu cdna5) O0 decoder corpus (oracle/o0/corpus/cdna5) from the
# pinned native build, on nod: build the probe, generate the inputs, run the probe, split the
# records into per-category shards and write manifest.json. Deterministic: a rerun reproduces the
# shards byte for byte.
#
#   RJ             emulation/rocjitsu of the pinned rocm-systems checkout (read-only)
#   RJB            the pinned rocjitsu Release build (read-only); RJB/kernels feeds the kernel category
#   AMDISA_PYTHON  python of the amdisa virtual environment (gen_inputs.py reads the amdisa IR)
#   O0_BUILD       probe build directory (default ~/rjisa-builds/o0-cdna5)
#
# Usage: make_corpus.sh            regenerate oracle/o0/corpus/cdna5 and its manifest
#        make_corpus.sh --check    regenerate into a temporary directory and require the
#                                  committed shards byte for byte (nothing is written)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
corpus=$here/../corpus/cdna5
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${AMDISA_PYTHON:=$HOME/venv-amdisa-gen/bin/python3}"
: "${O0_BUILD:=$HOME/rjisa-builds/o0-cdna5}"
export RJ RJB O0_BUILD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

"$here/build.sh"
"$AMDISA_PYTHON" -I "$here/gen_inputs.py" "$RJ" "$tmp/inputs.txt" "$RJB/kernels"
"$O0_BUILD/probe" < "$tmp/inputs.txt" > "$tmp/out.jsonl"
if [ "${1:-}" = --check ]; then
  python3 -I "$here/../corpus.py" --arch cdna5 compare "$corpus" "$tmp/out.jsonl"
  exit
fi
python3 -I "$here/../corpus.py" --arch cdna5 split "$tmp/out.jsonl" "$corpus"
python3 -I "$here/../corpus.py" --arch cdna5 manifest "$corpus" "$repo" "$RJ" "$O0_BUILD/probe" "$RJB/kernels"
