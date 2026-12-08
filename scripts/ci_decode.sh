#!/bin/bash
# SPDX-License-Identifier: MIT
# Decoder checks, run by scripts/ci.sh (on nod):
#   1. the generated decode tables (RjIsa/Decode/Gen) equal a fresh tools/amdisa_lean/emit.py run;
#   2. the O0 corpus manifest (oracle/o0/corpus/manifest.json) matches the tree: generator,
#      probe, emitter, decoder modules, comparator, upstream inputs, shard counts and hashes;
#   3. decode_replay agrees with every native record of every shard;
#   4. seeded tamperings (records, shards, manifest, sources, each compared observation) are
#      each rejected by the manifest check or by the replay;
#   5. the probe, rebuilt against the pinned rocjitsu build and rerun on regenerated inputs,
#      reproduces the committed shards byte for byte (oracle/o0/make_corpus.sh --check).
#      O0_NATIVE=0 skips this step.
#
#   RJ             emulation/rocjitsu of the pinned rocm-systems checkout
#   RJB            the pinned rocjitsu Release build (read-only)
#   AMDISA_PYTHON  python of the amdisa virtual environment
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${AMDISA_PYTHON:=$HOME/venv-amdisa-gen/bin/python3}"
export RJ RJB AMDISA_PYTHON PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }

step "decode tables: regenerate RjIsa/Decode/Gen and compare"
mkdir "$tmp/gen"
"$AMDISA_PYTHON" -I tools/amdisa_lean/emit.py "$RJ" "$tmp/gen" inventory/isa/cdna4/forms.jsonl
if ! diff -r -x __pycache__ RjIsa/Decode/Gen "$tmp/gen" > "$tmp/gen.diff"; then
  echo "RjIsa/Decode/Gen differs from a fresh emitter run:"
  head -20 "$tmp/gen.diff"
  exit 1
fi

step "O0 corpus: manifest identity"
python3 -I oracle/o0/corpus.py check oracle/o0/corpus . "$RJ"

step "O0 corpus: replay every record"
lake build decode_replay
for f in oracle/o0/corpus/*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/$(basename "$f" .gz)"
done
.lake/build/bin/decode_replay "$tmp"/*.jsonl

step "O0 corpus: tampering self-test"
python3 -I oracle/o0/corpus.py selftest oracle/o0/corpus . "$RJ" .lake/build/bin/decode_replay

if [ "${O0_NATIVE:-1}" = 1 ]; then
  step "O0 corpus: native regeneration (probe rebuilt against RJB)"
  O0_BUILD="$tmp/o0" oracle/o0/make_corpus.sh --check
fi

echo "PASSED: decode"
