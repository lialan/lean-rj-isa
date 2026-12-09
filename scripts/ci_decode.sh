#!/bin/bash
# SPDX-License-Identifier: MIT
# Decoder checks, run by scripts/ci.sh (on nod), for the gfx950 (cdna4) and gfx1250 (cdna5)
# decoders:
#   1. the generated decode tables (RjIsa/Decode/Gen) equal fresh tools/amdisa_lean/emit.py and
#      emit_cdna5.py runs;
#   2. each O0 corpus manifest (oracle/o0/corpus/manifest.json, oracle/o0/corpus/cdna5/
#      manifest.json) matches the tree: generator, probe, emitter, decoder modules, comparator,
#      upstream inputs, shard counts and hashes;
#   3. decode_replay (cdna4) and decode_replay_cdna5 agree with every native record of every shard;
#   4. seeded tamperings (records, shards, manifest, sources, each compared observation) are
#      each rejected by the manifest check or by the replay;
#   5. the probes, rebuilt against the pinned rocjitsu build and rerun on regenerated inputs,
#      reproduce the committed shards byte for byte (make_corpus.sh --check).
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

step "decode tables: regenerate RjIsa/Decode/Gen (cdna4, cdna5) and compare"
mkdir "$tmp/gen"
"$AMDISA_PYTHON" -I tools/amdisa_lean/emit.py "$RJ" "$tmp/gen" inventory/isa/cdna4/forms.jsonl
"$AMDISA_PYTHON" -I tools/amdisa_lean/emit_cdna5.py "$RJ" "$tmp/gen" inventory/isa/cdna5/forms.jsonl
if ! diff -r -x __pycache__ RjIsa/Decode/Gen "$tmp/gen" > "$tmp/gen.diff"; then
  echo "RjIsa/Decode/Gen differs from fresh emitter runs:"
  head -20 "$tmp/gen.diff"
  exit 1
fi

lake build decode_replay decode_replay_cdna5

# corpus check: ARCH CORPUS_DIR REPLAY_EXE MAKE_CORPUS
corpus_checks() {
  local arch=$1 corpus=$2 exe=$3 make=$4
  step "O0 corpus ($arch): manifest identity"
  python3 -I oracle/o0/corpus.py --arch "$arch" check "$corpus" . "$RJ"

  step "O0 corpus ($arch): replay every record"
  mkdir "$tmp/$arch"
  for f in "$corpus"/*.jsonl.gz; do
    gzip -dc "$f" > "$tmp/$arch/$(basename "$f" .gz)"
  done
  "$exe" "$tmp/$arch"/*.jsonl

  step "O0 corpus ($arch): tampering self-test"
  python3 -I oracle/o0/corpus.py --arch "$arch" selftest "$corpus" . "$RJ" "$exe"

  if [ "${O0_NATIVE:-1}" = 1 ]; then
    step "O0 corpus ($arch): native regeneration (probe rebuilt against RJB)"
    O0_BUILD="$tmp/o0-$arch" "$make" --check
  fi
}

corpus_checks cdna4 oracle/o0/corpus .lake/build/bin/decode_replay oracle/o0/make_corpus.sh
corpus_checks cdna5 oracle/o0/corpus/cdna5 .lake/build/bin/decode_replay_cdna5 \
  oracle/o0/cdna5/make_corpus.sh

echo "PASSED: decode"
