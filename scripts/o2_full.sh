#!/bin/bash
# SPDX-License-Identifier: MIT
# The full O2 region oracle (docs/machine.md, "O2 region oracle"), on nod: build the region
# recorder (oracle/region/build_rec.sh), record every case of tools/region/regions.py with every
# seed into oracle/region/records (manifest inventory/isa/cdna4/o2_manifest.json), check the
# records against the manifest and replay them on the wave machine with isatest_o2; every record
# must pass.
#   --fixtures   also re-record the committed fixtures (oracle/region/fixtures, the first seed)
#   --assemble   re-assemble the regions first (llvm-mc; inventory/isa/cdna4/o2_regions.json)
#
#   RJB          the pinned rocjitsu Release build (read-only)
#   O2REC_BUILD  recorder build directory (default ~/rjisa-builds/o2rec, the shared build, which
#                is refused unless O2REC_ALLOW_SHARED=1: the integrator; P171)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${O2REC_BUILD:=$HOME/rjisa-builds/o2rec}"
export RJB O2REC_BUILD PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
if [ "$(realpath -m "$O2REC_BUILD")" = "$(realpath -m "$HOME/rjisa-builds/o2rec")" ] &&
    [ "${O2REC_ALLOW_SHARED:-}" != 1 ]; then
  echo "o2_full.sh: ~/rjisa-builds/o2rec is the shared recorder build; set a private O2REC_BUILD" \
    "(or O2REC_ALLOW_SHARED=1)" >&2
  exit 1
fi
fixtures=0
for a in "$@"; do
  case "$a" in
    --fixtures) fixtures=1 ;;
    --assemble) python3 -I tools/region/gen.py assemble ;;
    *) echo "usage: $0 [--fixtures] [--assemble]"; exit 2 ;;
  esac
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }

replay() { # replay SET_FLAG RECORD_DIR MANIFEST
  rm -f "$tmp"/*.jsonl
  for f in "$2"/*.jsonl.gz; do
    gzip -dc "$f" > "$tmp/$(basename "$f" .gz)"
  done
  .lake/build/bin/isatest_o2 --manifest "$3" --results "$tmp/results.json" "$tmp"/*.jsonl
  python3 -I tools/region/gen.py check-results "$tmp/results.json" $1
}

step "build the region recorder"
oracle/region/build_rec.sh
lake build isatest_o2

step "record the full O2 corpus"
python3 -I tools/region/gen.py run
python3 -I tools/region/gen.py check
step "replay the full O2 corpus"
replay "" oracle/region/records inventory/isa/cdna4/o2_manifest.json

if [ $fixtures = 1 ]; then
  step "record and replay the O2 fixtures"
  python3 -I tools/region/gen.py run --fixtures
  python3 -I tools/region/gen.py check --fixtures
  replay --fixtures oracle/region/fixtures oracle/region/fixtures/manifest.json
fi

echo "PASSED: o2_full"
