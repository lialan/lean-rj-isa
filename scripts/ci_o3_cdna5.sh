#!/bin/bash
# SPDX-License-Identifier: MIT
# gfx1250 O3 kernel oracle checks (docs/o3.md, "gfx1250"), run by scripts/ci.sh (on nod); no
# recording (tools/o3/o3_cdna5.py record re-records, docs/o3.md):
#   1. the committed recordings (oracle/kernel/recordings5) match their manifest
#      (inventory/isa/cdna5/o3_manifest.json) and fixture list (o3_fixtures.json); the corpus
#      identity is the digest of the manifest's identity, whose tool, recorder-source, config and
#      target fields match the tree; every recording carries the corpus identity, its fixture id
#      and its summary;
#   2. the check refuses a replaced recording.
# The kernelrec5 recorder is a separate program (oracle/kernel/cdna5): the cdna4 recorder, its
# sources and recordings are untouched (scripts/ci_o3.sh checks them).
#
#   RJ  the pinned rocjitsu source (its gfx1250 config)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
export RJ PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
rec=oracle/kernel/recordings5
o3() { python3 -I tools/o3/o3_cdna5.py "$@"; }

step "gfx1250 O3 recordings vs manifest and fixture list"
o3 check

step "gfx1250 O3 check refuses a replaced recording"
mkdir "$tmp/swap"
cp $rec/*.json.gz "$tmp/swap/"
first=$(ls $rec/*.json.gz | head -1)
second=$(ls $rec/*.json.gz | sed -n 2p)
cp "$second" "$tmp/swap/$(basename "$first")"
if o3 check --records "$tmp/swap" > "$tmp/swap.log" 2>&1; then
  echo "o3_cdna5.py check accepted a replaced recording"
  exit 1
fi
grep -q "sha256 differs" "$tmp/swap.log"

echo "PASSED: o3_cdna5"
