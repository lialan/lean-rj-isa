#!/bin/bash
# SPDX-License-Identifier: MIT
# Atomic semantics checks (docs/atomic.md), run by scripts/ci.sh (on nod); no corpus generation
# (scripts/atomic_full.sh is the on-demand full check):
#   1. the committed direct-oracle manifest (inventory/isa/cdna4/atomic_manifest.json) matches the
#      tree: generator, harness sources, plan, seed, cited upstream sources, rocjitsu build id,
#      compiler and flags;
#   2. the committed fixtures (oracle/atomic/fixtures) match their manifest, shard by shard;
#   3. isatest_atomic replays every fixture case bit for bit;
#   4. isatest_atomic refuses a record of another corpus identity, and reports a changed result
#      as a mismatch;
#   5. the memory-corpus cross-check (tools/atomic/memcheck.py) of the committed O1 memory
#      fixtures (oracle/isarec/fixtures/mem) replays with no mismatch.
#
#   RJ            emulation/rocjitsu of the pinned rocm-systems checkout
#   RJB           the pinned rocjitsu Release build (read-only)
#   ATOMIC_BUILD  harness build directory (optional; its build.json saves rehashing RJB)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
export RJ RJB PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fix=oracle/atomic/fixtures
exe=.lake/build/bin/isatest_atomic
# replay LOG MANIFEST SHARD...: run isatest_atomic, print its summary, fail on any mismatch.
replay() {
  local log=$1 man=$2
  shift 2
  if ! $exe --manifest "$man" "$@" > "$log"; then
    grep -E '^(records|mismatch)' "$log" | head -20
    exit 1
  fi
  tail -1 "$log"
}

step "atomic corpus manifest vs tree"
python3 -I tools/atomic/gen.py check --manifest-only

step "atomic fixtures vs their manifest"
python3 -I tools/atomic/gen.py check --manifest $fix/manifest.json --records $fix

step "atomic fixture replay (isatest_atomic)"
lake build isatest_atomic
mkdir "$tmp/fx"
for f in $fix/*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/fx/$(basename "$f" .gz)"
done
replay "$tmp/fx.log" $fix/manifest.json "$tmp"/fx/*.jsonl

step "isatest_atomic refuses another corpus identity and reports a changed result"
for t in corpus result; do
  mkdir "$tmp/$t"
  cp "$tmp"/fx/*.jsonl "$tmp/$t/"
  python3 -I tools/atomic/tamper.py "$t" "$tmp/fx/ADD.jsonl" "$tmp/$t/ADD.jsonl"
  if $exe --manifest $fix/manifest.json "$tmp/$t"/*.jsonl > "$tmp/$t.log" 2>&1; then
    echo "isatest_atomic accepted a tampered $t"
    exit 1
  fi
done
grep -q "corpus identity" "$tmp/corpus.log"
grep -q "^mismatch: " "$tmp/result.log"

step "memory-corpus cross-check of the O1 memory fixtures"
python3 -I tools/atomic/memcheck.py --records oracle/isarec/fixtures/mem \
  --manifest oracle/isarec/fixtures/mem/manifest.json --out "$tmp/mem"
for f in "$tmp"/mem/*.jsonl.gz; do
  gzip -d "$f"
done
replay "$tmp/mem.log" "$tmp/mem/manifest.json" "$tmp"/mem/*.jsonl

echo "PASSED: atomic"
