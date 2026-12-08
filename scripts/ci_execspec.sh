#!/bin/bash
# SPDX-License-Identifier: MIT
# ExecSpec checks (run on nod): regenerate every committed ExecSpec output (records, shape
# census, arithmetic routing matrix) into a temporary directory and require byte-identical files,
# re-check every record against the pinned source (render_cpp.py), and run the seeded-fault
# round-trip test.
#
#   RJ     emulation/rocjitsu of the pinned rocm-systems checkout
#   RJB    the full pinned rocjitsu build (compile_commands.json); read-only
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
export RJ RJB

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "== $*"; }
same() {
  if ! cmp -s "$1" "$2"; then
    echo "$1 differs from a fresh regeneration:"
    diff "$1" "$2" | head -20
    exit 1
  fi
}

for dir in inventory/isa/*/; do
  arch=$(basename "$dir")
  [ -f "inventory/isa/$arch/execspec.jsonl" ] || continue
  step "execspec $arch: regenerate and compare"
  python3 -I tools/execspec/extract.py --arch "$arch" --out "$tmp"
  same "inventory/isa/$arch/execspec.jsonl" "$tmp/inventory/isa/$arch/execspec.jsonl"
  same "reports/isa/${arch}_shapes.md" "$tmp/reports/isa/${arch}_shapes.md"
  step "execspec $arch: render every record and compare with the pinned source"
  python3 -I tools/execspec/render_cpp.py --arch "$arch"
done

for dir in inventory/isa/*/; do
  arch=$(basename "$dir")
  [ -f "inventory/isa/$arch/arith_routes.jsonl" ] || continue
  step "arith routes $arch: regenerate and compare"
  python3 -I tools/execspec/routes.py --arch "$arch" --out "$tmp"
  same "inventory/isa/$arch/arith_routes.jsonl" "$tmp/inventory/isa/$arch/arith_routes.jsonl"
  same "reports/isa/${arch}_arith_routes.md" "$tmp/reports/isa/${arch}_arith_routes.md"
done

step "execspec round trip: seeded faults"
python3 -I tools/execspec/test_roundtrip.py --arch cdna4

echo "PASSED: execspec"
