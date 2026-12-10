#!/bin/bash
# SPDX-License-Identifier: MIT
# cdna5 (gfx1250) memory checks of MEM_VDS, MEM_SMEM, MEM_VBUFFER and the cdna5 issue boundary
# (RjIsa/Mem/Cdna5), run by scripts/ci.sh on nod:
#   1. RjIsa/Exec/Families/Cdna5/{MemVds,MemSmem,MemVbuffer}.lean are what
#      tools/mem/gen_mem_forms_cdna5.py generates from the pinned execute bodies, and
#      RjIsa/Mem/Cdna5/Gen/Meta.lean is what tools/mem/gen_mem_meta_cdna5.py generates;
#   2. cdna4 is unchanged: tools/mem/gen_mem_meta.py (whose parser the cdna5 generator reuses)
#      still generates RjIsa/Mem/Gen/Cdna4Meta.lean byte for byte;
#   3. the table check detects a seeded wrong arm (an element size);
#   4. the memory fixtures of the three families (oracle/isarec/fixtures/cdna5/mem) replay with
#      isatest_o1_mem_cdna5 and every record passes at the callback and the issue boundaries.
# The full memory corpus replay is `tools/o1_cdna5/o1.py family MEM_VDS|MEM_SMEM|MEM_VBUFFER`.
#
#   RJ    emulation/rocjitsu of the pinned rocm-systems checkout
#   RJB   the pinned rocjitsu Release build (read-only)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
export RJB PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fams="MEM_VDS MEM_SMEM MEM_VBUFFER"

step "cdna5 memory family tables and issue metadata are generated"
python3 -I tools/mem/gen_mem_forms_cdna5.py "$RJ" --check
python3 -I tools/mem/gen_mem_meta_cdna5.py "$RJ" --check

step "cdna4 memory metadata unchanged"
python3 -I tools/mem/gen_mem_meta.py "$RJ" --check

step "table check detects a seeded wrong arm"
s=$tmp/seed
mkdir -p "$s/tools/mem" "$s/inventory/isa/cdna5" "$s/RjIsa/Exec/Families/Cdna5"
cp tools/mem/gen_mem_forms_cdna5.py "$s/tools/mem/"
cp inventory/isa/cdna5/families.json inventory/isa/cdna5/forms.jsonl "$s/inventory/isa/cdna5/"
cp RjIsa/Exec/Families/Cdna5/MemVds.lean RjIsa/Exec/Families/Cdna5/MemSmem.lean \
  RjIsa/Exec/Families/Cdna5/MemVbuffer.lean "$s/RjIsa/Exec/Families/Cdna5/"
sed -i 's/"ds_add_u32" (Vds.data false 4 1 /"ds_add_u32" (Vds.data false 2 1 /' \
  "$s/RjIsa/Exec/Families/Cdna5/MemVds.lean"
grep -q '"ds_add_u32" (Vds.data false 2 1 ' "$s/RjIsa/Exec/Families/Cdna5/MemVds.lean"
if python3 -I "$s/tools/mem/gen_mem_forms_cdna5.py" "$RJ" --check > "$tmp/seed.log"; then
  echo "gen_mem_forms_cdna5.py --check accepted a seeded wrong arm"
  exit 1
fi
grep -q "MemVds.lean is stale" "$tmp/seed.log"

step "build isatest_o1_mem_cdna5"
lake build isatest_o1_mem_cdna5

step "cdna5 memory fixtures pass at the callback and issue boundaries"
fa=()
for f in $fams; do fa+=(--family "$f"); done
python3 -I tools/o1_cdna5/o1.py run --corpus mem-fixtures "${fa[@]}" --no-build \
  --out "$tmp/fixtures" > "$tmp/fixtures.log" || { cat "$tmp/fixtures.log"; exit 1; }
python3 -I -c '
import json, sys
r = json.load(open(sys.argv[1]))
n, v = r["records"], r["verdicts"]
want = {"callback:pass": n, "issue:pass": n}
print(f"records {n}, verdicts {v}")
sys.exit(0 if n and v == want and not r["failures"] and not r["gaps"] else 1)
' "$tmp/fixtures/results.json"

echo "PASSED: cdna5_mem1"
