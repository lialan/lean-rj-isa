#!/bin/bash
# SPDX-License-Identifier: MIT
# cdna5 WMMA/SWMMAC and VOPD checks (unit p8-wmma), run by scripts/ci.sh (on nod). Fast: committed
# fixtures only; the full-corpus replay is `python3 -I tools/o1_cdna5/o1.py family WMMA|VOPD
# --evidence --require-pass`.
#   1. tools/exec_gen/wmma.py --check: RjIsa/Exec/Families/Cdna5/Gen/Wmma.lean is what the
#      generator emits from the inventory and the lean-rj-arith Wmma1250/IntegerMatrix mirrors;
#      with the rocjitsu tree ($RJ) also the static diagnostic flags of every WMMA constructor;
#   2. tools/exec_gen/mfma.py --check: the cdna4 MFMA output is unchanged, byte for byte;
#   3. the lemmas and guards build (RjIsa.Verify.Cdna5Wmma, RjIsa.Verify.Cdna5Vopd);
#   4. the cdna5 O1 fixture shards of both families replay with isatest_o1_cdna5: no failure,
#      every WMMA/VOPD class with a fixture record passes, and every gap is a decided gap of
#      inventory/isa/cdna5/evidence/config/{wmma,vopd}.json.
#
#   RJ    the pinned rocjitsu source tree (read-only, optional)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
o1() { python3 -I tools/o1_cdna5/o1.py "$@"; }

step "generated WMMA forms are up to date (tools/exec_gen/wmma.py --check)"
if [ -d "$RJ" ]; then
  python3 -I tools/exec_gen/wmma.py --check --rj "$RJ"
else
  python3 -I tools/exec_gen/wmma.py --check
fi

step "cdna4 MFMA forms unchanged (tools/exec_gen/mfma.py --check)"
python3 -I tools/exec_gen/mfma.py --check

step "WMMA and VOPD lemmas and guards"
lake build RjIsa.Verify.Cdna5Wmma RjIsa.Verify.Cdna5Vopd

step "cdna5 O1 replay of the WMMA and VOPD fixtures"
lake build isatest_o1_cdna5
o1 run --corpus fixtures --family WMMA --family VOPD --no-build --out "$tmp/fx" \
  > "$tmp/fx.log" || { cat "$tmp/fx.log"; exit 1; }
grep "^replayed\|^records" "$tmp/fx.log"
python3 -I -c '
import collections, json, re, sys
res = json.load(open(sys.argv[1]))
pats = []
for f in ("wmma", "vopd"):
    pats += [d["match"] for d in
             json.load(open(f"inventory/isa/cdna5/evidence/config/{f}.json")).get("decided_gaps", [])]
fams = json.load(open("inventory/isa/cdna5/families.json"))["classes"]
mine = {int(c) for c, f in fams.items() if f in ("WMMA", "VOPD")}
seen = collections.defaultdict(collections.Counter)
for k, v in res.get("forms", {}).items():
    seen[int(k.split(" ")[0])].update(v)
bad = [f"class {c}: {dict(v)}" for c, v in sorted(seen.items())
       if c in mine and (v.get("fail") or v.get("error") or not v.get("pass"))]
bad += [f"{k}: open gap {r}" for k, rs in res.get("cell_gaps", {}).items() for r in rs
        if not any(re.search(p, r) for p in pats)]
print("\n".join(bad) if bad else
      f"fixtures: {len([c for c in seen if c in mine])} WMMA/VOPD classes pass, gaps decided")
sys.exit(1 if bad else 0)
' "$tmp/fx/results.json"

echo "PASSED: cdna5_wmma"
