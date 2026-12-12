#!/bin/bash
# SPDX-License-Identifier: MIT
# Automated gfx1250 region proofs (docs/auto.md), on nod. Reads only the tree:
#   1. cdna4 unchanged: export_lean.py --arch cdna4 gen --check and v6_report.py --arch cdna4
#      regenerate the gfx950 modules and reports/v6.md byte for byte;
#   2. build the automation layer (RjIsa/Logic/Cdna5/Auto, Export/Cdna5/Auto/Adapt, the memory
#      layer RjIsa/Logic/Cdna5/MemLift, Export/Cdna5/Mem, Export/Cdna5/Auto/Mem), and
#      auto5_lanes.py --check, auto5_salu.py --check: the mirror lemmas (Lanes.lean,
#      SaluLanes.lean) are byte-identical to a regeneration;
#   3. auto5.py gen --check: the generated goals, the proofs of the PROVED entries, the index and
#      the auto5 block of RjIsa.lean are byte-identical to a regeneration, auto5_v6.py --check:
#      so are the V6 kernels, and auto5_cover.py check: so are the VINT, SALU, VFP and VOPD slot
#      coverage (oracle/isadiff/cdna5/auto/coverage.json) and its instances (Smoke.lean), from
#      the recorded sample words;
#   4. build the generated proofs and the coverage instances (RjIsa.Logic.Export.Cdna5.Auto);
#   5. auto5.py prove over the whole manifest into a temporary status file: every entry has the
#      committed status and report line (PROVED, or the same FAILED reason), and the generated
#      modules are unchanged afterwards;
#   6. auto5.py negative: the mutated pairs are rj_isa_diff mismatches and their generated proofs
#      fail with a residual lane goal (a memory pair: the stored bytes); a goal over PreWait
#      without a wait's target fails
#      (waits_ok); the export refuses the mutated in-flight contracts;
#   7. the generated theorems, the coverage instances, the mirror lemmas, the family lemmas of
#      the SALU, select, compare, carry, VFP and VOPD families and of PERMLANE16/X16 with FI or
#      BOUND_CTRL (PermFb), the closer facts (BITOP3 with a zero C: Bitop2) and the in-flight,
#      wait and memory layers and the refinement layer over undefined inactive lanes
#      (Export/Cdna5/Auto/Undef) depend only on propext, Classical.choice and Quot.sound (a memory
#      goal's module has `goal_holds` only, an undef module `equivAtU`, `goal_holds` and
#      `keep_holds`); so do the permlane (SGPR and constant selectors,
#      with and without FI or BOUND_CTRL), S_MOVK_I32 and V_READFIRSTLANE_B32 family lemmas.
# The generated kernels run in scripts/ci_v5_cdna5.sh (scripts/v6_kernels5.sh, --check-kernels)
# and the generated theorems' V6 verdicts in its v6_report.py --arch cdna5 --check.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-6}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }

step "cdna4 unchanged (export_lean.py --arch cdna4 gen --check, v6_report.py --arch cdna4)"
python3 -I tools/isadiff/export_lean.py --arch cdna4 gen --check
python3 -I tools/v6_report.py --arch cdna4 --out "$tmp/v6.md" > /dev/null
cmp "$tmp/v6.md" reports/v6.md

step "build the automation layer"
lake build RjIsa.Logic.Cdna5.Auto.Tactic RjIsa.Logic.Cdna5.Auto.Describe \
  RjIsa.Logic.Export.Cdna5.Auto.Adapt RjIsa.Logic.Export.Cdna5.Auto.Inflight \
  RjIsa.Logic.Cdna5.Auto.MachineRel RjIsa.Logic.Cdna5.Auto.Wait \
  RjIsa.Logic.Cdna5.Auto.MachineWait \
  RjIsa.Logic.Export.Cdna5.Wait RjIsa.Logic.Export.Cdna5.Auto.Wait \
  RjIsa.Logic.Cdna5.MemLift.Compare RjIsa.Logic.Export.Cdna5.Mem \
  RjIsa.Logic.Export.Cdna5.Auto.Mem \
  RjIsa.Logic.Export.Cdna5.Undef RjIsa.Logic.Export.Cdna5.Auto.Undef
python3 -I tools/isadiff/auto5_lanes.py --check
python3 -I tools/isadiff/auto5_salu.py --check

step "regenerate the proofs, kernels and coverage" \
  "(auto5.py gen --check, auto5_v6.py --check, auto5_cover.py check)"
python3 -I tools/isadiff/auto5.py gen --check
python3 -I tools/isadiff/auto5_v6.py --check
python3 -I tools/isadiff/auto5_cover.py check

step "build the generated proofs"
lake build RjIsa.Logic.Export.Cdna5.Auto

step "rerun the generator over the manifest (auto5.py prove)"
gen=(RjIsa/Logic/Export/Cdna5/Auto RjIsa/Logic/Export/Cdna5/Auto.lean)
before=$(find "${gen[@]}" -type f -name '*.lean' -print0 | sort -z | xargs -0 sha256sum)
python3 -I tools/isadiff/auto5.py prove --out-status "$tmp/status.json"
python3 -I - "$tmp/status.json" oracle/isadiff/cdna5/auto/status.json <<'EOF'
import json
import sys
new, old = (json.load(open(p)) for p in sys.argv[1:3])
key = lambda s: {m: (v["status"], v["line"], v.get("forms"), v.get("assume"))
                 for m, v in s.items()}
bad = sorted(m for m in set(key(new)) | set(key(old)) if key(new).get(m) != key(old).get(m))
for m in bad:
    print(f"{m}: committed {key(old).get(m)}, rerun {key(new).get(m)}")
sys.exit(1 if bad else 0)
EOF
after=$(find "${gen[@]}" -type f -name '*.lean' -print0 | sort -z | xargs -0 sha256sum)
[ "$before" = "$after" ] || { echo "auto5.py prove changed the generated modules"; exit 1; }

step "negative checks (auto5.py negative)"
python3 -I tools/isadiff/auto5.py negative

step "axioms of the generated theorems, coverage instances, mirror and family lemmas, closer facts"
python3 -I - > "$tmp/Axioms.lean" <<'EOF'
import json
import re
import sys
sys.path.insert(0, "tools/isadiff")
from auto5_lanes import MIRROR_B, MIRROR_BL, MIRROR_T, MIRROR_U
m = json.load(open("oracle/isadiff/cdna5/auto/manifest.json"))["entries"]
s = json.load(open("oracle/isadiff/cdna5/auto/status.json"))
cov = json.load(open("oracle/isadiff/cdna5/auto/coverage.json"))
c = cov["classes"] + cov.get("salu_classes", []) + cov.get("vfp_classes", [])
mods = [e["module"] for e in m if s.get(e["module"], {}).get("status") == "PROVED"]
print("import RjIsa.Logic.Export.Cdna5.Auto")
print("import RjIsa.Logic.Export.Cdna5.Auto.Inflight")
print("import RjIsa.Logic.Cdna5.Auto.MachineRel")
print("import RjIsa.Logic.Cdna5.Auto.MachineWait")
print("import RjIsa.Logic.Export.Cdna5.Auto.Wait")
print("import RjIsa.Logic.Export.Cdna5.Auto.Mem")
print("import RjIsa.Logic.Cdna5.MemLift.Compare")
print("import RjIsa.Logic.Export.Cdna5.Auto.Undef")
for mod in mods:
    rel = ("machineRel",) if "assume" in s[mod] else ()
    thms = ("equivAt", "equiv", "machine", "goal_holds", "keep_holds") + rel
    if s[mod].get("kind") == "mem":
        thms = ("goal_holds",)
    if s[mod].get("kind") == "undef":
        thms = ("equivAtU", "goal_holds", "keep_holds")
    for t in thms:
        print(f"#print axioms RjIsa.Logic.Export.Cdna5.Auto.{mod}.{t}")
for e in c:
    if e["status"] == "covered":
        print(f"#print axioms RjIsa.Logic.Export.Cdna5.Auto.Smoke.c{e['cls']}")
for e in cov.get("vopd_slots", []):
    if e["status"] == "covered":
        print(f"#print axioms RjIsa.Logic.Export.Cdna5.Auto.Smoke.vopd{e['op']}")
for table in (MIRROR_U, MIRROR_B, MIRROR_BL, MIRROR_T):
    for lem, _ in table.values():
        print(f"#print axioms RjIsa.Logic.Cdna5.Auto.{lem}")
for f in ("Closer", "Salu", "SaluLanes", "Cnd", "Cmp", "Carry", "Vfp", "Vopd", "Bitop2",
          "PermFb"):
    text = open(f"RjIsa/Logic/Cdna5/Auto/{f}.lean").read()
    for t in re.findall(r"^theorem ([\w']+)", text, re.M):
        print(f"#print axioms RjIsa.Logic.Cdna5.Auto.{t}")
# The permlane (SGPR and constant selectors), S_MOVK_I32 and V_READFIRSTLANE_B32 families.
for f in ("Perm", "PermK", "PermFbK", "Movk", "ReadFirstLane"):
    text = open(f"RjIsa/Logic/Cdna5/Auto/{f}.lean").read()
    for t in re.findall(r"^theorem ([\w'?]+)", text, re.M):
        print(f"#print axioms RjIsa.Logic.Cdna5.Auto.{t}")
# The in-flight layer: the release-tolerant machine lift and the PreInflight adapters; the wait
# layer: the lifted program layer, its machine lift and the PreWait adapters; the memory layer:
# the machine steps of the loads and stores, the machine-level programs and the MemGoal adapter.
for path, ns in (("RjIsa/Logic/Cdna5/MachineLiftRel.lean", "RjIsa.Logic.Cdna5"),
                 ("RjIsa/Logic/Cdna5/Auto/MachineRel.lean", "RjIsa.Logic.Cdna5.Auto"),
                 ("RjIsa/Logic/Export/Cdna5/Inflight.lean", "RjIsa.Logic.Export.Cdna5"),
                 ("RjIsa/Logic/Export/Cdna5/Auto/Inflight.lean",
                  "RjIsa.Logic.Export.Cdna5.Auto"),
                 ("RjIsa/Logic/Cdna5/MachineLiftWait.lean", "RjIsa.Logic.Cdna5"),
                 ("RjIsa/Logic/Cdna5/Auto/Wait.lean", "RjIsa.Logic.Cdna5.Auto"),
                 ("RjIsa/Logic/Cdna5/Auto/MachineWait.lean", "RjIsa.Logic.Cdna5.Auto"),
                 ("RjIsa/Logic/Export/Cdna5/Wait.lean", "RjIsa.Logic.Export.Cdna5"),
                 ("RjIsa/Logic/Export/Cdna5/Auto/Wait.lean",
                  "RjIsa.Logic.Export.Cdna5.Auto"),
                 ("RjIsa/Logic/Cdna5/MemLift/Load.lean", "RjIsa.Logic.Cdna5.MemLift"),
                 ("RjIsa/Logic/Cdna5/MemLift/Machine.lean", "RjIsa.Logic.Cdna5.MemLift"),
                 ("RjIsa/Logic/Cdna5/MemLift/Store.lean", "RjIsa.Logic.Cdna5.MemLift"),
                 ("RjIsa/Logic/Cdna5/MemLift/StoreIssue.lean", "RjIsa.Logic.Cdna5.MemLift"),
                 ("RjIsa/Logic/Cdna5/MemLift/StoreBody.lean", "RjIsa.Logic.Cdna5.MemLift"),
                 ("RjIsa/Logic/Cdna5/MemLift/StoreMachine.lean", "RjIsa.Logic.Cdna5.MemLift"),
                 ("RjIsa/Logic/Cdna5/MemLift/Prog.lean", "RjIsa.Logic.Cdna5.MemLift"),
                 ("RjIsa/Logic/Cdna5/MemLift/Inst.lean", "RjIsa.Logic.Cdna5.MemLift"),
                 ("RjIsa/Logic/Cdna5/MemLift/Compare.lean", "RjIsa.Logic.Cdna5.MemLift"),
                 ("RjIsa/Logic/Export/Cdna5/Mem.lean", "RjIsa.Logic.Export.Cdna5"),
                 ("RjIsa/Logic/Export/Cdna5/Auto/Mem.lean", "RjIsa.Logic.Export.Cdna5.Auto"),
                 ("RjIsa/Logic/Export/Cdna5/Auto/Undef.lean",
                  "RjIsa.Logic.Export.Cdna5.Auto")):
    for t in re.findall(r"^theorem ([\w'.]+)", open(path).read(), re.M):
        print(f"#print axioms {ns}.{t}")
EOF
lake env lean "$tmp/Axioms.lean" > "$tmp/axioms.out" 2>&1
python3 -I - "$tmp/axioms.out" <<'EOF'
import re
import sys
out = open(sys.argv[1]).read()
ok = {"propext", "Classical.choice", "Quot.sound"}
found = re.findall(r"'([\w.]+)' depends on axioms: \[(.*?)\]", out, re.S)
none = re.findall(r"'([\w.]+)' does not depend on any axioms", out)
bad = [(n, a) for n, a in found if not {x.strip() for x in a.split(",")} <= ok]
for n, a in bad:
    print(f"{n} depends on {a}")
if "error" in out or not found:
    print(out[:2000])
    sys.exit(1)
print(f"{len(found) + len(none)} theorems, core axioms only" if not bad else "")
sys.exit(1 if bad else 0)
EOF
