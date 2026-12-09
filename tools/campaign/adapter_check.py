#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Adapter completeness (plan §4 Phase 5 item 1; docs/campaign.md "Adapter completeness").

Reads, without changing them, the generated adapter table (ffi/rocjitsu/cdna4_adapter_table.inc),
the ExecSpec (inventory/isa/cdna4/execspec.jsonl), the form inventory (forms.jsonl) and the
class status (isa_status.json), and checks that
  - the table has one row per cdna4 class, ids 0..N-1, with the inventory's class, mnemonic and
    encoding;
  - every operand an ExecSpec body uses (the `impl` record of the class) is one of the row's
    gathered operands, and every ExecSpec modifier record (DPP/SDWA bodies) has its class in the
    table;
  - every class the inventory marks as a memory form is a row (the memory-request handoff runs
    for whatever class Lean answers with a memory effect, ffi/rocjitsu/lean_mem_cdna4.cpp).
It lists the adapter inputs that are still maintained by hand rather than generated from
ExecSpec. `report.py build` stores the result in campaign.json (`adapter`).

  adapter_check.py            print the result (exit 1 when a check fails)
"""

import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.realpath(os.path.join(HERE, "..", ".."))
TABLE = "ffi/rocjitsu/cdna4_adapter_table.inc"
ROW = re.compile(r'^RJISA_CDNA4_CLASS\((\d+), (\w+), "([^"]*)", "([^"]*)", (\d+), (\d+), (\d+), (\d+), '
                 r'"([^"]*)", "([^"]*)", "([^"]*)"\)$')

# Adapter inputs written by hand, not generated from ExecSpec (path:line at the pinned head of
# this checkout; plan §4 Phase 5 item 1 wants the adapter generated from ExecSpec).
HAND = [
    {"what": "the class table's source: tools/ffi/gen_adapter.py generates it from forms.jsonl, not "
             "from execspec.jsonl", "where": "tools/ffi/gen_adapter.py:3,30",
     "pattern": ("tools/ffi/gen_adapter.py", r'FORMS = "inventory/isa/cdna4/forms.jsonl"')},
    {"what": "the one-word encodings and the implied-literal encodings (base words and literal "
             "of a class)", "where": "tools/ffi/gen_adapter.py:26-27",
     "pattern": ("tools/ffi/gen_adapter.py", r"^ONE_WORD = ")},
    {"what": "the native guard of a callback (ScopedOperandDelegate, memory destination out of "
             "range), copied from execute_with_backend", "where": "ffi/rocjitsu/lean_backend_cdna4.cpp",
     "pattern": ("ffi/rocjitsu/lean_backend_cdna4.cpp", r"rj::ScopedOperandDelegate::active\(\)")},
    {"what": "the VOP e32 test and the DPP/SDWA extension-word test (src0 249/250) of the literal "
             "rule", "where": "ffi/rocjitsu/lean_backend_cdna4.cpp",
     "pattern": ("ffi/rocjitsu/lean_backend_cdna4.cpp", r"is_vop_e32\(")},
    {"what": "the register batch of a request (wire version 4): the registers rocjitsu's "
             "Operand::to_register_ref names for the decoded operands, not the locations ExecSpec's "
             "bodies read (no GPR-index offset, no selectors 104/105, no MFMA/AccVGPR fields below "
             "256: the batch misses tools/campaign/triage.json lists)",
     "where": "ffi/rocjitsu/lean_backend_cdna4.cpp",
     "pattern": ("ffi/rocjitsu/lean_backend_cdna4.cpp", r"^void gather_operand\(")},
    {"what": "the vector-memory request fields (checked against RjIsaTest/O1/MemCompare.lean by "
             "tools/ffi/check_mem_schema.py, not generated)", "where": "ffi/include/rjisa_wire.hpp",
     "pattern": ("ffi/include/rjisa_wire.hpp", r"kVectorMemFields")},
]


def line_of(rel, pattern):
    try:
        for i, line in enumerate(open(os.path.join(ROOT, rel)), 1):
            if re.search(pattern, line):
                return i
    except OSError:
        return None
    return None


def check():
    rows = []
    for line in open(os.path.join(ROOT, TABLE)):
        m = ROW.match(line.strip())
        if m:
            g = m.groups()
            rows.append({"id": int(g[0]), "class": g[1], "mnemonic": g[2], "encoding": g[3],
                         "base_words": int(g[4]), "implied_literal": int(g[5]),
                         "outs": [x for x in g[8].split(",") if x], "ins": [x for x in g[9].split(",") if x]})
    forms = [json.loads(x) for x in open(os.path.join(ROOT, "inventory/isa/cdna4/forms.jsonl"))]
    spec = [json.loads(x) for x in open(os.path.join(ROOT, "inventory/isa/cdna4/execspec.jsonl"))]
    status = json.load(open(os.path.join(ROOT, "inventory/isa/cdna4/isa_status.json")))
    bad = []
    n = len(forms)
    if [r["id"] for r in rows] != list(range(n)):
        bad.append(f"table ids are not 0..{n - 1} ({len(rows)} rows)")
    byid = {r["id"]: r for r in rows}
    for f in forms:
        r = byid.get(f["id"])
        if r is None:
            continue
        if (r["class"], r["mnemonic"], r["encoding"]) != (f["class"], f["mnemonic"], f["encoding"]):
            bad.append(f"row {f['id']}: {r['class']} {r['mnemonic']} {r['encoding']} vs forms "
                       f"{f['class']} {f['mnemonic']} {f['encoding']}")
    impl = {s["id"]: s for s in spec if s["body"] == "impl"}
    if sorted(impl) != list(range(n)):
        bad.append(f"ExecSpec has {len(impl)} impl bodies for {n} classes")
    operand_diff = []
    for cid, s in impl.items():
        r = byid.get(cid)
        if r is None:
            bad.append(f"ExecSpec class {cid} {s['class']} has no table row")
            continue
        if s["class"] != r["class"]:
            bad.append(f"row {cid}: {r['class']} vs ExecSpec {s['class']}")
        # ExecSpec names the operands its extracted body uses (none for hand-written or helper
        # bodies); each must be one the adapter gathers.
        missing = sorted(set(s["operands"]) - set(r["outs"] + r["ins"]))
        if missing:
            operand_diff.append({"id": cid, "class": r["class"], "execspec": s["operands"],
                                 "table": r["outs"] + r["ins"], "missing": missing})
    modifiers = [s for s in spec if s["body"] == "modifier"]
    for s in modifiers:
        if s["id"] not in byid:
            bad.append(f"ExecSpec modifier body of class {s['id']} has no table row")
    mem = [c for c in status["classes"] if c["family"].startswith("U-MEM")]
    hand = []
    for h in HAND:
        rel, pat = h["pattern"]
        ln = line_of(rel, pat)
        hand.append({"what": h["what"], "where": f"{rel}:{ln}" if ln else h["where"]})
    return {"rows": len(rows), "classes": n, "digest_line": next(
                (x.strip() for x in open(os.path.join(ROOT, TABLE)) if "TABLE_DIGEST" in x), None),
            "execspec_impl": len(impl), "execspec_modifier": len(modifiers),
            "operand_differences": operand_diff, "memory_classes": len(mem),
            "memory_classes_in_table": sum(1 for c in mem if c["id"] in byid),
            "hand_maintained": hand, "problems": bad}


def main():
    r = check()
    print(f"adapter_check: {r['rows']} rows for {r['classes']} classes; ExecSpec {r['execspec_impl']} "
          f"impl + {r['execspec_modifier']} modifier bodies; {len(r['operand_differences'])} classes "
          f"whose ExecSpec body uses an operand the table does not gather; {r['memory_classes']} "
          f"memory classes")
    for d in r["operand_differences"][:20]:
        print(f"  operands of {d['id']} {d['class']}: ExecSpec uses {d['missing']}, not gathered "
              f"(table {d['table']})")
    for h in r["hand_maintained"]:
        print(f"  by hand: {h['where']}: {h['what']}")
    for b in r["problems"]:
        print(f"adapter_check: {b}", file=sys.stderr)
    sys.exit(1 if r["problems"] else 0)


if __name__ == "__main__":
    main()
