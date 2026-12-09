#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check isatest_o1 results for the U-MFMA classes (generalizes tools/pilot/check_o1_pilot.py).

  check_o1_mfma.py [--full] [--table] [--records DIR --evidence OUT] RESULTS.json...

RESULTS are `isatest_o1 --results` files (summed when several). Requires, for the classes assigned
MFMA in inventory/isa/cdna4/families.json: no failure and no gap (the family has no modeled gap),
and every class with the `mfma` budget (tools/isarec/budgets/mfma.json) passing at the callback
and the issue boundary in each of the semantics modes 0, 1, 2, 3 and 7. With --full (the full
corpus) every MFMA class must also pass at the callback boundary in every mode and at the issue
boundary in modes 3 and 7.

Prints totals per shape (dense, sparse or block-scaled, by M x N) and, with --table, one line per
class with the passing records per boundary and mode. With --evidence OUT (only with --full), a
passing run also writes the tools/isa_status.py evidence rows (one per class, boundary and mode;
control case `corpus`), with the native outcomes read from the MFMA record shards in --records DIR.
Exit status 1 when a check fails.
"""

import argparse
import collections
import glob
import gzip
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
INV = os.path.join(ROOT, "inventory", "isa", "cdna4")
BUDGETS = os.path.join(ROOT, "tools", "isarec", "budgets", "mfma.json")
MODES = (0, 1, 2, 3, 7)
BOUNDARIES = ("callback", "issue")
PROOFS = ("V1 RjIsa/Verify/ExecMfma.lean: classes_frame, mfma_unchanged, mfma_inactive, "
          "mfma_scc_vcc_exec, mfma_eq_slice, execDense_lanes")
POLICY = ("exact, except words holding a free NaN element: the lean-rj-arith MFMA output's "
          "allowed set per register (Glue/Mfma.lean regLaneOk)")


def native_outcomes(records):
    """(class, boundary, mode) -> native outcomes (`success` or the execution error kind)."""
    out = collections.defaultdict(set)
    for p in sorted(glob.glob(os.path.join(records, "MFMA-*.jsonl.gz"))):
        with gzip.open(p, "rt") as f:
            for line in f:
                r = json.loads(line)
                err = r["effects"]["exec_error"]
                out[(r["class"], r["boundary"], r["mode"])].add("success" if err == "none" else err)
    return out


def write_evidence(path, records, cells, budget):
    """cells: (class, boundary, mode) -> (passing records, corpus identities)."""
    with open(os.path.join(ROOT, "inventory", "upstream.lock.json")) as f:
        pin = json.load(f)["rocm_systems"]["commit"]
    native = native_outcomes(records)
    out = []
    for (cls, b, mode), (n, corpus) in sorted(cells.items()):
        out.append({
            "pin": pin, "arch": "cdna4", "class_id": cls, "path": "execute_impl", "mode": mode,
            "control_case": "corpus", "oracle_boundary": f"O1:{b}",
            "native_outcome": ",".join(sorted(native[(cls, b, mode)])),
            "coverage": {"corpus": sorted(corpus), "budget": ["mfma"] if cls in budget else []},
            "comparison_policy": POLICY, "proof_status": PROOFS, "status": "passing",
            "records": n,
        })
    with open(path, "w") as f:
        for row in out:
            f.write(json.dumps(row, sort_keys=True) + "\n")
    print(f"wrote {len(out)} evidence rows to {path}")


def load():
    fam = json.load(open(os.path.join(INV, "families.json")))["classes"]
    ids = sorted(int(k) for k, v in fam.items() if v == "MFMA")
    names = {}
    for line in open(os.path.join(INV, "forms.jsonl")):
        r = json.loads(line)
        if r["id"] in ids:
            names[r["id"]] = r["mnemonic"]
    budget = {int(k) for k, v in json.load(open(BUDGETS)).items() if "mfma" in v}
    return ids, names, budget


def shape(mnemonic):
    kind = ("scale" if mnemonic.startswith("V_MFMA_SCALE") else
            "sparse" if mnemonic.startswith("V_SMFMAC") else "dense")
    m = re.search(r"_(\d+)X(\d+)X\d+", mnemonic)
    return f"{kind} {m.group(1)}x{m.group(2)}"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--table", action="store_true")
    ap.add_argument("--records", help="record shards for the native outcomes of --evidence")
    ap.add_argument("--evidence", help="write the isa_status.py evidence rows here")
    ap.add_argument("results", nargs="+")
    a = ap.parse_args()
    if bool(a.evidence) != bool(a.records) or (a.evidence and not a.full):
        ap.error("--evidence needs --records and --full")
    ids, names, budget = load()
    failures = 0
    rows, gaps, corpus = {}, {}, collections.defaultdict(set)
    for p in a.results:
        r = json.load(open(p))
        failures += r["failures"]
        for k, v in r.get("forms", {}).items():
            row = rows.setdefault(k, {})
            corpus[k].add(r["corpus_identity"])
            for verdict, n in v.items():
                row[verdict] = row.get(verdict, 0) + n
        for k, n in r.get("gaps", {}).items():
            gaps[k] = gaps.get(k, 0) + n
    bad = [f"{failures} failures"] if failures else []
    by_shape, evidence = {}, {}
    for cls in ids:
        tot = by_shape.setdefault(shape(names[cls]), {"classes": 0})
        tot["classes"] += 1
        cells = []
        for b in BOUNDARIES:
            for m in MODES:
                k = f"{cls} {b} m{m}"
                v = rows.get(k, {})
                for verdict, n in v.items():
                    tot[f"{b} m{m} {verdict}"] = tot.get(f"{b} m{m} {verdict}", 0) + n
                    if verdict != "pass" and n:
                        bad.append(f"class {cls} {b} mode {m}: {n} {verdict}")
                need = cls in budget or (a.full and (b == "callback" or m in (3, 7)))
                if need and v.get("pass", 0) == 0:
                    bad.append(f"class {cls} {b} mode {m}: no passing record ({v})")
                if v.get("pass", 0):
                    evidence[(cls, b, m)] = (v["pass"], corpus[k])
                cells.append(str(v.get("pass", 0)))
        if a.table:
            mark = "*" if cls in budget else " "
            print(f"{cls:4d}{mark} {names[cls]:36s} callback {' '.join(cells[:5]):18s} "
                  f"issue {' '.join(cells[5:])}")
    mfma = {str(c) for c in ids}
    for k, n in sorted(gaps.items()):
        if k.split(":")[0] in mfma:
            bad.append(f"unexpected gap {k}: {n}")
    for key, tot in sorted(by_shape.items()):
        print(f"{key}: {json.dumps(tot, sort_keys=True)}")
    if a.evidence and not bad:
        write_evidence(a.evidence, a.records, evidence, budget)
    for b in bad:
        print("FAIL", b)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
