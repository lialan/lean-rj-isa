#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check isatest_o1 results for the U-MFMA classes (generalizes tools/pilot/check_o1_pilot.py).

  check_o1_mfma.py [--full] [--table] RESULTS.json...

RESULTS are `isatest_o1 --results` files (summed when several). Requires, for the classes assigned
MFMA in inventory/isa/cdna4/families.json: no failure and no gap (the family has no modeled gap),
and every class with the `mfma` budget (tools/isarec/budgets/mfma.json) passing at the callback
and the issue boundary in each of the semantics modes 0, 1, 2, 3 and 7. With --full (the full
corpus) every MFMA class must also pass at the callback boundary in every mode and at the issue
boundary in modes 3 and 7.

Prints totals per shape (dense, sparse or block-scaled, by M x N) and, with --table, one line per
class with the passing records per boundary and mode. Exit status 1 when a check fails.
"""

import argparse
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
INV = os.path.join(ROOT, "inventory", "isa", "cdna4")
BUDGETS = os.path.join(ROOT, "tools", "isarec", "budgets", "mfma.json")
MODES = (0, 1, 2, 3, 7)
BOUNDARIES = ("callback", "issue")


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
    ap.add_argument("results", nargs="+")
    a = ap.parse_args()
    ids, names, budget = load()
    failures = 0
    rows, gaps = {}, {}
    for p in a.results:
        r = json.load(open(p))
        failures += r["failures"]
        for k, v in r.get("forms", {}).items():
            row = rows.setdefault(k, {})
            for verdict, n in v.items():
                row[verdict] = row.get(verdict, 0) + n
        for k, n in r.get("gaps", {}).items():
            gaps[k] = gaps.get(k, 0) + n
    bad = [f"{failures} failures"] if failures else []
    by_shape = {}
    for cls in ids:
        tot = by_shape.setdefault(shape(names[cls]), {"classes": 0})
        tot["classes"] += 1
        cells = []
        for b in BOUNDARIES:
            for m in MODES:
                v = rows.get(f"{cls} {b} m{m}", {})
                for verdict, n in v.items():
                    tot[f"{b} m{m} {verdict}"] = tot.get(f"{b} m{m} {verdict}", 0) + n
                for verdict in ("fail", "gap"):
                    if v.get(verdict, 0):
                        bad.append(f"class {cls} {b} mode {m}: {v[verdict]} {verdict}")
                need = cls in budget or (a.full and (b == "callback" or m in (3, 7)))
                if need and v.get("pass", 0) == 0:
                    bad.append(f"class {cls} {b} mode {m}: no passing record ({v})")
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
    for b in bad:
        print("FAIL", b)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
