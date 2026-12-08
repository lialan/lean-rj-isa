#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the counters of an FFI run report (docs/ffi.md, "Reports").

  check_ffi_report.py REPORT [EXPR...] [--all-not-covered] [--modes M,...]
                     [--class NAME:EXPR ...]

REPORT is a Level A report (RJISA_LEVELA_REPORT) or a Level B report (RJISA_FFI_REPORT). Each
EXPR compares one value of the report's `totals` with a number: `name==N`, `name>=N` or
`name>N`. --all-not-covered requires every executed class to have been answered "not covered"
or run natively by a guard (Level B). --class NAME:EXPR compares one counter of the per-class
row of class NAME (a class the run did not execute has every counter 0). --modes requires the
report's mode list. Prints the totals and the rows of the --class classes; exit status 1 when a
check fails.
"""

import argparse
import json
import re
import sys


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("report")
    ap.add_argument("exprs", nargs="*")
    ap.add_argument("--all-not-covered", action="store_true")
    ap.add_argument("--modes")
    ap.add_argument("--class", dest="classes", action="append", default=[])
    a = ap.parse_intermixed_args()
    with open(a.report) as f:
        r = json.load(f)
    t = r["totals"]
    bad = []

    def compare(where, values, e):
        m = re.fullmatch(r"(\w+)(==|>=|>)(\d+)", e)
        if not m:
            sys.exit(f"check_ffi_report: cannot parse '{e}'")
        k, op, n = m.group(1), m.group(2), int(m.group(3))
        v = values.get(k)
        ok = v is not None and {"==": v == n, ">=": v >= n, ">": v > n}[op]
        if not ok:
            bad.append(f"{where}{k} = {v}, expected {op} {n}")

    for e in a.exprs:
        compare("", t, e)
    rows = {row["class"]: row for row in r.get("per_class", [])}
    shown = []
    for ce in a.classes:
        name, sep, e = ce.partition(":")
        if not sep:
            sys.exit(f"check_ffi_report: cannot parse --class '{ce}'")
        row = rows.get(name)
        if row is None:
            row = {"class": name, "calls": 0, "guard": 0, "not_covered": 0, "model_gap": 0,
                   "served": 0, "effect_unsupported": 0, "shadow_compared": 0,
                   "shadow_mismatched": 0}
        if name not in shown:
            shown.append(name)
        compare(f"class {name}: ", row, e)
    if a.all_not_covered:
        for row in r["per_class"]:
            if row["not_covered"] + row["guard"] != row["calls"]:
                bad.append(f"class {row['class']}: {row['calls']} calls, {row['not_covered']} not "
                           f"covered, {row['guard']} guarded")
    if a.modes is not None and r.get("modes") != a.modes.split(","):
        bad.append(f"modes {r.get('modes')}, expected {a.modes.split(',')}")
    print(f"{a.report}: {json.dumps(t)}")
    for name in shown:
        row = rows.get(name, {})
        print(f"  {name}: " + json.dumps({k: v for k, v in row.items()
                                          if k not in ("class", "class_id", "covered")}))
    for b in bad:
        print("FAIL", b)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
