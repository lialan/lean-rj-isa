#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the counters of an FFI run report (docs/ffi.md, "Reports").

  check_ffi_report.py REPORT [EXPR...] [--all-not-covered] [--modes M,...]

REPORT is a Level A report (RJISA_LEVELA_REPORT) or a Level B report (RJISA_FFI_REPORT). Each
EXPR compares one value of the report's `totals` with a number: `name==N`, `name>=N` or
`name>N`. --all-not-covered requires every executed class to have been answered "not covered"
or run natively by a guard (Level B). --modes requires the report's mode list. Prints the totals;
exit status 1 when a check fails.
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
    a = ap.parse_intermixed_args()
    with open(a.report) as f:
        r = json.load(f)
    t = r["totals"]
    bad = []
    for e in a.exprs:
        m = re.fullmatch(r"(\w+)(==|>=|>)(\d+)", e)
        if not m:
            sys.exit(f"check_ffi_report: cannot parse '{e}'")
        k, op, n = m.group(1), m.group(2), int(m.group(3))
        v = t.get(k)
        ok = v is not None and {"==": v == n, ">=": v >= n, ">": v > n}[op]
        if not ok:
            bad.append(f"{k} = {v}, expected {op} {n}")
    if a.all_not_covered:
        for row in r["per_class"]:
            if row["not_covered"] + row["guard"] != row["calls"]:
                bad.append(f"class {row['class']}: {row['calls']} calls, {row['not_covered']} not "
                           f"covered, {row['guard']} guarded")
    if a.modes is not None and r.get("modes") != a.modes.split(","):
        bad.append(f"modes {r.get('modes')}, expected {a.modes.split(',')}")
    print(f"{a.report}: {json.dumps(t)}")
    for b in bad:
        print("FAIL", b)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
