#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Write a copy of a rocjitsu config whose compute units select an execution backend.

  config_with_backend.py CONFIG OUT BACKEND [--set KEY=VALUE ...]

Adds (or replaces) the compute unit config entry {"key": "execution_backend", "value": BACKEND}
in every component of type compute_unit (ffi/patches/0001-lean-execution-backend.patch); BACKEND
`-` leaves the backend unset. Each --set adds (or replaces) another compute unit entry, for
example `--set arithmetic_semantics=loose`.
"""

import argparse
import json
import sys


def walk(x, entries):
    n = 0
    if isinstance(x, dict):
        if x.get("type") == "compute_unit":
            cfg = [e for e in x.get("config", []) if e.get("key") not in entries]
            cfg += [{"key": k, "value": v} for k, v in entries.items()]
            x["config"] = cfg
            n += 1
        for v in x.values():
            n += walk(v, entries)
    elif isinstance(x, list):
        for v in x:
            n += walk(v, entries)
    return n


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("config")
    ap.add_argument("out")
    ap.add_argument("backend")
    ap.add_argument("--set", dest="sets", action="append", default=[], metavar="KEY=VALUE")
    a = ap.parse_args()
    entries = {}
    if a.backend != "-":
        entries["execution_backend"] = a.backend
    for kv in a.sets:
        k, sep, v = kv.partition("=")
        if not sep or not k:
            sys.exit(f"config_with_backend: cannot parse --set '{kv}'")
        entries[k] = v
    with open(a.config) as f:
        cfg = json.load(f)
    n = walk(cfg, entries)
    if not n:
        sys.exit(f"config_with_backend: {a.config} has no compute_unit component")
    with open(a.out, "w") as f:
        json.dump(cfg, f, indent=1)
        f.write("\n")
    shown = ", ".join(f"{k}={v}" for k, v in entries.items())
    print(f"config_with_backend: {n} compute unit group(s) -> {shown}: {a.out}")


if __name__ == "__main__":
    main()
