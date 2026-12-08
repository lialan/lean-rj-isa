#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Write a copy of a rocjitsu config whose compute units select an execution backend.

  config_with_backend.py CONFIG OUT BACKEND

Adds (or replaces) the compute unit config entry {"key": "execution_backend", "value": BACKEND}
in every component of type compute_unit (ffi/patches/0001-lean-execution-backend.patch).
"""

import json
import sys


def walk(x, backend):
    n = 0
    if isinstance(x, dict):
        if x.get("type") == "compute_unit":
            cfg = [e for e in x.get("config", []) if e.get("key") != "execution_backend"]
            cfg.append({"key": "execution_backend", "value": backend})
            x["config"] = cfg
            n += 1
        for v in x.values():
            n += walk(v, backend)
    elif isinstance(x, list):
        for v in x:
            n += walk(v, backend)
    return n


def main():
    src, out, backend = sys.argv[1:4]
    with open(src) as f:
        cfg = json.load(f)
    n = walk(cfg, backend)
    if not n:
        sys.exit(f"config_with_backend: {src} has no compute_unit component")
    with open(out, "w") as f:
        json.dump(cfg, f, indent=1)
        f.write("\n")
    print(f"config_with_backend: {n} compute unit group(s) -> execution_backend={backend}: {out}")


if __name__ == "__main__":
    main()
