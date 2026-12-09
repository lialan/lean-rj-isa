#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Tamper with one isatest_atomic shard, for the negative checks of scripts/ci_atomic.sh.

  tamper.py corpus IN OUT   the first record carries another corpus identity
  tamper.py result IN OUT   the last case of the first admitted record has another result

Usage: tamper.py {corpus,result} IN OUT
"""

import json
import sys


def main():
    mode, src, dst = sys.argv[1:4]
    lines = open(src).read().splitlines()
    for i, line in enumerate(lines):
        r = json.loads(line)
        if mode == "corpus":
            r["corpus"] = "0" * len(r["corpus"])
        elif r.get("admitted") and r.get("n"):
            last = r["cases"][-1]
            r["cases"] = r["cases"][:-1] + ("0" if last != "0" else "1")
        else:
            continue
        lines[i] = json.dumps(r, separators=(",", ":"))
        break
    else:
        sys.exit(f"tamper.py: nothing to tamper with in {src}")
    with open(dst, "w") as f:
        f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
