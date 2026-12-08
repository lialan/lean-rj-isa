#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Refresh the preserved O1 records (oracle/pilot/o1/*.jsonl) after the corpus identity changed.

Each preserved record is a copy of a committed fixture record (oracle/isarec/fixtures/<shard>.gz,
same file stem). The copy is replaced by the fixture record with the same class, index, control
and seed. Any difference other than the `corpus` field is refused: the record itself changed,
and the preserved replay must be reviewed by hand.

usage: refresh_preserved.py [--check]
"""
import glob
import gzip
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PRESERVED = os.path.join(ROOT, "oracle/pilot/o1")
FIXTURES = os.path.join(ROOT, "oracle/isarec/fixtures")


def key(r):
    return (r["class"], r["index"], r["control"], r["seed"])


def main():
    check = "--check" in sys.argv[1:]
    stale = 0
    for path in sorted(glob.glob(os.path.join(PRESERVED, "*.jsonl"))):
        shard = os.path.join(FIXTURES, os.path.basename(path) + ".gz")
        with gzip.open(shard, "rt") as f:
            fixture = {key(json.loads(l)): l for l in f if l.strip()}
        out = []
        with open(path) as f:
            for n, line in enumerate(f, 1):
                if not line.strip():
                    continue
                old = json.loads(line)
                new_line = fixture.get(key(old))
                if new_line is None:
                    sys.exit(f"{path}:{n}: no fixture record {key(old)} in {shard}")
                new = json.loads(new_line)
                a = {k: v for k, v in old.items() if k != "corpus"}
                b = {k: v for k, v in new.items() if k != "corpus"}
                if a != b:
                    sys.exit(f"{path}:{n}: record {key(old)} changed beyond its corpus identity; "
                             "review the preserved replay by hand")
                stale += old["corpus"] != new["corpus"]
                out.append(new_line if new_line.endswith("\n") else new_line + "\n")
        if not check:
            with open(path, "w") as f:
                f.writelines(out)
    if check and stale:
        sys.exit(f"{stale} preserved record(s) carry a stale corpus identity; run {sys.argv[0]}")
    print(f"preserved O1 records: {'check' if check else 'refresh'} ok ({stale} stale)")


if __name__ == "__main__":
    main()
