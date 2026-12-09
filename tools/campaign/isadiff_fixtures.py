#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Snapshot rj_isa_diff's gfx950 fixture words into tools/campaign/isadiff_fixtures.json.

rj_isa_diff (fork branch users/lialan/rj/incremental-isa-diff) keeps its test fixtures as
assembled gfx950 word sequences in emulation/rocjitsu/tests/isa_diff/fixtures/fixtures.inc
(generated from fixtures.asm by regen_fixtures.sh). The campaign runs each sequence as a region
on the patched rocjitsu (suites.Isadiff); this tool reads the file (read-only) and writes the
names, words and assembly with the worktree's commit and the file's sha256.

  isadiff_fixtures.py [--worktree DIR] [--check]
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "isadiff_fixtures.json")
REL = "emulation/rocjitsu/tests/isa_diff/fixtures/fixtures.inc"


def parse(text):
    fixtures, asm = [], []
    for line in text.splitlines():
        if line.startswith("// ") and not line.startswith(("// Generated", "// Assembler", "// Target")):
            asm.append(line[3:])
            continue
        m = re.match(r"inline const std::vector<uint32_t> k_(\w+) = \{(.*)\};", line)
        if m:
            words = ["0x%08x" % int(w, 16) for w in m.group(2).split(",") if w.strip()]
            fixtures.append({"name": m.group(1), "words": words, "asm": asm})
            asm = []
        elif not line.strip():
            asm = []
    return fixtures


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--worktree", default=os.path.expanduser("~/workspace/rj-incremental-isa-diff-20261115"))
    ap.add_argument("--check", action="store_true", help="compare the snapshot with the worktree")
    a = ap.parse_args()
    path = os.path.join(a.worktree, REL)
    data = open(path, "rb").read()
    commit = subprocess.run(["git", "-C", a.worktree, "rev-parse", "HEAD"], capture_output=True,
                            text=True, check=True).stdout.strip()
    branch = subprocess.run(["git", "-C", a.worktree, "rev-parse", "--abbrev-ref", "HEAD"],
                            capture_output=True, text=True).stdout.strip()
    snap = {"schema": "lean-rj-isa/isadiff-fixtures/v1",
            "source": {"worktree": a.worktree.replace(os.path.expanduser("~"), "~"), "branch": branch,
                       "commit": commit, "file": REL, "sha256": hashlib.sha256(data).hexdigest(),
                       "assembler": "llvm-mc -triple=amdgcn-amd-amdhsa -mcpu=gfx950 (regen_fixtures.sh)"},
            "fixtures": parse(data.decode())}
    text = json.dumps(snap, indent=1) + "\n"
    if a.check:
        if open(OUT).read() != text:
            sys.exit("isadiff_fixtures: the snapshot differs from the worktree's fixtures.inc")
        print(f"isadiff_fixtures: {len(snap['fixtures'])} fixtures match {commit[:10]}")
        return
    with open(OUT, "w") as f:
        f.write(text)
    print(f"isadiff_fixtures: wrote {len(snap['fixtures'])} fixtures from {commit[:10]}")


if __name__ == "__main__":
    main()
