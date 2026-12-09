#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Write a tampered copy of a decompressed launch record (scripts/ci_launch.sh negative controls).

  tamper.py KIND IN OUT

KIND: sgpr (flip bit 0 of SGPR 0 of the last wave), vgpr (flip bit 0 of v0 lane 63 of the last
wave), exec, memory (flip bit 0 of the last byte of the last recorded page), kernarg (flip bit 0
of the last kernarg byte), wave (drop the last wave), outcome (report another load outcome).
Every kind must make isatest_launch report a mismatch.
"""

import json
import sys


def flip_hex(h, nibble_from_end=1):
    digits = list(h)
    i = len(digits) - nibble_from_end
    digits[i] = "%x" % (int(digits[i], 16) ^ 1)
    return "".join(digits)


def set_sparse(entries, key, width):
    for e in entries:
        if e[:-1] == key:
            e[-1] = "0x%0*x" % (width, int(e[-1], 16) ^ 1)
            return
    entries.append(key + ["0x%0*x" % (width, 1)])


def main():
    kind, src, dst = sys.argv[1:4]
    with open(src) as f:
        rec = json.load(f)
    launch = rec["launch"]
    waves = launch.get("waves", [])
    if kind == "sgpr":
        set_sparse(waves[-1]["sgprs"], [0], 8)
    elif kind == "vgpr":
        set_sparse(waves[-1]["vgprs"], [0, 63], 8)
    elif kind == "exec":
        waves[-1]["exec"] = flip_hex(waves[-1]["exec"])
    elif kind == "memory":
        rec["memory"][-1]["bytes"] = flip_hex(rec["memory"][-1]["bytes"])
    elif kind == "kernarg":
        launch["kernarg"]["bytes"] = flip_hex(launch["kernarg"]["bytes"])
    elif kind == "wave":
        waves.pop()
    elif kind == "outcome":
        ld = launch["load"]
        invalid = ld["outcome"] == "invalid executable"
        ld["outcome"] = "no gfx950 code object" if invalid else "invalid executable"
    else:
        sys.exit(f"tamper: unknown kind {kind}")
    with open(dst, "w") as f:
        json.dump(rec, f)


if __name__ == "__main__":
    main()
