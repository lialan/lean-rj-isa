#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Write a tampered copy of a decompressed gfx1250 launch record (scripts/ci_launch_cdna5.sh
negative controls for the gfx1250 fields isatest_launch compares).

  tamper5.py KIND IN OUT

KIND: ttmp8 (flip bit 25 of TTMP8, the wave index, of the last wave), ttmp6 (flip bit 0 of TTMP6,
the cluster-local x, of the last wave), rank (add 1 to the last wave's cluster rank), scratch
(flip bit 11 of the last wave's FLAT_SCRATCH), lane31 (flip bit 0 of v0 lane 31 of the last
wave), wait12 (lower the last wave's KMcnt target), cluster (add 1 to the dispatch's cluster x),
aperture (flip bit 48 of the last wave's shared aperture base).
Every kind must make isatest_launch report a mismatch.
"""

import json
import sys


def flip(h, bit):
    width = len(h) - 2
    return "0x%0*x" % (width, int(h, 16) ^ (1 << bit))


def main():
    kind, src, dst = sys.argv[1:4]
    with open(src) as f:
        rec = json.load(f)
    launch = rec["launch"]
    wave = launch["waves"][-1] if launch.get("waves") else None
    if kind == "ttmp8":
        wave["ttmps"][8] = flip(wave["ttmps"][8], 25)
    elif kind == "ttmp6":
        wave["ttmps"][6] = flip(wave["ttmps"][6], 0)
    elif kind == "rank":
        wave["cluster_rank"] += 1
    elif kind == "scratch":
        wave["scratch"]["flat_scratch"] = flip(wave["scratch"]["flat_scratch"], 11)
    elif kind == "lane31":
        for e in wave["vgprs"]:
            if e[:2] == [0, 31]:
                e[2] = flip(e[2], 0)
                break
        else:
            wave["vgprs"].append([0, 31, "0x00000001"])
    elif kind == "wait12":
        wave["wait_target_gfx12"][1] -= 1
    elif kind == "cluster":
        launch["dispatches"][0]["cluster"][0] += 1
    elif kind == "aperture":
        sc = wave["scratch"]
        sc["shared_aperture_base"] = flip(sc["shared_aperture_base"], 48)
    else:
        sys.exit(f"tamper5: unknown kind {kind}")
    with open(dst, "w") as f:
        json.dump(rec, f)


if __name__ == "__main__":
    main()
