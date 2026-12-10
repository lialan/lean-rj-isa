#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Negative probes for the Lean cdna5 O2 record check (`isatest_o2 --arch cdna5 --parse-only`,
RjIsaTest/O2/Cdna5Record.lean).

Usage: gen_cdna5_probes.py SHARDS_DIR OUT_DIR

SHARDS_DIR holds the decompressed shards of a cdna5 manifest. For every probe, OUT_DIR/<probe>/
gets a copy of every shard with one record altered (the first record the probe applies to), and
one line `<probe> TAB <text the replay must report>` is printed. `scripts/ci_o2_cdna5.sh` runs the
replay on each copy: it must fail and report that text. Not part of the corpus identity.
"""
import json
import os
import sys


def has_steps(j):
    return bool(j["steps"])


def has_cluster(j):
    return "cluster" in j


def has_submit(j):
    return "multicast" in j and bool(j["multicast"]["submits"])


def any_record(_j):
    return True


def setp(path, value):
    def f(j):
        o = j
        for k in path[:-1]:
            o = o[k]
        o[path[-1]] = value
    return f


def delp(path):
    def f(j):
        o = j
        for k in path[:-1]:
            o = o[k]
        del o[path[-1]]
    return f


def first_step(f):
    return lambda j: f(j["steps"][0])


def diff_unchanged_m0(j):
    j["diff"]["frame"]["m0"] = j["pre"]["frame"]["m0"]


def post_pc(j):
    pc = int(j["post"]["frame"]["pc"], 16)
    j["post"]["frame"]["pc"] = "0x%016x" % (pc ^ 4)


def flags(j):
    j["flags"] = "0x%016x" % (int(j["flags"], 16) ^ 0x10000)


# name, applies to, mutation, text the replay must report
PROBES = [
    ("corpus", any_record, setp(["corpus"], "0" * 32), "corpus identity"),
    ("arch", any_record, delp(["arch"]), "record architecture (none) on a cdna5 manifest"),
    ("extra_key", any_record, setp(["extra"], 1), "record keys"),
    ("boundary", any_record, setp(["boundary"], "issue"), "boundary is not region"),
    ("outcome", any_record, setp(["outcome"], "done"), "outcome done"),
    ("effects_key", any_record, delp(["effects", "detail"]), "effects keys"),
    ("load_mismatch", any_record, setp(["effects", "load_mismatch"], "s0"), "load mismatched"),
    ("env_clock", any_record, setp(["env", "shader_cycles"], ["0x0000000000000001"]),
     "env carries clock values"),
    ("flags", any_record, flags, "arithmetic flags"),
    ("post_side", any_record, post_pc, "post side differs"),
    ("diff", any_record, diff_unchanged_m0, "full-state diff differs"),
    ("mem_key", any_record, delp(["mem", "script"]), "mem keys"),
    ("release", any_record, lambda j: j["releases"].append({"step": 0, "counter": "vmcnt2"}),
     "counter vmcnt2"),
    ("step_key", has_steps, first_step(setp(["extra"], 0)), "step keys"),
    ("step_wait", has_steps, first_step(lambda s: s["wait"].pop()), "step wait counters: 9"),
    ("step_mode", has_steps, first_step(setp(["mode"], "0xf0")), "does not render back"),
    ("cluster_only", has_cluster, delp(["multicast"]), "record keys"),
    ("cluster_key", has_cluster, delp(["cluster", "deliver"]), "cluster keys"),
    ("submit_key", has_submit, delp(["multicast", "submits", 0, "payload"]),
     "multicast.submits keys"),
]


def main():
    src, out = sys.argv[1], sys.argv[2]
    shards = sorted(f for f in os.listdir(src) if f.endswith(".jsonl"))
    data = {f: open(os.path.join(src, f)).read().splitlines() for f in shards}
    for name, applies, mutate, want in PROBES:
        done = False
        d = os.path.join(out, name)
        os.makedirs(d)
        for f in shards:
            lines = []
            for line in data[f]:
                if not done and line:
                    j = json.loads(line)
                    if applies(j):
                        mutate(j)
                        line = json.dumps(j, separators=(",", ":"))
                        done = True
                lines.append(line)
            with open(os.path.join(d, f), "w") as fh:
                fh.write("\n".join(lines) + "\n")
        if not done:
            sys.exit(f"probe {name}: no record applies")
        print(f"{name}\t{want}")


if __name__ == "__main__":
    main()
