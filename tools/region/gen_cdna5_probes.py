#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Negative probes for the Lean cdna5 O2 replay (`isatest_o2 --arch cdna5`, RjIsaTest/O2): the
record check (Cdna5Record.lean: identity, shape, round trip) and the machine comparison
(Cdna5Replay.lean: steps with the setreg latch and MODE, executed instructions, outcome, state,
effects, counts, the global, FLAT, scratch and tensor DMA memory, and the run before the pending
gap).

Usage: gen_cdna5_probes.py SHARDS_DIR OUT_DIR

SHARDS_DIR holds the decompressed fixture shards (inventory/isa/cdna5/o2_fixtures). For every
probe, OUT_DIR/<probe>/ gets a copy of every shard with one record altered (the first record the
probe applies to), and one line `<probe> TAB <text the replay must report>` is printed.
`scripts/ci_o2_cdna5.sh` replays each copy: exactly one record must fail, reporting that text.
Not part of the corpus identity.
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


def region(name):
    return lambda j: j["region"] == name


def no_m0_write(name):
    return lambda j: j["region"] == name and "m0" not in j["diff"]["frame"]


def traps(j):
    return j["effects"]["trap_entries"] > 0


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


def xor_hex(path, bits, width):
    def f(j):
        o = j
        for k in path[:-1]:
            o = o[k]
        o[path[-1]] = "0x%0*x" % (width, int(o[path[-1]], 16) ^ bits)
    return f


def add(path, n):
    def f(j):
        o = j
        for k in path[:-1]:
            o = o[k]
        o[path[-1]] += n
    return f


def m0_post(j):
    v = "0x%08x" % (int(j["pre"]["frame"]["m0"], 16) ^ 1)
    j["post"]["frame"]["m0"] = v
    j["diff"]["frame"]["m0"] = v


def flip_hex_digit(path):
    """Flip the first hex digit of a byte string."""
    def f(j):
        o = j
        for k in path[:-1]:
            o = o[k]
        v = o[path[-1]]
        o[path[-1]] = "%x" % (int(v[0], 16) ^ 1) + v[1:]
    return f


def add_cluster(j):
    j["cluster"] = {"rank": 0, "size": 1, "deliver": [0]}
    j["multicast"] = {"targets_calls": [], "submits": [], "deliveries": [], "held_at_end": 0}


def pending_cluster(j):
    """A multicast record in a cluster of several workgroups (the pending gap)."""
    return j["region"] == "cluster_deferred" and j["cluster"]["size"] > 1


def nop_first(j):
    """Run an s_nop before the region's first instruction: the gap moves to step 1."""
    j["words"].insert(0, "0xbf800000")


def first_hazard(j):
    for s in j["steps"]:
        if s["hazard"]:
            s["hazard"] = False
            return
    raise SystemExit("probe step_hazard: no step with the latch set")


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
    # the machine comparison (records that pass, or are pending, unaltered)
    ("m_step_pc", region("alu_straight"), xor_hex(["steps", 0, "pc"], 4, 16), "fail: steps[0]"),
    ("m_step_mode", region("setreg_banks"), xor_hex(["steps", 0, "mode"], 0x1000, 8),
     "fail: steps[0]"),
    ("m_step_hazard", region("setreg_hazard"), first_hazard, "fail: steps["),
    ("m_executed", region("alu_straight"), setp(["executed", 0, 2], "s_bogus"),
     "fail: executed[0]"),
    ("m_outcome", region("alu_straight"), setp(["outcome"], "budget"),
     "fail: outcome: want budget got halted"),
    ("m_state", no_m0_write("alu_straight"), m0_post, "fail: state: frame"),
    ("m_effects", traps, add(["effects", "trap_entries"], 1), "fail: effects.trap_entries"),
    ("m_fetches", region("alu_straight"), add(["fetches"], 1), "fail: fetches: want"),
    ("m_aperture", region("alu_straight"), add(["aperture_violations"], 1),
     "fail: aperture_violations: want 1 got 0"),
    ("m_accesses", region("smem"), xor_hex(["accesses", 0, "addr"], 8, 16), "fail: accesses[0]."),
    ("m_pages_touched", region("smem"), setp(["pages_touched"], []), "fail: pages_touched"),
    ("m_pages", region("buffer"), flip_hex_digit(["pages", 0, "bytes"]),
     "fail: pages: final bytes differ"),
    ("m_lds", region("lds"), flip_hex_digit(["lds", 0, "bytes"]), "fail: lds: final bytes differ"),
    ("m_multicast", region("alu_straight"), add_cluster, "fail: multicast: want"),
    ("m_global_pages", region("global_rw"), flip_hex_digit(["pages", 0, "bytes"]),
     "fail: pages: final bytes differ"),
    ("m_flat_accesses", region("flat_rw"), xor_hex(["accesses", 0, "addr"], 8, 16),
     "fail: accesses[0]."),
    ("m_scratch_pages", region("scratch"), flip_hex_digit(["pages", 0, "bytes"]),
     "fail: pages: final bytes differ"),
    ("m_tensor_lds", region("tensor"), flip_hex_digit(["lds", 0, "bytes"]),
     "fail: lds: final bytes differ"),
    ("m_prefix_step", pending_cluster, nop_first, "fail: steps before the pending gap[0]"),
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
