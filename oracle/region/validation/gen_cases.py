#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate the oracle O2 port-validation cases.

  gen_cases.py --assemble [--llvm-mc PATH] [--objcopy PATH]   regions.s -> regions.json
  gen_cases.py                                               regions.json -> cases/*.json

Assembling needs LLVM and runs once; the recorded words in regions.json are the region input from
then on. Case inputs are deterministic: each register and memory value comes from a fixed edge-value
sweep (zero, +-1, INT_MIN/MAX, NaN, infinities, denormals, f16 specials) followed by values drawn from
random.Random(<case name>).
"""
import argparse
import json
import os
import random
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
LANES = 64
PC = 0x4000
AGPR = 256

EDGE32 = [
    0x00000000, 0x00000001, 0xFFFFFFFF, 0x80000000, 0x7FFFFFFF, 0x7FC00000, 0x7F800001,
    0xFFC00000, 0x7F800000, 0xFF800000, 0x00000001, 0x807FFFFF, 0x3F800000, 0xBF800000,
    0x00800000, 0x7F7FFFFF, 0x3C003C00, 0x7E007C00, 0x0001FC00, 0x80008000, 0x0000001F,
    0x00000020, 0x00000021, 0x4B000000, 0xCF000000, 0x40490FDB,
]


def assemble(llvm_mc, objcopy):
    src = open(os.path.join(HERE, "regions.s")).read().splitlines()
    sections, cur = [], None
    for line in src:
        m = re.match(r"^=== (\S+) (\S+)$", line)
        if m:
            cur = {"name": m.group(1), "processor": m.group(2), "source": []}
            sections.append(cur)
        elif cur is not None and line.strip() and not line.startswith("#"):
            cur["source"].append(line)
    version = subprocess.run([llvm_mc, "--version"], capture_output=True, text=True).stdout
    version = next((l.strip() for l in version.splitlines() if "version" in l.lower()), "?")
    out = {"assembler": version, "pc": hex(PC), "regions": {}}
    with tempfile.TemporaryDirectory() as tmp:
        for s in sections:
            asm, obj, binf = (os.path.join(tmp, s["name"] + e) for e in (".s", ".o", ".bin"))
            open(asm, "w").write("\n".join(s["source"]) + "\n")
            r = subprocess.run([llvm_mc, "-triple=amdgcn-amd-amdhsa", "-mcpu=" + s["processor"],
                                "-filetype=obj", asm, "-o", obj], capture_output=True, text=True)
            if r.returncode != 0 or "not a recognized processor" in r.stderr:
                sys.exit("assembling %s failed:\n%s" % (s["name"], r.stderr))
            subprocess.run([objcopy, "-O", "binary", "--only-section=.text", obj, binf], check=True)
            data = open(binf, "rb").read()
            words = [int.from_bytes(data[i:i + 4], "little") for i in range(0, len(data), 4)]
            out["regions"][s["name"]] = {"processor": s["processor"], "source": s["source"],
                                         "words": ["0x%08x" % w for w in words]}
    with open(os.path.join(HERE, "regions.json"), "w") as f:
        json.dump(out, f, indent=1)
        f.write("\n")
    print("wrote regions.json (%d regions)" % len(sections))


def h32(v):
    return "0x%08x" % (v & 0xFFFFFFFF)


class Gen:
    def __init__(self, name):
        self.rng = random.Random(name)
        self.k = 0

    def word(self):
        r = self.rng.random()
        if r < 0.4:  # a float in a modest range
            import struct
            f = self.rng.uniform(-100.0, 100.0) * (10.0 ** self.rng.randint(-3, 3))
            return struct.unpack("<I", struct.pack("<f", f))[0]
        if r < 0.6:
            return self.rng.randint(0, 255)
        return self.rng.getrandbits(32)

    def lanes(self, edges=True):
        """64 lane values: the edge sweep (rotated per register), then random words."""
        out = []
        for lane in range(LANES):
            if edges and lane < len(EDGE32):
                out.append(EDGE32[(lane + self.k) % len(EDGE32)])
            else:
                out.append(self.word())
        self.k += 3
        return out


def vgprs(gen, count, fixed=None, edges=True):
    """v0..v{count-1} (then a0.. from 256) lane arrays; fixed: {reg: [64 values]}."""
    fixed = fixed or {}
    out = {}
    for r in range(count):
        name = ("v%d" % r) if r < AGPR else ("a%d" % (r - AGPR))
        vals = fixed.get(r)
        if vals is None:
            vals = gen.lanes(edges)
        out[name] = [h32(v) for v in vals]
    return out


def split64(locs, lo_name, value):
    locs[lo_name[0]] = h32(value)
    locs[lo_name[1]] = h32(value >> 32)


def sgprs(gen, n=102):
    return {"s%d" % i: h32(gen.word() if i % 3 else EDGE32[(i * 7) % len(EDGE32)])
            for i in range(n)}


# v_dot2_f32_f16 on cdna4 calls rj_arith_v_dot2_f32_f16_*_gfx942 at 9d4bb68 and the *_gfx950
# entries at e74d2436, which propagate a different NaN (generated/cdna4/vop3p_exec.cpp).
DOT2_NAN = {"allow_nan_payload": True,
            "reason": "v_dot2_f32_f16 NaN results: the cdna4 body calls the gfx942 arithmetic entry at "
                      "9d4bb68 and the gfx950 entry at e74d2436 (generated/cdna4/vop3p_exec.cpp); "
                      "upstream change, outside the overlapping semantics"}


def case(region, name, vgpr_count, locs, vregs, budget=64, frame=None, memory=None, extra=None):
    state = {"locations": locs}
    if frame:
        state["frame"] = frame
    state["vgprs"] = vregs
    if memory:
        state["memory"] = memory
    data = {"target": "gfx950", "vgpr_count": vgpr_count, "budget": budget}
    data.update(extra or {})
    data.update({"pc": hex(PC), "words": region["words"], "state": state})
    return name, data


def exec_mask(locs, mask):
    split64(locs, ("exec_lo", "exec_hi"), mask)


def salu_valu_cases(region):
    out = []
    variants = [
        ("all_lanes", 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, None),
        ("saveexec_alternating", 0xFFFFFFFFFFFFFFFF, 0x5555555555555555, None),
        ("rtz_denorm_mode", 0xF0F0F0F0F00FF00F, 0xFFFFFFFF0000FFFF, {"mode": "0x000003ff"}),
        ("ieee_off_lane63", 0x8000000000000000, 0xFFFFFFFFFFFFFFFF, {"mode": "0x000000f0"}),
        # RegionExecutor::set_nan_choice(1): every NaN a floating-point instruction produces is
        # the canonical quiet NaN, so the states must agree bit for bit.
        ("canonical_nan", 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, None),
    ]
    for tag, exec_, s1415, frame in variants:
        name = "salu_valu." + tag
        g = Gen(name)
        locs = sgprs(g)
        exec_mask(locs, exec_)
        split64(locs, ("s14", "s15"), s1415)
        split64(locs, ("vcc_lo", "vcc_hi"), g.rng.getrandbits(64))
        locs["m0"] = h32(g.word())
        locs["scc"] = "0x00000001" if tag != "all_lanes" else "0x00000000"
        extra = ({"nan_choice": 1, "nan_seed": 0} if tag == "canonical_nan"
                 else {"port_check": DOT2_NAN})
        out.append(case(region, name, 24, locs, vgprs(g, 24), frame=frame, extra=extra))
    return out


def mfma_cases(region):
    name = "mfma.f16_f32"
    g = Gen(name)
    locs = sgprs(g)
    exec_mask(locs, 0xFFFFFFFFFFFFFFFF)
    import struct
    def f16x2():
        vals = []
        for lane in range(LANES):
            halves = [struct.unpack("<H", struct.pack("<e", g.rng.uniform(-4, 4)))[0]
                      for _ in range(2)]
            vals.append(halves[0] | halves[1] << 16)
        vals[5] = 0x7E007C00  # NaN and +inf halves
        return vals
    def f32():
        vals = [struct.unpack("<I", struct.pack("<f", g.rng.uniform(-8, 8)))[0]
                for _ in range(LANES)]
        vals[3] = 0x7FC00000
        vals[9] = 0x00000001
        return vals
    fixed = {0: f16x2(), 1: f16x2(), 2: f16x2(), 3: f16x2(), 5: f32(), 6: f32(), 7: f32()}
    for a in range(5):
        fixed[AGPR + a] = f32()
    # VGPRs the region does not name hold zeros (they only pad the AGPR layout).
    for r in range(8, AGPR):
        fixed[r] = [0] * LANES
    return [case(region, name, AGPR + 5, locs, vgprs(g, AGPR + 5, fixed))]


def memory_cases(region):
    out = []
    for tag, seed, exec_, preset in [("image", 0x1001, 0xFFFFFFFFFFFFFFFF, False),
                                     ("preset_words", 0x1002, 0xFFFFFFFFFFFFFFFF, True),
                                     ("partial_exec", 0x1003, 0x00FF00FF0F0F0FF0, False)]:
        name = "memory." + tag
        g = Gen(name)
        locs = sgprs(g)
        exec_mask(locs, exec_)
        kernarg = 0x0000004000001000
        split64(locs, ("s0", "s1"), kernarg)
        flat_base = 0x0000003000000000 + 0x40 * seed
        regs = {0: [lane * 4 + (seed & 0xF) * 64 for lane in range(LANES)],
                8: [(flat_base + 4 * lane) & 0xFFFFFFFF for lane in range(LANES)],
                9: [(flat_base + 4 * lane) >> 32 for lane in range(LANES)],
                10: [lane * 8 for lane in range(LANES)]}
        memory = {"seed": hex(seed), "initial": {}, "written": {}}
        if preset:
            data = 0x0000002000000000
            init = {kernarg: data & 0xFFFFFFFF, kernarg + 4: data >> 32, kernarg + 8: 0x12345678}
            for lane in range(LANES):
                init[data + regs[0][lane]] = EDGE32[lane % len(EDGE32)]
                init[data + 512 + regs[0][lane]] = g.word()
            memory["initial"] = {hex(a): h32(v) for a, v in sorted(init.items())}
        out.append(case(region, name, 14, locs, vgprs(g, 14, regs), memory=memory))
    return out


def branch_cases(region):
    out = []
    for tag, s3, s0, v1_small, exec_ in [("once_exit", 0, 0, False, 0xFFFFFFFFFFFFFFFF),
                                         ("loop3_fallthrough", 3, 1, False, 0xFFFFFFFFFFFFFFFF),
                                         ("loop7_execz_exit", 7, 0, True, 0xFFFFFFFFFFFFFFFF),
                                         ("loop5_partial_exec", 5, 1, False, 0x0000FFFF0000FFFF)]:
        name = "branch." + tag
        g = Gen(name)
        locs = sgprs(g)
        exec_mask(locs, exec_)
        locs["s3"] = h32(s3)
        locs["s0"] = h32(s0)
        regs = {0: [g.rng.randint(0, 1000) for _ in range(LANES)],
                1: [0 if v1_small else g.rng.randint(0, 4000) for _ in range(LANES)]}
        out.append(case(region, name, 4, locs, vgprs(g, 4, regs), budget=64))
    return out


def encode(o, depth=0):
    """JSON with scalar lists on one line (one line per VGPR), so states stay reviewable."""
    pad, inner = " " * depth, " " * (depth + 1)
    if isinstance(o, dict):
        if not o:
            return "{}"
        items = [inner + json.dumps(k) + ": " + encode(v, depth + 1) for k, v in o.items()]
        return "{\n" + ",\n".join(items) + "\n" + pad + "}"
    if isinstance(o, list):
        if all(not isinstance(x, (dict, list)) for x in o):
            return "[" + ", ".join(json.dumps(x) for x in o) + "]"
        return "[\n" + ",\n".join(inner + encode(x, depth + 1) for x in o) + "\n" + pad + "]"
    return json.dumps(o)


def dump_case(path, data):
    with open(path, "w") as f:
        f.write(encode(data) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--assemble", action="store_true")
    ap.add_argument("--llvm-mc", default="/opt/rocm/llvm/bin/llvm-mc")
    ap.add_argument("--objcopy", default="/opt/rocm/llvm/bin/llvm-objcopy")
    a = ap.parse_args()
    if a.assemble:
        assemble(a.llvm_mc, a.objcopy)
    regions = json.load(open(os.path.join(HERE, "regions.json")))["regions"]
    cases = (salu_valu_cases(regions["salu_valu"]) + mfma_cases(regions["mfma"]) +
             memory_cases(regions["memory"]) + branch_cases(regions["branch"]))
    os.makedirs(os.path.join(HERE, "cases"), exist_ok=True)
    for name, data in cases:
        dump_case(os.path.join(HERE, "cases", name + ".json"), data)
    print("wrote %d cases" % len(cases))


if __name__ == "__main__":
    main()
