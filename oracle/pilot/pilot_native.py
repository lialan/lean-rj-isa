#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Freeze, check or replay the native gfx950 pilot fixture (issue P9, plan Phase 1 pilot).

The fixture is oracle/pilot/pilot_alu.hip, compiled with the baseline fixture toolchain and run
by the unchanged baseline harness (oracle/baseline/harness/native_launch.cpp). It executes the
four pilot forms (cdna4 classes 127 s_add_u32, 265 v_mov_b32_e32, 551 v_add_f32_e32,
805 v_add_f32_e64). Conventions follow tools/baseline/native_baseline.py, whose helpers this
script imports.

  freeze   compile the kernel, run the harness three times (baseline observed, baseline
           unobserved, detected tier observed), write oracle/pilot/manifest.json and the
           artifacts under oracle/pilot/gfx950/pilot_alu/
  check    compile, run, compare every check value with the manifest and every artifact with the
           committed file; exit status 1 on any difference
  compare  run the acceptance launch (CPU baseline tier, observers on) with another harness
           binary and compare every run-derived value with the manifest, as
           tools/ffi/check_ffi_launch.py does for the baseline; the kernel object defaults to
           the frozen device ELF, which rocjitsu::Executable loads directly

Usage:
  pilot_native.py {freeze|check} --harness-dir DIR --build-dir DIR [--root REPO] [--keep DIR]
  pilot_native.py compare --exe HARNESS --out DIR [--root REPO] [--kernel-object FILE]
                  [--label L] [--env K=V ...] [--config FILE] [--repeat N] [--json FILE]
Environment: RJ (pinned rocjitsu source), RJB (pinned Release build).
"""

import argparse
import json
import os
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

ROOT = os.path.realpath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "tools", "baseline"))
import native_baseline as nb  # noqa: E402

FIXTURE_ID = "gfx950:oracle/pilot:pilot_alu:n80-grid192-wg64"
KERNEL = "pilot_alu"
N = 80
GRID = 192
BLOCK = 64
NRES = 80  # results per in-bounds thread (pilot_alu.hip NRES)
CONFIG = nb.CONFIG
SOURCE = "oracle/pilot/pilot_alu.hip"
FROZEN_DIR = "oracle/pilot/gfx950/pilot_alu"
MANIFEST = "oracle/pilot/manifest.json"
FORMS_JSONL = "inventory/isa/cdna4/forms.jsonl"
# cmake/rj_add_device_kernel.cmake plus -cuid: the default CUID hashes the absolute source path
# into the __hip_cuid_* symbol, so the code object would depend on the checkout location.
COMPILE_FLAGS = ["-x", "hip", "--offload-arch=gfx950", "--rocm-path=/opt/rocm", "-fno-exceptions",
                 "-fPIC", "-c", "-O2", "-cuid=" + KERNEL]

# The four pilot forms: class id -> (class, display, encoding, opcode, predicate on dword 0).
# SDWA (src0 = 0xf9) and DPP (0xfa) encodings belong to the same VOP1/VOP2 classes but are
# model gaps; the kernel has none, and the check requires that.
SDWA, DPP = 0xF9, 0xFA
FORMS = {
    127: ("SAddU32Sop2", "s_add_u32", "SOP2", 0, lambda w: w >> 23 == 0x100),
    265: ("VMovB32Vop1", "v_mov_b32_e32", "VOP1", 1,
          lambda w: w >> 25 == 0x3F and (w >> 9) & 0xFF == 1),
    551: ("VAddF32Vop2", "v_add_f32_e32", "VOP2", 1,
          lambda w: w >> 31 == 0 and (w >> 25) & 0x3F == 1),
    805: ("VAddF32Vop3", "v_add_f32_e64", "VOP3", 257,
          lambda w: w >> 26 == 0x34 and (w >> 16) & 0x3FF == 257),
}


def amdcxx(rjb):
    return nb.cmake_cache(rjb, {"AMDCXX"}).get("AMDCXX", "/opt/rocm/lib/llvm/bin/amdclang++")


def compile_line(compiler, out="$RJISA_PILOT_BUILD/kernel/pilot_alu.o"):
    return " ".join([compiler] + COMPILE_FLAGS + ["-o", out, SOURCE])


def build_kernel(root, rjb, build_dir):
    """Compile oracle/pilot/pilot_alu.hip into build_dir/pilot_alu.o (cwd = repo root)."""
    os.makedirs(build_dir, exist_ok=True)
    out = os.path.join(build_dir, KERNEL + ".o")
    cmd = [amdcxx(rjb)] + COMPILE_FLAGS + ["-o", out, SOURCE]
    subprocess.run(cmd, cwd=root, check=True)
    return out


def harness_args(exe, kernel_object, rj, out, cpu_limit, observers, config=None):
    return [exe, "--kernel-object", kernel_object, "--kernel", KERNEL,
            "--config", config or os.path.join(rj, CONFIG), "--n", str(N), "--grid", str(GRID),
            "--block", str(BLOCK), "--cpu-limit", cpu_limit,
            "--observers", "on" if observers else "off", "--out", out]


def run_pilot(exe, kernel_object, rj, out, cpu_limit="baseline", observers=True, config=None):
    """One harness run in out/; returns launch.json. RJ_FORCE_SCALAR and GLIBC_TUNABLES are
    removed from the environment, as native_baseline.run_harness does."""
    os.makedirs(out, exist_ok=True)
    env = {k: v for k, v in os.environ.items() if k not in ("RJ_FORCE_SCALAR", "GLIBC_TUNABLES")}
    subprocess.run(harness_args(exe, kernel_object, rj, out, cpu_limit, observers, config),
                   check=True, env=env, cwd=out)
    with open(os.path.join(out, "launch.json")) as f:
        return json.load(f)


# ---- forms ----

def classify(words):
    w = int.from_bytes(bytes.fromhex(words[:8]), "little")
    for cid, (_, _, enc, _, pred) in FORMS.items():
        if pred(w):
            src0 = w & 0x1FF if enc in ("VOP1", "VOP2") else None
            return cid, src0 in (SDWA, DPP)
    return None, False


def forms_section(pcs):
    out = {}
    for cid, (cls, display, enc, op, _) in FORMS.items():
        out[str(cid)] = {"class": cls, "mnemonic": display, "encoding": enc, "opcode": op,
                         "dynamic_count": 0, "static_pcs": 0, "sdwa_or_dpp_pcs": 0,
                         "rocjitsu_mnemonics": [], "disassembly_prefixes": [], "pcs": []}
    for p in pcs:
        cid, modifier = classify(p["words"])
        if cid is None:
            continue
        f = out[str(cid)]
        f["dynamic_count"] += p["count"]
        f["static_pcs"] += 1
        f["sdwa_or_dpp_pcs"] += modifier
        f["pcs"].append([p["pc_offset"], p["count"]])
        if p["mnemonic"] not in f["rocjitsu_mnemonics"]:
            f["rocjitsu_mnemonics"].append(p["mnemonic"])
        prefix = p["disasm"].split(" ")[0]
        if prefix not in f["disassembly_prefixes"]:
            f["disassembly_prefixes"].append(prefix)
    return out


def inventory_matches(root):
    """FORMS agrees with the cdna4 form inventory (class, mnemonic, encoding, opcode)."""
    seen = {}
    with open(os.path.join(root, FORMS_JSONL)) as f:
        for line in f:
            d = json.loads(line)
            if d["id"] in FORMS:
                seen[d["id"]] = d
    return all(cid in seen and seen[cid]["class"] == cls and seen[cid]["encoding"] == enc
               and seen[cid]["opcode"] == op and display.split("_e")[0] in
               [x.split("_e")[0] for x in seen[cid]["display"]]
               for cid, (cls, display, enc, op, _) in FORMS.items())


# ---- reference for the slots whose value is fixed by IEEE 754 or integer arithmetic ----

SPECIAL = [0x00000000, 0x80000000, 0x00000001, 0x807FFFFF, 0x00800000, 0x80800001, 0x7F7FFFFF,
           0xFF7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC12345, 0x7F800001, 0x3F800000,
           0xBF7FFFFF, 0x33800000]
RNE, RU, RD, RZ = 0, 1, 2, 3  # MODE.FP_ROUND encoding
INF, NAN = "inf", "nan"


def is_nan(b):
    return (b & 0x7F800000) == 0x7F800000 and (b & 0x7FFFFF)


def value(b):
    if (b & 0x7F800000) == 0x7F800000:
        return NAN if b & 0x7FFFFF else (INF, b >> 31)
    e, m = (b >> 23) & 0xFF, b & 0x7FFFFF
    v = Fraction(m, 1 << 149) if e == 0 else Fraction(m | 1 << 23) * Fraction(2) ** (e - 150)
    return -v if b >> 31 else v


def round_f32(q, rm):
    """Nonzero exact rational -> binary32 bits under rounding mode rm (no flushing)."""
    s = 1 if q < 0 else 0
    m = abs(q)
    e = m.numerator.bit_length() - m.denominator.bit_length()
    if Fraction(2) ** e > m:
        e -= 1
    while Fraction(2) ** (e + 1) <= m:
        e += 1
    quantum = Fraction(2) ** (max(e, -126) - 23)
    n, r = divmod(m / quantum, 1)
    n = int(n)
    away = {RNE: r > Fraction(1, 2) or (r == Fraction(1, 2) and n & 1), RZ: False,
            RU: r > 0 and not s, RD: r > 0 and bool(s)}[rm]
    n += away
    mag = n * quantum
    if mag >= Fraction(2) ** 128:
        to_inf = rm == RNE or (rm == RU and not s) or (rm == RD and s)
        return s << 31 | (0x7F800000 if to_inf else 0x7F7FFFFF)
    if mag < Fraction(2) ** -126:
        return s << 31 | n
    e = mag.numerator.bit_length() - mag.denominator.bit_length()
    if Fraction(2) ** e > mag:
        e -= 1
    return s << 31 | (e + 127) << 23 | (int(mag / Fraction(2) ** (e - 23)) - (1 << 23))


def ieee_add(x, y, rm=RNE):
    """binary32 x + y (bits) under rm with denormals kept, or None when a NaN is involved."""
    vx, vy = value(x), value(y)
    if NAN in (vx, vy):
        return None
    if isinstance(vx, tuple) or isinstance(vy, tuple):
        signs = {v[1] for v in (vx, vy) if isinstance(v, tuple)}
        return None if len(signs) == 2 else (0x7F800000 | signs.pop() << 31)
    q = vx + vy
    if q != 0:
        return round_f32(q, rm)
    if vx == 0 and vy == 0 and x >> 31 == y >> 31:
        return x & 0x80000000  # (+0) + (+0) = +0, (-0) + (-0) = -0 in every mode
    return 0x80000000 if rm == RD else 0  # exact cancellation (IEEE 754 6.3)


def neg(b):
    return b ^ 0x80000000


def fabs(b):
    return b & 0x7FFFFFFF


def reference(out_words, a_words, b_words, initial_mode):
    """Check the integer, move, EXEC and IEEE-determined slots of every in-bounds thread.

    Not checked here (left to the Lean model): clamp, omod, flushed denormals and NaN results.
    Returns (number of values checked, list of mismatches)."""
    checked, bad = 0, []
    for gid in range(N):
        wg, lane = divmod(gid, BLOCK)
        got = out_words[gid * NRES:(gid + 1) * NRES]
        a, b = a_words[gid], b_words[gid]
        j = gid >> 4
        x = SPECIAL[gid & 15]
        y = [SPECIAL[(j + 4 * k) & 15] for k in range(4)]
        sf = (wg + 0x3F800000) & 0xFFFFFFFF
        in_bounds = min(BLOCK, N - wg * BLOCK)
        exec_mask = (1 << in_bounds) - 1
        want = {
            0: ieee_add(a, b), 1: ieee_add(x, y[0]), 2: ieee_add(x, y[1]), 3: ieee_add(x, y[2]),
            4: ieee_add(x, y[3]), 5: ieee_add(0x40490FDB, a), 6: ieee_add(0xC0800000, x),
            7: ieee_add(sf, x), 8: ieee_add(x, a), 9: ieee_add(0x3E22F983, y[1]),
            10: ieee_add(x, y[0]), 11: ieee_add(neg(x), y[1]), 12: ieee_add(x, neg(y[2])),
            13: ieee_add(fabs(x), y[3]), 14: ieee_add(x, fabs(y[0])),
            15: ieee_add(neg(fabs(x)), fabs(y[1])), 16: ieee_add(fabs(x), neg(fabs(y[2]))),
            17: ieee_add(neg(x), neg(y[3])), 24: ieee_add(0x3F000000, neg(x)),
            25: ieee_add(sf, fabs(x)), 26: ieee_add(x, neg(x)),
            29: ieee_add(a, b, RZ), 30: ieee_add(x, y[0], RZ), 31: ieee_add(a, neg(b), RZ),
            34: ieee_add(a, b, RU), 35: ieee_add(x, y[3], RU), 36: ieee_add(x, neg(y[0]), RU),
            37: ieee_add(a, b, RD), 38: ieee_add(x, y[1], RD), 39: ieee_add(x, neg(x), RD),
            40: ieee_add(neg(fabs(a)), fabs(b), RD),
            51: ieee_add(x, y[2]), 52: ieee_add(x, y[3]),
            56: initial_mode & 0x3FF,
            58: 0x7FC0DEAD, 59: 0x3E22F983, 60: 0xFFFFFFF0,
            61: exec_mask & 0xFFFFFFFF, 62: exec_mask >> 32,
            76: x, 77: y[0], 78: a, 79: ieee_add(x, x),
        }
        want[57] = got[39]  # v_mov_b32_e32 copy of slot 39
        lo1, c1 = (wg + 0xFFFFFFFF) & 0xFFFFFFFF, int(wg + 0xFFFFFFFF > 0xFFFFFFFF)
        for slot, s0, s1 in ((65, N, 0xFFFFFFB0), (67, N, 0x7FFFFFFF), (69, lo1, (N + 0x7FFFFFFF)),
                             (71, N, 0xFFFFFFF0)):
            want[slot] = (s0 + s1) & 0xFFFFFFFF
            want[slot + 1] = int(s0 + s1 > 0xFFFFFFFF)
        want[63], want[64], want[73] = lo1, c1, wg + 64
        want[74] = ieee_add(x, neg(y[0])) if c1 else x
        want[75] = ieee_add(x, neg(a)) if (gid & 3) == 1 else ieee_add(y[0], b)
        for slot, w in sorted(want.items()):
            if w is None:
                continue
            checked += 1
            if got[slot] != w:
                bad.append({"gid": gid, "slot": slot, "got": f"0x{got[slot]:08x}",
                            "want": f"0x{w:08x}"})
    return checked, bad


# ---- runs ----

def reduce(run, d, root):
    """native_baseline.reduce_run plus the pilot's form counts and reference."""
    red, out_bytes, a_bytes, b_bytes, final_image = nb.reduce_run(run, d)
    obs = run.get("observed")
    if obs:
        forms = forms_section(obs["pcs"])
        red["form_counts"] = {k: v["dynamic_count"] for k, v in forms.items()}
        red["form_sdwa_or_dpp_pcs"] = sum(v["sdwa_or_dpp_pcs"] for v in forms.values())
        modes = {nb.wave_key(w): w["mode"] for w in obs["initial_waves"]}
        red["mode_restored_in_every_wave"] = all(modes.get(nb.wave_key(w)) == w["mode"]
                                                 for w in obs["final_waves"])
        init_modes = sorted(set(modes.values()))
        words = lambda bs: list(struct.unpack(f"<{len(bs) // 4}I", bs))  # noqa: E731
        checked, bad = reference(words(out_bytes), words(a_bytes), words(b_bytes),
                                 int(init_modes[0], 16))
        red["reference_values_checked"] = checked
        red["reference_mismatches"] = bad[:20]
        red["reference_mismatch_count"] = len(bad)
        red["initial_modes"] = init_modes
    return red, out_bytes, a_bytes, b_bytes, final_image


def collect(root, harness_dir, kernel_object, rj, rjb, work):
    exe = os.path.join(harness_dir, "native_launch")
    with open(os.path.join(harness_dir, "build.json")) as f:
        build = json.load(f)
    runs = {}
    for name, cpu, obs in (("baseline", "baseline", True),
                           ("baseline_unobserved", "baseline", False),
                           ("detected", "detected", True)):
        d = os.path.join(work, name)
        runs[name] = (run_pilot(exe, kernel_object, rj, d, cpu, obs), d)

    base, base_dir = runs["baseline"]
    launch = base["launch"]
    red, out_bytes, a_bytes, b_bytes, final_image = reduce(base, base_dir, root)
    red_u = nb.reduce_run(*runs["baseline_unobserved"])[0]
    red_d = reduce(*runs["detected"], root)[0]

    flags = sorted(base["arithmetic"]["cu_flags"].items())
    eff = int(flags[0][0], 16) if len(flags) == 1 else None
    hp = base["host_probe"]
    lock = json.load(open(os.path.join(root, ".lake/packages/lean-rj-arith/inventory/upstream.lock.json")))
    libm_req = lock["host"]["libm_dispatch"]["probe"]
    initial_image = os.path.join(base_dir, "memory_initial.bin")

    checks = {
        "rocm_systems_commit": base["rocjitsu_version"].split("git revision: ")[1].split("\n")[0],
        "rocjitsu_build_id": build["rocjitsu_build_id"],
        "harness_source_sha256": nb.sha256_file(os.path.join(root, "oracle/baseline/harness/native_launch.cpp")),
        "harness_binary_sha256": nb.sha256_file(exe),
        "config_sha256": nb.sha256_file(os.path.join(rj, CONFIG)),
        "kernel_source_sha256": nb.sha256_file(os.path.join(root, SOURCE)),
        "kernel_object_sha256": nb.sha256_file(kernel_object),
        "code_object_sha256": nb.sha256_file(os.path.join(base_dir, "code_object.elf")),
        "kernel_descriptor": launch["kernel_descriptor"],
        "kernel_object_address": launch["kernel_object"],
        "kernarg": launch["kernarg"],
        "aql_packet": launch["aql_packet"],
        "memory_initial_sha256": nb.sha256_file(initial_image),
        "memory_initial_pages": {f"0x{a:x}": nb.sha256_bytes(p)
                                 for a, p in sorted(nb.read_image(initial_image).items())},
        "input_A_sha256": nb.sha256_bytes(a_bytes),
        "input_B_sha256": nb.sha256_bytes(b_bytes),
        "forms_match_inventory": inventory_matches(root),
        "arithmetic_cu_flags": dict(flags),
        "arithmetic_cu_force_scalar": base["arithmetic"]["cu_force_scalar"],
        "host_detected_cpu_flags": hp["rj_cpu_init_flags"],
        "host_glibc": hp["glibc"],
        "host_glibc_tunables": hp["glibc_tunables"],
        "host_cpuid_fma_fma4": [hp["cpuid"]["fma"], hp["cpuid"]["fma4"]],
        "host_libm_probe": hp["libm_probe"],
        "host_libm_probe_matches_lean_rj_arith_lock": hp["libm_probe"] == libm_req,
        "host_mxcsr": hp["mxcsr"],
        "host_round_to_nearest": hp["fegetround_is_nearest"],
        "host_RJ_FORCE_SCALAR": hp["RJ_FORCE_SCALAR"],
        **red,
        "unobserved_memory_final_sha256": red_u["memory_final_sha256"],
        "unobserved_matches_observed": red_u["memory_final_sha256"] == red["memory_final_sha256"],
        "detected_tier_cu_flags": dict(sorted(runs["detected"][0]["arithmetic"]["cu_flags"].items())),
        "detected_tier_output_C_sha256": red_d["output_C_sha256"],
        "detected_tier_final_waves_sha256": red_d["final_waves_sha256"],
        "detected_tier_matches_baseline": (red_d["output_C_sha256"] == red["output_C_sha256"]
                                           and red_d["final_waves_sha256"] == red["final_waves_sha256"]),
    }

    obs = base["observed"]
    artifacts = {
        "code_object.gfx950.elf": open(os.path.join(base_dir, "code_object.elf"), "rb").read(),
        "memory_initial.bin": open(initial_image, "rb").read(),
        "memory_final.bin": final_image,
        "output_C.bin": out_bytes,
        "waves_initial.json": json.dumps(nb.semantic_waves(obs["initial_waves"]), indent=1).encode() + b"\n",
        "waves_final.json": json.dumps(nb.semantic_waves(obs["final_waves"]), indent=1).encode() + b"\n",
        "instructions.json": json.dumps(obs["pcs"], indent=1).encode() + b"\n",
    }
    checks["artifacts"] = {k: nb.sha256_bytes(v) for k, v in sorted(artifacts.items())}

    cache = nb.cmake_cache(rjb, {"CMAKE_BUILD_TYPE", "CMAKE_CXX_COMPILER", "CMAKE_C_COMPILER",
                                 "CMAKE_CXX_FLAGS", "ROCJITSU_HOST_CPU_BASELINE", "AMDCXX",
                                 "ROCM_PATH", "CLANG_OFFLOAD_BUNDLER"})
    describe = {
        "kernel_descriptor_fields": nb.decode_kd(bytes.fromhex(launch["kernel_descriptor"])),
        "effective_flags": None if eff is None else {
            "value": f"0x{eff:016x}",
            "cpu_level": nb.CPU_LEVELS.get(eff & 0xF, "unknown"),
            "cpu_features": f"0x{eff & 0xFFF0:x}",
            "semantics_mode": (eff >> 16) & 7,
            "semantics_name": nb.SEMANTICS.get((eff >> 16) & 7),
        },
        "rocjitsu_version": base["rocjitsu_version"],
        "host": {k: hp[k] for k in ("rj_cpu_name", "cpuid")},
        "build": {k: build[k] for k in ("compiler", "compiler_version", "compile_template",
                                        "compile_flags", "link_template", "link_flags",
                                        "link_flags_dropped", "link_libraries", "linked_inputs")},
        "rocjitsu_cmake_cache": cache,
        "amdcxx": amdcxx(rjb),
        "amdcxx_version": nb.tool_version([amdcxx(rjb), "--version"]),
        "rocm_version": open("/opt/rocm/.info/version").read().strip()
        if os.path.exists("/opt/rocm/.info/version") else None,
        "forms": forms_section(obs["pcs"]),
        "dynamic_mnemonics": sorted({p["mnemonic"] for p in obs["pcs"]}),
        "halt_order": obs["halt_order"],
        "final_waves": obs["final_waves"],
    }
    return checks, artifacts, describe, base


SLOTS = {
    "0-9": "v_add_f32_e32: a+b, x+y0, x+y1, x+y2, x+y3, 0x40490fdb (literal)+a, -4.0 (inline)+x, "
           "sf (SGPR)+x, x+a, 0.15915494 (inline 1/(2pi))+y1",
    "10-28": "v_add_f32_e64: x+y0, -x+y1, x+-y2, |x|+y3, x+|y0|, -|x|+|y1|, |x|+-|y2|, -x+-y3, "
             "x+y0 clamp, -x+|y1| clamp, a+b mul:2, x+y2 mul:4, x+y3 div:2, -a+b clamp mul:2, "
             "0.5+-x, sf (SGPR)+|x|, x+-x (one register), a+x clamp div:2, -|x|+a mul:2",
    "29-33": "MODE.FP_ROUND f32 = 3 (toward zero): e32 a+b, e32 x+y0, e64 a+-b, "
             "e64 x+y1 clamp, e64 x+y2 mul:2",
    "34-36": "MODE.FP_ROUND f32 = 1 (toward +inf): e32 a+b, e32 x+y3, e64 x+-y0",
    "37-40": "MODE.FP_ROUND f32 = 2 (toward -inf): e32 a+b, e32 x+y1, e64 x+-x, e64 -|a|+|b|",
    "41-44": "MODE.FP_DENORM f32 = 0 (flush in and out): e32 x+y0, e32 x+y2, e64 x+y3 mul:2, "
             "e64 |x|+-y1",
    "45-46": "MODE.FP_DENORM f32 = 1 (keep inputs, flush outputs): e32 x+y1, e64 x+-y2",
    "47-48": "MODE.FP_DENORM f32 = 2 (flush inputs, keep outputs): e32 x+y3, e64 -x+y0",
    "49-50": "MODE.DX10_CLAMP = 0: e64 x+y0 clamp, e64 x+y1 clamp mul:2",
    "51-52": "MODE.IEEE = 0: e32 x+y2, e64 x+y3",
    "53-55": "MODE[5:0] = 0x03 (f32 toward zero, f32 denormals flushed): e32 x+y0, "
             "e64 -x+y1 div:2, e32 a+b",
    "56": "v_mov_b32_e32 of MODE[9:0] as dispatched (s_getreg_b32)",
    "57-62": "v_mov_b32_e32: copy of slot 39, literal 0x7fc0dead, inline 0.15915494, inline -16, "
             "exec_lo, exec_hi",
    "63-73": "s_add_u32 through v_mov_b32_e32 (SGPR source): wg+0xffffffff and carry, "
             "N+0xffffffb0 and carry, N+0x7fffffff and carry, slot63+slot67 and carry, "
             "N+-16 and carry, wg+64",
    "74": "x, then v_add_f32_e64 x+-y0 only if wg+0xffffffff carries (s_cbranch_scc0)",
    "75": "divergent if/else on (gid & 3) == 1: e64 x+-a, else e32 y0+b",
    "76-78": "EXEC = 0: v_add_f32_e32, v_add_f32_e64 clamp, v_mov_b32_e32 leave x, y0, a",
    "79": "e32 x+x (one register)",
}


def manifest_doc(checks, describe, base, rj, rjb):
    launch = base["launch"]
    fw = sorted(describe["final_waves"], key=nb.wave_key)
    return {
        "schema": "lean-rj-isa/native-pilot/v1",
        "fixture_id": FIXTURE_ID,
        "pins": {"rocm_systems": checks["rocm_systems_commit"], "rocjitsu": "emulation/rocjitsu",
                 "rjb": rjb, "rj": rj},
        "code_object": {
            "source": SOURCE,
            "source_sha256": checks["kernel_source_sha256"],
            "compile": compile_line(describe["amdcxx"]),
            "compile_cwd": "repository root",
            "compile_note": "cmake/rj_add_device_kernel.cmake flags plus -cuid=pilot_alu: the "
                            "default CUID hashes the absolute source path into __hip_cuid_*, so "
                            "the code object would depend on the checkout location",
            "host_object": "$RJISA_PILOT_BUILD/kernel/pilot_alu.o",
            "host_object_sha256": checks["kernel_object_sha256"],
            "device_elf": f"{FROZEN_DIR}/code_object.gfx950.elf",
            "device_elf_sha256": checks["code_object_sha256"],
            "loader": "rocjitsu::Executable(host .o) -> code_object(ROCJITSU_CODE_TARGET_GFX950, 0) "
                      "-> load_to_memory(base); PT_LOAD segments at base + p_vaddr; the special "
                      "operand table kSpecial is .rodata in the first PT_LOAD, next to the "
                      "kernel descriptor",
            "symbol": KERNEL, "kd_symbol": KERNEL + ".kd",
        },
        "kernel_descriptor": {"address": launch["kernel_object"], "bytes": launch["kernel_descriptor"],
                              "fields": describe["kernel_descriptor_fields"]},
        "launch": {
            "harness": "oracle/baseline/harness/native_launch.cpp (unchanged), built by "
                       "tools/baseline/build_harness.py into $RJISA_PILOT_BUILD/harness",
            "harness_args": harness_args("$RJISA_PILOT_BUILD/harness/native_launch",
                                         "$RJISA_PILOT_BUILD/kernel/pilot_alu.o", "$RJ", "OUT",
                                         "baseline", True, "$RJ/" + CONFIG),
            "harness_env": "RJ_FORCE_SCALAR and GLIBC_TUNABLES removed",
            "runs": {"baseline": "--cpu-limit baseline --observers on (acceptance launch, artifacts)",
                     "baseline_unobserved": "--cpu-limit baseline --observers off (final memory "
                                            "must equal the observed run's)",
                     "detected": "--cpu-limit detected --observers on (separately labelled)"},
            "config": f"$RJ/{CONFIG}", "config_sha256": checks["config_sha256"],
            "code_object_base": launch["code_object_base"], "text_vaddr": launch["text_vaddr"],
            "grid": launch["grid"], "workgroup": launch["workgroup"],
            "workgroups": GRID // BLOCK, "n": N, "results_per_thread": NRES,
            "kernarg_address": launch["kernarg_address"], "kernarg": launch["kernarg"],
            "kernarg_layout": "u64 A, u64 B, u64 C, u32 N, 4 zero bytes",
            "aql_packet": launch["aql_packet"],
            "queue": launch["queue"], "signal": launch["signal"], "regions": launch["regions"],
            "engine_threads": 1, "dispatch_threads": 1, "load_config_host_threads": 1,
            "inputs": "harness generator: A[i] = float(i % 17) * 0.1f, B[i] = float(i % 13) * "
                      "0.1f; C and its 64 guard words = 0xa5a5a5a5. Designed operands come "
                      "from the kernel's 16-entry kSpecial table (+-0, denormals, smallest "
                      "normal, largest finite, +-inf, quiet/negative-payload/signaling NaN, "
                      "1.0, -(1-2^-24), 2^-24): x = kSpecial[gid & 15], "
                      "yJ = kSpecial[((gid >> 4) + 4J) & 15]",
        },
        "output_layout": {
            "address": "C[gid * 80 + slot] for gid < N; gid >= N writes nothing",
            "waves": "wave 0 (gid 0-63) full EXEC; wave 1 (gid 64-127) EXEC 0x000000000000ffff "
                     "in the in-bounds region; wave 2 (gid 128-191) leaves through "
                     "s_cbranch_execz",
            "slots": SLOTS,
        },
        "arithmetic_policy": {
            "semantics": describe["effective_flags"],
            "cpu_limit": "ComputeUnitCore::limit_arithmetic_cpu_level(RJ_CPU_BASELINE) on all "
                         f"{base['arithmetic']['num_cus']} CUs (as oracle/baseline)",
            "cu_flags": checks["arithmetic_cu_flags"],
            "cu_force_scalar": checks["arithmetic_cu_force_scalar"],
            "per_instruction_check": "every executed instruction saw "
                                     "wf.cu().arithmetic_flags() & 0xffff == 0 "
                                     f"(violations: {checks['cpu_flag_violations']})",
            "detected_flags": checks["host_detected_cpu_flags"],
        },
        "host_probe": {
            "glibc": checks["host_glibc"], "glibc_tunables": checks["host_glibc_tunables"],
            "cpuid": describe["host"]["cpuid"], "rj_cpu_name": describe["host"]["rj_cpu_name"],
            "libm_probe": checks["host_libm_probe"],
            "libm_probe_matches_lean_rj_arith_lock": checks["host_libm_probe_matches_lean_rj_arith_lock"],
            "mxcsr": checks["host_mxcsr"], "round_to_nearest": checks["host_round_to_nearest"],
            "RJ_FORCE_SCALAR": checks["host_RJ_FORCE_SCALAR"],
        },
        "toolchain": {
            "rocjitsu_version": describe["rocjitsu_version"],
            "rocjitsu_build_id": checks["rocjitsu_build_id"],
            "rocjitsu_cmake_cache": describe["rocjitsu_cmake_cache"],
            "harness_build": describe["build"],
            "device": {"amdclang++": describe["amdcxx_version"],
                       "rocm_version": describe["rocm_version"],
                       "fixture_compile": compile_line(describe["amdcxx"])},
        },
        "expected_outcome": {
            "exit": "every wave reaches s_endpgm; completion signal 1 -> 0; no CU active; "
                    "no trap, cancellation or instruction execution error",
            "waves": f"{checks['waves_dispatched']} dispatched, {checks['waves_halted']} halted, "
                     f"{checks['waves_cancelled']} cancelled, {checks['traps']} traps",
            "output": "output_C.bin (output_C_sha256); the 64 guard words keep the canary; A and B "
                      "are unchanged; the integer, move, EXEC and IEEE-determined slots equal an "
                      "exact Python reference (reference_values_checked, reference_mismatch_count)",
            "mode": "every wave halts with the MODE it was dispatched with "
                    f"({', '.join(checks['initial_modes'])})",
            "final_trapsts": {f"{w['wg_id']}.{w['wave_in_group']}": w["trapsts"] for w in fw},
        },
        "forms": {
            "count_rule": "dynamic_count sums instructions.json counts (every wave) over the PCs "
                          "whose first dword decodes to the class: SOP2 op 0; VOP1 op 1; VOP2 "
                          "op 1; VOP3 op 0x101. rocjitsu_mnemonics and disassembly_prefixes are "
                          "the strings instructions.json shows for those PCs; v_add_f32_e32 "
                          "(VOP2, class 551) and v_add_f32_e64 (VOP3, class 805) are told apart "
                          "by the encoding, never by the mnemonic",
            "classes": describe["forms"],
        },
        "observation_boundary": "as oracle/baseline/manifest.json observation_boundary (same "
                                "harness): memory after engine->run() and flush_all() with the "
                                "signal timestamps zeroed, wave state at the dispatch and halt "
                                "hooks, every executed instruction",
        "dynamic_mnemonics": describe["dynamic_mnemonics"],
        "halt_order": describe["halt_order"],
        "checks": checks,
    }


def hard_expectations(checks, base):
    fc = checks["form_counts"]
    return {
        "outcome.signal_value_after == 0": base["outcome"]["signal_value_after"] == 0,
        "no CU active after run": not base["outcome"]["any_cu_active_after"],
        "3 waves dispatched and halted": checks["waves_dispatched"] == 3 and checks["waves_halted"] == 3,
        "no cancellation or trap": checks["waves_cancelled"] == 0 and checks["traps"] == 0,
        "no instruction execution error": checks["instruction_execution_errors"] == [0],
        "every CU at CPU level 0": all(int(k, 16) & 0xFFFF == 0 for k in checks["arithmetic_cu_flags"]),
        "no per-instruction CPU flag violation": checks["cpu_flag_violations"] == 0,
        "guard words intact": checks["guard_words_intact"],
        "inputs unchanged": checks["inputs_unchanged"],
        "unobserved run gives the same memory": checks["unobserved_matches_observed"],
        "signal timestamps written in order": checks["signal_timestamps_ordered"],
        "libm probe matches lean-rj-arith lock": checks["host_libm_probe_matches_lean_rj_arith_lock"],
        "pilot classes match the cdna4 form inventory": checks["forms_match_inventory"],
        "every pilot form executes at least 8 times": all(fc[k] >= 8 for k in fc),
        "no SDWA or DPP pilot form": checks["form_sdwa_or_dpp_pcs"] == 0,
        "MODE restored in every wave": checks["mode_restored_in_every_wave"],
        "reference slots match": (checks["reference_mismatch_count"] == 0
                                  and checks["reference_values_checked"] > 0),
    }


def env_args(pairs):
    for kv in pairs:
        k, _, v = kv.partition("=")
        if v:
            os.environ[k] = v
        else:
            os.environ.pop(k, None)


def compare_mode(a, rj, rjb, root):
    if a.config:
        a.config = os.path.realpath(a.config)
    env_args(a.env)
    with open(os.path.join(root, MANIFEST)) as f:
        want = json.load(f)["checks"]
    ko = a.kernel_object or os.path.join(root, FROZEN_DIR, "code_object.gfx950.elf")
    times, diffs, compared = [], [], 0
    for i in range(a.repeat):
        d = os.path.join(a.out, f"run{i}")
        t0 = time.monotonic()
        run = run_pilot(os.path.realpath(a.exe), os.path.realpath(ko), rj, d, "baseline", True,
                        a.config)
        times.append(time.monotonic() - t0)
        got = reduce(run, d, root)[0]
        got["memory_initial_sha256"] = nb.sha256_file(os.path.join(d, "memory_initial.bin"))
        got["code_object_sha256"] = nb.sha256_file(os.path.join(d, "code_object.elf"))
        for k in sorted(got):
            if k not in want:
                diffs.append(f"run {i}: {k} is not a manifest check")
            elif got[k] != want[k]:
                diffs += [f"run {i}: {x}" for x in nb.compare(want[k], got[k], k + ".")]
        compared = len(got)
    for x in diffs:
        print("DIFF", x)
    summary = {"label": a.label, "env": a.env, "kernel_object": ko, "runs": a.repeat,
               "seconds_min": min(times), "seconds": times, "checks_compared": compared,
               "differences": len(diffs)}
    if a.json:
        with open(a.json, "w") as f:
            json.dump(summary, f, indent=1)
            f.write("\n")
    print(f"{a.label}: {'PASS' if not diffs else 'FAIL'}: {compared} check values x {a.repeat} "
          f"run(s) {'equal' if not diffs else 'vs'} the pilot manifest; "
          f"wall {min(times):.3f} s (fastest of {a.repeat})")
    sys.exit(1 if diffs else 0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["freeze", "check", "compare"])
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--harness-dir", help="freeze/check: directory of build_harness.py output")
    ap.add_argument("--build-dir", help="freeze/check: kernel build directory")
    ap.add_argument("--keep", help="freeze/check: keep the raw harness outputs in this directory")
    ap.add_argument("--exe", help="compare: harness binary")
    ap.add_argument("--out", help="compare: output directory")
    ap.add_argument("--kernel-object", help="compare: kernel object (default: frozen device ELF)")
    ap.add_argument("--label", default="pilot")
    ap.add_argument("--env", action="append", default=[], help="compare: K=V for the harness "
                    "(K= unsets K)")
    ap.add_argument("--config", help="compare: launch with this config instead of $RJ/" + CONFIG)
    ap.add_argument("--repeat", type=int, default=1)
    ap.add_argument("--json", help="compare: write a summary here")
    a = ap.parse_args()
    rj, rjb = os.environ.get("RJ"), os.environ.get("RJB")
    if not rj or not rjb:
        sys.exit("pilot_native: RJ and RJB must be set")
    root = os.path.realpath(a.root)
    if a.mode == "compare":
        if not a.exe or not a.out:
            sys.exit("pilot_native: compare needs --exe and --out")
        compare_mode(a, rj, rjb, root)
        return
    if not a.harness_dir or not a.build_dir:
        sys.exit("pilot_native: freeze/check need --harness-dir and --build-dir")

    kernel_object = build_kernel(root, rjb, a.build_dir)
    work = a.keep or tempfile.mkdtemp(prefix="rjisa-pilot-")
    if a.keep:
        shutil.rmtree(work, ignore_errors=True)
        os.makedirs(work)
    checks, artifacts, describe, base = collect(root, a.harness_dir, kernel_object, rj, rjb, work)

    hard = hard_expectations(checks, base)
    failed = [k for k, ok in hard.items() if not ok]
    for k, ok in hard.items():
        print(f"{'ok  ' if ok else 'FAIL'} {k}")
    for m in checks["reference_mismatches"]:
        print("reference mismatch", m)
    print("forms: " + ", ".join(f"{k} {FORMS[int(k)][1]} {v}" for k, v in checks["form_counts"].items()))

    frozen = os.path.join(root, FROZEN_DIR)
    if a.mode == "freeze":
        if failed:
            sys.exit("pilot_native: refusing to freeze a launch that fails its expectations")
        os.makedirs(frozen, exist_ok=True)
        for name, data in artifacts.items():
            with open(os.path.join(frozen, name), "wb") as f:
                f.write(data)
        with open(os.path.join(root, MANIFEST), "w") as f:
            json.dump(manifest_doc(checks, describe, base, rj, rjb), f, indent=1)
            f.write("\n")
        print(f"froze {FIXTURE_ID}: {len(checks)} check values, {len(artifacts)} artifacts")
        return

    with open(os.path.join(root, MANIFEST)) as f:
        manifest = json.load(f)
    diffs = nb.compare(manifest["checks"], checks, "checks.")
    for name, digest in checks["artifacts"].items():
        path = os.path.join(frozen, name)
        if not os.path.exists(path) or nb.sha256_file(path) != digest:
            diffs.append(f"artifact {FROZEN_DIR}/{name} differs from this run")
    n_values = sum(len(v) if isinstance(v, dict) else 1 for v in checks.values())
    for d in diffs:
        print("DIFF", d)
    if diffs or failed:
        print(f"pilot_native: FAIL ({len(diffs)} differences, {len(failed)} failed expectations)")
        sys.exit(1)
    print(f"pilot_native: PASS {FIXTURE_ID}: {len(checks)} checks ({n_values} values) and "
          f"{len(artifacts)} artifacts match {MANIFEST}")


if __name__ == "__main__":
    main()
