#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""The events/HWREG, DPP/SDWA and VGPR indexing kernels of the Level B check (docs/ffi.md,
"Events", "Modifier paths", "Register batch").

  ffi_kernels.py --exe HARNESS --out DIR --lib LIB --leanshared LIBLEANSHARED [--config CONFIG]

Assembles ffi/test/ffi_events.s, ffi_modifiers.s and ffi_gpr_idx.s (ROCm clang and ld.lld), runs each
with HARNESS (ffi/test/kernel_launch.cpp built by build_ffi_harness.py) natively, in lean mode and
in shadow mode with LIB, and checks:
  * native: the completion signal is 0, every wave halts without an execution error; ffi_events:
    the HWREG reads of the trap addresses, MODE after the writes and after the restore, M0, and
    one message per wave; ffi_modifiers: the before and after windows of each docs/v5.md case
    study agree on their live-out rows, and loop_count on its unrolled result, with a full and
    with a partial EXEC; ffi_gpr_idx: the indexed source, destination and partial-EXEC rows hold
    the values the kernel's comment gives;
  * lean and shadow equal native: the output bytes, the halted waves, the messages and the
    plugin event counts (in lean mode the register callbacks are the adapter's, which publishes
    a read of each source operand on EXEC and one write per destination register: their counts
    are reported per mnemonic where they differ, not checked);
  * the reports: no model gap, no fallback for an effect, no mismatch; each event class served
    with its events (lean) and compared (shadow); the HWREG classes served and compared; every
    DPP and SDWA class of ffi_modifiers served and compared on its modifier path; ffi_gpr_idx:
    v_mov_b32 and s_set_gpr_idx_on/off served and compared (the batch holds the indexed VGPRs);
    every class of the docs/v5.md windows compared (the V6 classes 61, 63, 138, 570, 571, 864, the DPP path of
    265, and 496, 804, 128, 79 and 647 of the divergent variants, loop_count and #237629 among
    them).
Prints, per class, served / compared / mismatched, the event and modifier counts and the
diagnostic counts (Lean undefinedBehavior events, native report_undefined_behavior calls, calls
where they differ; reported, not checked). Exit status 1 on any failure.
"""

import argparse
import json
import os
import struct
import subprocess
import sys

ROOT = os.path.realpath(os.path.join(os.path.dirname(__file__), "..", ".."))
LLVM = "/opt/rocm/lib/llvm/bin"

# Classes whose callbacks report events in ffi_events.s.
EVENT_CLASSES = ["SEndpgmSopp", "SWaitcntSopp", "SSleepSopp", "SBarrierSopp", "SWakeupSopp",
                 "SSendmsgSopp", "SIcacheInvSopp", "SDcacheInvSmem", "SDcacheWbSmem",
                 "SDcacheInvVolSmem", "SDcacheWbVolSmem", "SDcacheDiscardSmem",
                 "SDcacheDiscardX2Smem", "SMemtimeSmem", "SMemrealtimeSmem", "BufferWbl2Mubuf",
                 "BufferInvMubuf"]
HWREG_CLASSES = ["SGetregB32Sopk", "SSetregB32Sopk", "SSetregImm32B32Sopk"]
# DPP and SDWA classes of ffi_modifiers.s.
DPP_CLASSES = ["VMovB32Vop1", "VAddU32Vop2", "VAddF32Vop2", "VSubF32Vop2", "VMaxI32Vop2",
               "VMulF32Vop2", "VXorB32Vop2"]
SDWA_CLASSES = ["VMovB32Vop1", "VAddU32Vop2", "VMulF32Vop2", "VAddF16Vop2", "VSubU32Vop2",
                "VCmpGtU32Vopc", "VCvtF32Ubyte0Vop1"]
# The classes of the docs/v5.md windows.
V5_CLASSES = {0: "SMovB32Sop1", 60: "SCmpEqU32Sopc", 61: "SCmpLgU32Sopc", 63: "SCmpGeU32Sopc",
              74: "SNopSopp", 79: "SCbranchScc1Sopp", 127: "SAddU32Sop2", 128: "SSubU32Sop2",
              129: "SAddI32Sop2", 131: "SAddcU32Sop2", 137: "SCselectB32Sop2",
              138: "SCselectB64Sop2", 265: "VMovB32Vop1", 496: "VCmpEqU32Vopc",
              499: "VCmpNeU32Vopc", 550: "VCndmaskB32Vop2", 566: "VLshrrevB32Vop2",
              569: "VAndB32Vop2", 570: "VOrB32Vop2", 571: "VXorB32Vop2", 602: "VAddU32Vop2",
              647: "VPkMovB32Vop3p", 804: "VCndmaskB32Vop3", 864: "VBfiB32Vop3",
              924: "VBitop3B32Vop3"}
# Rows of one v5 block of ffi_modifiers.s and the before/after pairs that must agree.
V5_ROWS = ["243196-before", "243196-after", "230701-before", "230701-after", "243098_126-before",
           "243098_126-after", "243098_12-before", "243098_12-after", "241946-before-v0",
           "241946-before-s0", "241946-after-v0", "241946-after-s0", "248230-before",
           "248230-after", "243196div-before", "243196div-after", "230701div-before",
           "230701div-after", "237629-before-v0", "237629-before-v1", "237629-after-v0",
           "237629-after-v1", "loop_count-v1", "loop_count-s3", "unrolled-v1", "unrolled-s3"]
V5_PAIRS = [(0, 1), (2, 3), (4, 5), (6, 7), (8, 10), (9, 11), (12, 13), (14, 15), (16, 17),
            (18, 20), (19, 21), (22, 24), (23, 25)]
DPP_SDWA_ROWS = 20
EXEC_PARTIAL = 0x3C3C0FF0F0F0A5A5
COND, S2 = 7, 0xFFFFFFFF

KERNELS = {
    # name: (source, grid, block, waves, out pages)
    "ffi_events": ("ffi/test/ffi_events.s", 256, 128, 4, 1),
    "ffi_modifiers": ("ffi/test/ffi_modifiers.s", 64, 64, 1, 10),
    "ffi_gpr_idx": ("ffi/test/ffi_gpr_idx.s", 64, 64, 1, 1),
}
GPR_IDX_CLASSES = ["VMovB32Vop1", "SSetGprIdxOnSopc", "SSetGprIdxOffSopp"]


def gpr_idx_rows():
    """The rows ffi_gpr_idx.s stores (its comment): vK = 0x10000 * K + lane before the cases."""
    f = lambda k, l: 0x10000 * k + l
    partial = lambda l: f(12, l) if EXEC_PARTIAL >> l & 1 else f(44, l)
    return [[f(13, l) for l in range(64)], [f(14, l) for l in range(64)],
            [f(20, l) for l in range(64)], [f(11, l) for l in range(64)],
            [f(30, l) for l in range(64)], [f(12, l) for l in range(64)],
            [f(40, l) for l in range(64)], [partial(l) for l in range(64)]]


def words(hexs):
    b = bytes.fromhex(hexs)
    return [int.from_bytes(b[i:i + 4], "little") for i in range(0, len(b), 4)]


def f32(x):
    return struct.unpack("<I", struct.pack("<f", x))[0]


def inputs(kernel):
    """The input region of a kernel, as bytes."""
    if kernel == "ffi_events":
        return b"".join(struct.pack("<I", 0xC0DE0000 + i) for i in range(1024))
    if kernel == "ffi_gpr_idx":
        return bytes(256)
    a = [(0x9E3779B9 * (l + 1)) & 0xFFFFFFFF for l in range(64)]
    b = [(0x85EBCA6B * (l + 3) ^ 0x5BD1E995) & 0xFFFFFFFF for l in range(64)]
    specials = [0x7FC00000, 0xFFC00001, 0x7F800000, 0xFF800000, 0x00000001, 0x80000000, 0,
                0x007FFFFF, f32(1.5), f32(-2.25), f32(65504.0), f32(1e-8)]
    c = [specials[l] if l < len(specials) else f32((l - 32) * 0.375) for l in range(64)]
    scal = [EXEC_PARTIAL & 0xFFFFFFFF, EXEC_PARTIAL >> 32, COND, S2]
    return b"".join(struct.pack("<I", w) for w in a + b + c + scal)


def build_kernel(out, name):
    src = os.path.join(ROOT, KERNELS[name][0])
    obj, co = os.path.join(out, name + ".o"), os.path.join(out, name + ".co")
    subprocess.run([f"{LLVM}/clang", "-x", "assembler", "-target", "amdgcn-amd-amdhsa",
                    "-mcpu=gfx950", "-c", src, "-o", obj], check=True)
    subprocess.run([f"{LLVM}/ld.lld", "-shared", obj, "-o", co], check=True)
    return co


def launch(exe, co, name, config, out, label, env):
    d = os.path.join(out, f"{name}-{label}")
    os.makedirs(d, exist_ok=True)
    infile = os.path.join(out, name + ".in")
    with open(infile, "wb") as f:
        f.write(inputs(name))
    _, grid, block, _, pages = KERNELS[name]
    e = dict(os.environ)
    e.update(env)
    with open(os.path.join(d, "stderr.log"), "w") as err:
        r = subprocess.run([exe, co, name, config, d, str(grid), str(block), infile, str(pages)],
                           env=e, stdout=err, stderr=err)
    if r.returncode:
        sys.exit(f"ffi_kernels: {name} {label} run failed ({r.returncode}), see {d}/stderr.log")
    with open(os.path.join(d, "kernel_launch.json")) as f:
        return json.load(f)


def check_native(name, run):
    bad = []
    waves = KERNELS[name][3]
    if run["outcome"]["signal_value_after"] != 0:
        bad.append(f"{name}: completion signal {run['outcome']['signal_value_after']}")
    if len(run["halts"]) != waves or any(h["error"] for h in run["halts"]):
        bad.append(f"{name}: halts {run['halts']}")
    out = words(run["out"])
    if name == "ffi_events":
        if len(run["sendmsg"]) != waves or any(m["message"] != 9 or m["m0"] != 0x5A5A
                                                for m in run["sendmsg"]):
            bad.append(f"{name}: messages {run['sendmsg']}")
        for w in range(waves):
            r = out[64 * w:64 * w + 32]
            want = {8: 0x200000 >> 8, 9: 0, 13: (r[0] & ~0xFF) | 0x35, 15: r[0], 27: 0x5A5A}
            for k, v in want.items():
                if r[k] != v:
                    bad.append(f"{name}: wave {w} word {k} = {r[k]:#x}, expected {v:#x}")
    elif name == "ffi_gpr_idx":
        rows = [out[64 * i:64 * i + 64] for i in range(len(out) // 64)]
        for i, want in enumerate(gpr_idx_rows()):
            if rows[i] != want:
                lane = next(l for l in range(64) if rows[i][l] != want[l])
                bad.append(f"{name}: row {i} lane {lane} = {rows[i][lane]:#x}, expected "
                           f"{want[lane]:#x}")
    else:
        rows = [out[64 * i:64 * i + 64] for i in range(len(out) // 64)]
        per_pass = DPP_SDWA_ROWS + 2 * len(V5_ROWS)
        for p in range(2):
            for blk in range(2):
                base = p * per_pass + DPP_SDWA_ROWS + blk * len(V5_ROWS)
                for i, j in V5_PAIRS:
                    if rows[base + i] != rows[base + j]:
                        bad.append(f"{name}: pass {p} block {blk}: {V5_ROWS[i]} and "
                                   f"{V5_ROWS[j]} differ")
        if rows[2 * per_pass] != [0xA5A5A5A5] * 64:
            bad.append(f"{name}: a row past the {2 * per_pass} result rows changed")
    return bad


REGISTER_CALLBACKS = ("vgpr_read_callbacks", "vgpr_read_lanes", "vgpr_write_callbacks",
                      "vgpr_write_lanes", "sgpr_reads", "scalar_writes")


def dict_diff(ref, run, keep=lambda k: True):
    return sorted(x for x in set(ref) | set(run) if keep(x) and ref.get(x) != run.get(x))


def compare_runs(name, ref, run, label):
    """Failures (state, halts, messages, instruction counts) and notes: in lean mode the
    register callbacks are the adapter's (it publishes a read of each source operand on EXEC and
    one write per destination register), so their counts are reported per mnemonic, not
    checked."""
    bad, notes = [], []
    lean = label == "lean"
    for k in ("out", "halts", "sendmsg", "outcome", "events"):
        keep = (lambda x: x not in REGISTER_CALLBACKS) if lean and k == "events" else (lambda x: True)
        if isinstance(ref[k], dict):
            diff = dict_diff(ref[k], run[k], keep)
            if diff:
                bad.append(f"{name} {label}: {k} differ from native at "
                           + ", ".join(f"{x} ({ref[k].get(x)} native, {run[k].get(x)})"
                                       for x in diff[:6]))
        elif run[k] != ref[k]:
            bad.append(f"{name} {label}: {k} differ from native")
    diff = dict_diff(ref["callbacks"], run["callbacks"])
    if diff and not lean:
        bad.append(f"{name} {label}: register callbacks differ from native at "
                   + ", ".join(f"{x} ({ref['callbacks'].get(x)} native, {run['callbacks'].get(x)})"
                               for x in diff[:6]))
    for x in diff if lean else []:
        notes.append(f"  {name:13s} {label:6s} callbacks {x}: native {ref['callbacks'].get(x, 0)}, "
                     f"lean {run['callbacks'].get(x, 0)}")
    return bad, notes


COLS = ["served", "shadow_compared", "shadow_mismatched", "served_events", "served_dpp",
        "served_sdwa", "ub_lean", "shadow_ub_native", "shadow_ub_differ"]


def check_report(name, path, mode):
    with open(path) as f:
        rep = json.load(f)
    t = rep["totals"]
    rows = {r["class"]: r for r in rep["per_class"]}
    bad, lines = [], []
    for k in ("model_gap", "effect_unsupported", "shadow_mismatched", "not_covered"):
        if t.get(k, 0):
            gaps = {c: r.get("first_model_gap", "") for c, r in rows.items() if r.get(k, 0)}
            bad.append(f"{name} {mode}: {k} = {t[k]} ({gaps})")
    get = lambda c, k: rows.get(c, {}).get(k, 0)
    cmp = "served" if mode == "lean" else "shadow_compared"

    def need(c, k, why):
        if get(c, k) <= 0:
            bad.append(f"{name} {mode}: class {c} {k} = {get(c, k)} ({why})")

    if name == "ffi_events":
        for c in EVENT_CLASSES:
            need(c, cmp, "event class")
            need(c, "served_events", "event class")
        for c in HWREG_CLASSES:
            need(c, cmp, "HWREG class")
    elif name == "ffi_gpr_idx":
        for c in GPR_IDX_CLASSES:
            need(c, cmp, "VGPR indexing")
    else:
        for c in DPP_CLASSES:
            need(c, "served_dpp", "DPP path")
        for c in SDWA_CLASSES:
            need(c, "served_sdwa", "SDWA path")
        for c in V5_CLASSES.values():
            need(c, cmp, "docs/v5.md window")
    for c in sorted(rows, key=lambda c: rows[c]["class_id"]):
        r = rows[c]
        if mode == "shadow" and r.get("shadow_compared", 0) != r.get("served", 0):
            bad.append(f"{name} shadow: class {c} served {r.get('served', 0)}, compared "
                       f"{r.get('shadow_compared', 0)}")
        lines.append(f"  {name:13s} {mode:6s} {r['class_id']:5d} {c:22s} "
                     + " ".join(f"{k} {r.get(k, 0)}" for k in COLS))
    return bad, lines


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--exe", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--lib", required=True)
    ap.add_argument("--leanshared", required=True)
    ap.add_argument("--config", default=os.path.join(os.environ.get("RJ", ""),
                                                     "configs/gfx950_mi350x.json"))
    a = ap.parse_args()
    out = os.path.realpath(a.out)
    os.makedirs(out, exist_ok=True)
    exe = os.path.realpath(a.exe)
    lean = {"RJ_LEAN_BACKEND_LIB": a.lib, "RJ_LEAN_SHARED_LIB": a.leanshared}
    bad, lines, notes, v5 = [], [], [], {}
    for name in KERNELS:
        co = build_kernel(out, name)
        native = launch(exe, co, name, a.config, out, "native", {"RJ_EXECUTION_BACKEND": "native"})
        bad += check_native(name, native)
        for mode in ("lean", "shadow"):
            report = os.path.join(out, f"{name}-{mode}.report.json")
            log = os.path.join(out, f"{name}-{mode}.shadow.log")
            for f in (report, log):
                if os.path.exists(f):
                    os.remove(f)
            run = launch(exe, co, name, a.config, out, mode,
                         dict(lean, RJ_EXECUTION_BACKEND=mode, RJISA_FFI_REPORT=report,
                              RJISA_SHADOW_LOG=log))
            b, n = compare_runs(name, native, run, mode)
            bad += b
            notes += n
            b, l = check_report(name, report, mode)
            bad += b
            lines += l
            if name == "ffi_modifiers" and mode == "shadow":
                with open(report) as f:
                    v5 = {r["class_id"]: r for r in json.load(f)["per_class"]}
        ev = native["events"]
        print(f"{name}: native: {sum(v for k, v in ev.items() if k.startswith('executed:'))} "
              f"instructions, {len(native['halts'])} waves, {len(native['sendmsg'])} messages")
    for line in lines:
        print(line)
    print("docs/v5.md window classes and v_add_f32, ffi_modifiers shadow: compared / mismatched "
          "(of which DPP, SDWA)")
    for cid, c in sorted({**V5_CLASSES, 551: "VAddF32Vop2"}.items()):
        r = v5.get(cid, {})
        print(f"  {cid:5d} {c:18s} {r.get('shadow_compared', 0):5d} / "
              f"{r.get('shadow_mismatched', 0)} ({r.get('served_dpp', 0)}, "
              f"{r.get('served_sdwa', 0)})")
    if notes:
        print("lean mode register callbacks that differ from native (the adapter's reads and "
              "writes; reported, not checked):")
        for n in notes:
            print(n)
    for b in bad:
        print("FAIL", b)
    if bad:
        return 1
    print("PASSED: ffi_kernels (events, HWREG, DPP/SDWA, docs/v5.md windows, VGPR indexing)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
