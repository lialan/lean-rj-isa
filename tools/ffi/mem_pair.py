#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""The resident-page store/load check of the Level B backend (docs/ffi.md, "Memory requests";
plan Phase 1, last paragraph).

  mem_pair.py --exe HARNESS --out DIR --lib LIB --leanshared LIBLEANSHARED [--config CONFIG]

Assembles ffi/test/mem_pair.s (ROCm clang and ld.lld), runs HARNESS (ffi/test/mem_pair_launch.cpp
built by build_ffi_harness.py) natively, in lean mode and in shadow mode with LIB, and checks:
  * the native run computes the expected values: buf[l], out[l], out[64 + l], out[192 + l] and
    the returned registers v6, v7, v8 equal l * 0x01010101 + n; out[128 + l] and v9 equal src[l];
    the completion signal is 0;
  * the lean and shadow runs equal the native run: plugin event counts (instructions, memory
    routing and routed accesses per mnemonic, register callbacks), every routed access (route,
    lanes, addresses), the returned registers and the final bytes of the three pages;
  * the reports: each pilot memory class (180 s_load_dword, 1241 ds_write_b32, 1374
    buffer_load_dword, 1448 flat_load_dword, 1456 flat_store_dword) served with its memory request
    (lean: served_memory equal to the class's dynamic count, no fallback) and compared field by
    field (shadow: shadow_compared and served_memory equal to the count, no mismatch).
Prints served / compared / mismatched per pilot class. Exit status 1 on any failure.
"""

import argparse
import json
import os
import subprocess
import sys

ROOT = os.path.realpath(os.path.join(os.path.dirname(__file__), "..", ".."))
LLVM = "/opt/rocm/lib/llvm/bin"
N = 0x1234
# Pilot memory classes and their dynamic count in mem_pair.s (one wave).
PILOT = {180: ("SLoadDwordSmem", 1), 1241: ("DsWriteB32Ds", 1), 1374: ("BufferLoadDwordMubuf", 1),
         1448: ("FlatLoadDwordFlat", 2), 1456: ("FlatStoreDwordFlat", 5)}


def words(hexs):
    b = bytes.fromhex(hexs)
    return [int.from_bytes(b[i:i + 4], "little") for i in range(0, len(b), 4)]


def build_kernel(out):
    obj, co = os.path.join(out, "mem_pair.o"), os.path.join(out, "mem_pair.co")
    subprocess.run([f"{LLVM}/clang", "-x", "assembler", "-target", "amdgcn-amd-amdhsa",
                    "-mcpu=gfx950", "-c", os.path.join(ROOT, "ffi/test/mem_pair.s"), "-o", obj],
                   check=True)
    subprocess.run([f"{LLVM}/ld.lld", "-shared", obj, "-o", co], check=True)
    return co


def launch(exe, co, config, out, label, env):
    d = os.path.join(out, label)
    os.makedirs(d, exist_ok=True)
    e = dict(os.environ)
    e.update(env)
    with open(os.path.join(d, "stderr.log"), "w") as err:
        r = subprocess.run([exe, co, config, d], env=e, stdout=err, stderr=err)
    if r.returncode:
        sys.exit(f"mem_pair: {label} run failed ({r.returncode}), see {d}/stderr.log")
    with open(os.path.join(d, "mem_pair.json")) as f:
        return json.load(f)


def check_values(run):
    bad = []
    buf, outw, src = (words(run["pages"][k]) for k in ("buf", "out", "src"))
    if run["outcome"]["signal_value_after"] != 0:
        bad.append(f"completion signal {run['outcome']['signal_value_after']}")
    if len(run["returned"]) != 1:
        return bad + [f"{len(run['returned'])} halted waves"]
    regs = [words(v) for v in run["returned"][0]["vgprs"]]  # v6..v9
    for l in range(64):
        v = (l * 0x01010101 + N) & 0xFFFFFFFF
        want = {"buf": (buf[l], v), "out": (outw[l], v), "out+64": (outw[64 + l], v),
                "out+128": (outw[128 + l], src[l]), "out+192": (outw[192 + l], v),
                "v6": (regs[0][l], v), "v7": (regs[1][l], v), "v8": (regs[2][l], v),
                "v9": (regs[3][l], src[l])}
        for k, (got, exp) in want.items():
            if got != exp:
                bad.append(f"lane {l} {k}: {got:#010x}, expected {exp:#010x}")
    if outw[256:] != [0xA5A5A5A5] * (1024 - 256):
        bad.append("out page changed past the four result rows")
    return bad


def compare_runs(ref, run, label):
    bad = []
    for k in ("events", "accesses", "returned", "pages", "outcome"):
        if run[k] != ref[k]:
            if isinstance(ref[k], dict):
                diff = sorted(x for x in set(ref[k]) | set(run[k]) if ref[k].get(x) != run[k].get(x))
                bad.append(f"{label}: {k} differ from native at {diff[:8]}")
            else:
                bad.append(f"{label}: {k} differ from native")
    return bad


def check_report(path, mode):
    with open(path) as f:
        rep = json.load(f)
    rows = {r["class_id"]: r for r in rep["per_class"]}
    bad, lines = [], []
    if rep["totals"].get("effect_unsupported", 0) or rep["totals"].get("shadow_mismatched", 0):
        bad.append(f"{mode}: totals {rep['totals']}")
    for cid, (name, n) in PILOT.items():
        r = rows.get(cid, {})
        served, mem, cmp, mis = (r.get(k, 0) for k in ("served", "served_memory",
                                                       "shadow_compared", "shadow_mismatched"))
        lines.append(f"  {mode:6s} {cid:5d} {name:22s} served {served} (memory {mem}), "
                     f"compared {cmp}, mismatched {mis}")
        want = {"served": n, "served_memory": n, "model_gap": 0, "effect_unsupported": 0}
        if mode == "shadow":
            want.update({"shadow_compared": n, "shadow_mismatched": 0})
        for k, v in want.items():
            if r.get(k, 0) != v:
                bad.append(f"{mode}: class {cid} {name} {k} = {r.get(k, 0)}, expected {v}")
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
    co = build_kernel(out)
    exe = os.path.realpath(a.exe)
    lean = {"RJ_LEAN_BACKEND_LIB": a.lib, "RJ_LEAN_SHARED_LIB": a.leanshared}
    native = launch(exe, co, a.config, out, "native", {"RJ_EXECUTION_BACKEND": "native"})
    bad = check_values(native)
    lines = []
    for mode in ("lean", "shadow"):
        report = os.path.join(out, f"{mode}.report.json")
        log = os.path.join(out, f"{mode}.shadow.log")
        run = launch(exe, co, a.config, out, mode,
                     dict(lean, RJ_EXECUTION_BACKEND=mode, RJISA_FFI_REPORT=report,
                          RJISA_SHADOW_LOG=log))
        bad += compare_runs(native, run, mode)
        b, l = check_report(report, mode)
        bad += b
        lines += l
    ev = native["events"]
    print(f"mem_pair: native: {len(native['accesses'])} routed accesses, "
          f"{sum(v for k, v in ev.items() if k.startswith('executed:'))} instructions, "
          f"{ev.get('vgpr_read_callbacks', 0)} VGPR read / {ev.get('vgpr_write_callbacks', 0)} "
          f"VGPR write callbacks; lean and shadow equal to native: "
          f"{'no' if any('differ' in b for b in bad) else 'yes'}")
    for line in lines:
        print(line)
    for b in bad:
        print("FAIL", b)
    if bad:
        return 1
    print("PASSED: mem_pair (prepared requests, event counts, returned registers, final bytes)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
