#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Freeze or check the native gfx950 baseline launch (plan section 0, Phase 0 item 6).

Runs the harness built by tools/baseline/build_harness.py three times:
  baseline             --cpu-limit baseline --observers on   (the acceptance launch)
  baseline_unobserved  --cpu-limit baseline --observers off  (observation must not change memory)
  detected             --cpu-limit detected --observers on   (separately labelled tier run)
and reduces them to named check values (digests and small scalars).

  freeze  writes oracle/baseline/manifest.json and the frozen artifacts under
          oracle/baseline/gfx950/matmul_tiled/
  check   recomputes every check value and compares it with the manifest and the
          committed artifacts; exit status 1 on any difference

Usage: native_baseline.py {freeze|check} --root REPO --harness-dir DIR [--keep DIR]
Environment: RJ (pinned rocjitsu source), RJB (pinned Release build).
"""

import argparse
import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction

FIXTURE_ID = "gfx950:tests/kernels:matmul_tiled:n12-grid256-wg64"
KERNEL = "matmul_tiled"
N = 12
GRID = 256
BLOCK = 64
CONFIG = "configs/gfx950_mi350x.json"
FROZEN_DIR = "oracle/baseline/gfx950/matmul_tiled"
MANIFEST = "oracle/baseline/manifest.json"
PAGE = 4096
SEMANTICS = {0: "loose", 1: "bit_exact_best_effort", 2: "bit_exact_strict",
             3: "bit_exact_strict_with_fp_status", 7: "compatibility"}
CPU_LEVELS = {0: "baseline (scalar)", 1: "x86-64-v3", 2: "x86-64-v4", 3: "x86-64-zen4"}


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_file(path):
    with open(path, "rb") as f:
        return sha256_bytes(f.read())


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def read_image(path):
    data = open(path, "rb").read()
    assert len(data) % (8 + PAGE) == 0, path
    pages = {}
    for off in range(0, len(data), 8 + PAGE):
        (addr,) = struct.unpack_from("<Q", data, off)
        pages[addr] = data[off + 8:off + 8 + PAGE]
    return pages


def serialize_image(pages):
    return b"".join(struct.pack("<Q", a) + pages[a] for a in sorted(pages))


def mask_timing(pages, signal):
    """Zero amd_signal_t start_ts/end_ts (signal + 0x20, 16 bytes).

    The CP writes them from the host steady clock (vm/amdgpu/hsa_clock.h:20-47,
    completion_tracker.cpp:511-555), so they differ on every run.
    """
    out = dict(pages)
    base = signal & ~(PAGE - 1)
    off = (signal & (PAGE - 1)) + 0x20
    page = bytearray(out[base])
    start, end = struct.unpack_from("<QQ", page, off)
    page[off:off + 16] = bytes(16)
    out[base] = bytes(page)
    return out, (start, end)


def read_mem(pages, addr, size):
    out = bytearray()
    while len(out) < size:
        a = addr + len(out)
        page = pages[a & ~(PAGE - 1)]
        off = a & (PAGE - 1)
        out += page[off:off + min(PAGE - off, size - len(out))]
    return bytes(out)


def f32(bits):
    return struct.unpack("<f", struct.pack("<I", bits))[0]


def round_f32(x):
    """Round an exact rational to binary32, nearest-even (finite, normal range only)."""
    if x == 0:
        return 0
    sign = 0x80000000 if x < 0 else 0
    x = abs(x)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if Fraction(2) ** e > x:
        e -= 1
    while Fraction(2) ** (e + 1) <= x:
        e += 1
    assert -126 <= e <= 127, "outside the normal binary32 range"
    m = x * Fraction(2) ** (23 - e)
    q, r = divmod(m.numerator, m.denominator)
    if 2 * r > m.denominator or (2 * r == m.denominator and q & 1):
        q += 1
    if q == 1 << 24:
        q >>= 1
        e += 1
    return sign | ((e + 127) << 23) | (q & 0x7FFFFF)


def expected_outputs(a_bytes, b_bytes, n):
    """Return (fused, separate) binary32 references for C = A * B, k ascending from 0.0f.

    fused: every step is one correctly rounded fmaf (what v_fmac_f32 computes).
    separate: product and sum rounded separately (tests/matmul_test.cpp:53-63 cpu_matmul).
    """
    A = [Fraction(f32(w)) for w in struct.unpack(f"<{n * n}I", a_bytes)]
    B = [Fraction(f32(w)) for w in struct.unpack(f"<{n * n}I", b_bytes)]
    fused, separate = [], []
    for i in range(n):
        for j in range(n):
            s_f, s_s = 0, 0
            for k in range(n):
                p = A[i * n + k] * B[k * n + j]
                s_f = round_f32(Fraction(f32(s_f)) + p)
                s_s = round_f32(Fraction(f32(s_s)) + Fraction(f32(round_f32(p))))
            fused.append(s_f)
            separate.append(s_s)
    return fused, separate


def decode_kd(kd):
    (group, private, kernarg_size) = struct.unpack_from("<III", kd, 0)
    (entry,) = struct.unpack_from("<q", kd, 16)
    (rsrc3, rsrc1, rsrc2) = struct.unpack_from("<III", kd, 44)
    (props, preload) = struct.unpack_from("<HH", kd, 56)
    return {
        "group_segment_fixed_size": group,
        "private_segment_fixed_size": private,
        "kernarg_size": kernarg_size,
        "kernel_code_entry_byte_offset": entry,
        "compute_pgm_rsrc1": f"0x{rsrc1:08x}",
        "compute_pgm_rsrc2": f"0x{rsrc2:08x}",
        "compute_pgm_rsrc3": f"0x{rsrc3:08x}",
        "kernel_code_properties": f"0x{props:04x}",
        "kernarg_preload": f"0x{preload:04x}",
        "rsrc1.granulated_workitem_vgpr_count": rsrc1 & 0x3F,
        "rsrc1.granulated_wavefront_sgpr_count": (rsrc1 >> 6) & 0xF,
        "rsrc1.float_round_mode_32": (rsrc1 >> 12) & 3,
        "rsrc1.float_round_mode_16_64": (rsrc1 >> 14) & 3,
        "rsrc1.float_denorm_mode_32": (rsrc1 >> 16) & 3,
        "rsrc1.float_denorm_mode_16_64": (rsrc1 >> 18) & 3,
        "rsrc1.enable_dx10_clamp": (rsrc1 >> 21) & 1,
        "rsrc1.enable_ieee_mode": (rsrc1 >> 23) & 1,
        "rsrc2.user_sgpr_count": (rsrc2 >> 1) & 0x1F,
        "rsrc2.enable_sgpr_workgroup_id_x": (rsrc2 >> 7) & 1,
        "rsrc2.enable_vgpr_workitem_id": (rsrc2 >> 11) & 3,
        "rsrc3.accum_offset": ((rsrc3 & 0x3F) + 1) * 4,
    }


def wave_key(w):
    return (w["dispatch_id"], w["wg_id"], w["wave_in_group"])


def semantic_waves(waves):
    """Waves keyed by (dispatch, workgroup, wave), without scheduler placement and without
    the CU arithmetic flags the harness samples alongside (checked as wave_arithmetic_flags)."""
    out = []
    for w in sorted(waves, key=wave_key):
        out.append({k: v for k, v in w.items() if k not in ("placement", "arithmetic_flags")})
    return out


def run_harness(exe, rj, rjb, out, cpu_limit, observers):
    os.makedirs(out, exist_ok=True)
    cmd = [exe, "--kernel-object", os.path.join(rjb, "kernels", KERNEL + ".o"),
           "--kernel", KERNEL, "--config", os.path.join(rj, CONFIG), "--n", str(N),
           "--grid", str(GRID), "--block", str(BLOCK), "--cpu-limit", cpu_limit,
           "--observers", "on" if observers else "off", "--out", out]
    env = {k: v for k, v in os.environ.items() if k not in ("RJ_FORCE_SCALAR", "GLIBC_TUNABLES")}
    subprocess.run(cmd, check=True, env=env, cwd=out)
    with open(os.path.join(out, "launch.json")) as f:
        return json.load(f)


def tool_version(argv):
    try:
        r = subprocess.run(argv, capture_output=True, text=True)
        return r.stdout.splitlines()[0] if r.stdout else None
    except OSError:
        return None


def cmake_cache(rjb, keys):
    out = {}
    with open(os.path.join(rjb, "CMakeCache.txt")) as f:
        for line in f:
            name, _, value = line.rstrip("\n").partition("=")
            key = name.split(":")[0]
            if key in keys:
                out[key] = value
    return out


def reduce_run(run, outdir):
    """Check values and artifacts of one observed run."""
    lj = run
    launch = lj["launch"]
    sig = int(launch["signal"]["address"], 16)
    init = read_image(os.path.join(outdir, "memory_initial.bin"))
    final, (start_ts, end_ts) = mask_timing(read_image(os.path.join(outdir, "memory_final.bin")), sig)
    final_image = serialize_image(final)
    regions = launch["regions"]
    a_addr, b_addr, c_addr = (int(regions[r]["address"], 16) for r in "ABC")
    out_bytes = read_mem(final, c_addr, regions["C"]["output_bytes"])
    guard = read_mem(final, c_addr + regions["C"]["output_bytes"],
                     regions["C"]["bytes"] - regions["C"]["output_bytes"])
    canary = int(regions["C"]["canary"], 16)
    a_bytes = read_mem(init, a_addr, regions["A"]["bytes"])
    b_bytes = read_mem(init, b_addr, regions["B"]["bytes"])
    changed = sorted(a for a in set(init) | set(final) if init.get(a) != final.get(a))
    v = {
        "output_C_sha256": sha256_bytes(out_bytes),
        "memory_final_sha256": sha256_bytes(final_image),
        "signal_timestamps_ordered": 0 < start_ts < end_ts,
        "memory_final_pages": {f"0x{a:x}": sha256_bytes(p) for a, p in sorted(final.items())},
        "memory_changed_pages": [f"0x{a:x}" for a in changed],
        "guard_words_intact": guard == struct.pack("<I", canary) * (len(guard) // 4),
        "inputs_unchanged": (read_mem(final, a_addr, len(a_bytes)) == a_bytes
                             and read_mem(final, b_addr, len(b_bytes)) == b_bytes),
        "signal_value_after": struct.unpack("<q", read_mem(final, sig + 8, 8))[0],
        "outcome": lj["outcome"],
    }
    if lj.get("observers"):
        obs = lj["observed"]
        v.update({
            "waves_dispatched": obs["waves_dispatched"],
            "waves_halted": obs["waves_halted"],
            "waves_cancelled": obs["waves_cancelled"],
            "traps": obs["traps"],
            "dynamic_instructions": obs["instructions"],
            "cpu_flag_violations": obs["cpu_flag_violations"],
            "instruction_execution_errors": sorted({w["instruction_execution_error"]
                                                    for w in obs["final_waves"]}),
            "per_wave_instructions": obs["per_wave_instructions"],
            "wave_arithmetic_flags": sorted({w["arithmetic_flags"]
                                             for w in obs["initial_waves"] + obs["final_waves"]}),
            "instructions_sha256": sha256_bytes(canonical(obs["pcs"])),
            "initial_waves_sha256": sha256_bytes(canonical(semantic_waves(obs["initial_waves"]))),
            "final_waves_sha256": sha256_bytes(canonical(semantic_waves(obs["final_waves"]))),
            "placement_sha256": sha256_bytes(canonical(
                [[wave_key(w), w["placement"]] for w in sorted(obs["final_waves"], key=wave_key)]
                + [obs["halt_order"]])),
        })
    return v, out_bytes, a_bytes, b_bytes, final_image


def collect(root, harness_dir, rj, rjb, work):
    exe = os.path.join(harness_dir, "native_launch")
    with open(os.path.join(harness_dir, "build.json")) as f:
        build = json.load(f)
    runs = {}
    for name, cpu, obs in (("baseline", "baseline", True),
                           ("baseline_unobserved", "baseline", False),
                           ("detected", "detected", True)):
        d = os.path.join(work, name)
        runs[name] = (run_harness(exe, rj, rjb, d, cpu, obs), d)

    base, base_dir = runs["baseline"]
    launch = base["launch"]
    red, out_bytes, a_bytes, b_bytes, final_image = reduce_run(base, base_dir)
    red_u = reduce_run(*runs["baseline_unobserved"])[0]
    red_d = reduce_run(*runs["detected"])[0]
    fused, separate = expected_outputs(a_bytes, b_bytes, N)
    got = list(struct.unpack(f"<{N * N}I", out_bytes))
    tol_ok = all(abs(f32(g) - f32(s)) <= 1e-3 * abs(f32(s)) + 1e-6 for g, s in zip(got, separate))

    kd = bytes.fromhex(launch["kernel_descriptor"])
    flags = sorted(base["arithmetic"]["cu_flags"].items())
    eff = int(flags[0][0], 16) if len(flags) == 1 else None
    hp = base["host_probe"]
    ko = os.path.join(rjb, "kernels", KERNEL + ".o")
    lock = json.load(open(os.path.join(root, ".lake/packages/lean-rj-arith/inventory/upstream.lock.json")))
    libm_req = lock["host"]["libm_dispatch"]["probe"]

    checks = {
        # identity of everything the launch was built from
        "rocm_systems_commit": base["rocjitsu_version"].split("git revision: ")[1].split("\n")[0],
        "rocjitsu_build_id": build["rocjitsu_build_id"],
        "harness_source_sha256": sha256_file(os.path.join(root, "oracle/baseline/harness/native_launch.cpp")),
        "harness_binary_sha256": sha256_file(exe),
        "config_sha256": sha256_file(os.path.join(rj, CONFIG)),
        "kernel_source_sha256": sha256_file(os.path.join(rj, "tests/kernels", KERNEL + ".hip")),
        "kernel_object_sha256": sha256_file(ko),
        "code_object_sha256": sha256_file(os.path.join(base_dir, "code_object.elf")),
        "kernel_descriptor": launch["kernel_descriptor"],
        "kernel_object_address": launch["kernel_object"],
        "kernarg": launch["kernarg"],
        "aql_packet": launch["aql_packet"],
        "memory_initial_sha256": sha256_file(os.path.join(base_dir, "memory_initial.bin")),
        "memory_initial_pages": {f"0x{a:x}": sha256_bytes(p)
                                 for a, p in sorted(read_image(os.path.join(base_dir, "memory_initial.bin")).items())},
        "input_A_sha256": sha256_bytes(a_bytes),
        "input_B_sha256": sha256_bytes(b_bytes),
        # arithmetic policy and host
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
        # observed outcome and state
        **red,
        "output_matches_fused_reference": got == fused,
        "output_within_upstream_tolerance": tol_ok,
        # observation does not perturb memory
        "unobserved_memory_final_sha256": red_u["memory_final_sha256"],
        "unobserved_matches_observed": red_u["memory_final_sha256"] == red["memory_final_sha256"],
        # separately labelled detected-tier run
        "detected_tier_cu_flags": dict(sorted(runs["detected"][0]["arithmetic"]["cu_flags"].items())),
        "detected_tier_output_C_sha256": red_d["output_C_sha256"],
        "detected_tier_final_waves_sha256": red_d["final_waves_sha256"],
        "detected_tier_matches_baseline": (red_d["output_C_sha256"] == red["output_C_sha256"]
                                           and red_d["final_waves_sha256"] == red["final_waves_sha256"]),
    }

    obs = base["observed"]
    artifacts = {
        "code_object.gfx950.elf": open(os.path.join(base_dir, "code_object.elf"), "rb").read(),
        "memory_initial.bin": open(os.path.join(base_dir, "memory_initial.bin"), "rb").read(),
        "memory_final.bin": final_image,
        "output_C.bin": out_bytes,
        "waves_initial.json": json.dumps(semantic_waves(obs["initial_waves"]), indent=1).encode() + b"\n",
        "waves_final.json": json.dumps(semantic_waves(obs["final_waves"]), indent=1).encode() + b"\n",
        "instructions.json": json.dumps(obs["pcs"], indent=1).encode() + b"\n",
    }
    checks["artifacts"] = {k: sha256_bytes(v) for k, v in sorted(artifacts.items())}

    cache = cmake_cache(rjb, {"CMAKE_BUILD_TYPE", "CMAKE_CXX_COMPILER", "CMAKE_C_COMPILER",
                              "CMAKE_CXX_FLAGS", "ROCJITSU_HOST_CPU_BASELINE", "AMDCXX",
                              "ROCM_PATH", "CLANG_OFFLOAD_BUNDLER"})
    describe = {
        "kernel_descriptor_fields": decode_kd(kd),
        "effective_flags": None if eff is None else {
            "value": f"0x{eff:016x}",
            "cpu_level": CPU_LEVELS.get(eff & 0xF, "unknown"),
            "cpu_features": f"0x{eff & 0xFFF0:x}",
            "semantics_mode": (eff >> 16) & 7,
            "semantics_name": SEMANTICS.get((eff >> 16) & 7),
        },
        "rocjitsu_version": base["rocjitsu_version"],
        "host": {k: hp[k] for k in ("rj_cpu_name", "cpuid")},
        "build": {k: build[k] for k in ("compiler", "compiler_version", "compile_template",
                                        "compile_flags", "link_template", "link_flags",
                                        "link_flags_dropped", "link_libraries", "linked_inputs")},
        "rocjitsu_cmake_cache": cache,
        "device_toolchain": {
            "amdclang++": tool_version([cache.get("AMDCXX", "/opt/rocm/lib/llvm/bin/amdclang++"), "--version"]),
            "rocm_version": open("/opt/rocm/.info/version").read().strip()
            if os.path.exists("/opt/rocm/.info/version") else None,
            "fixture_compile": "amdclang++ -x hip --offload-arch=gfx950 --rocm-path=/opt/rocm "
                               "-fno-exceptions -fPIC -c -O2 (cmake/rj_add_device_kernel.cmake)",
        },
        "dynamic_mnemonics": sorted({p["mnemonic"] for p in obs["pcs"]}),
        "halt_order": obs["halt_order"],
    }
    return checks, artifacts, describe, base


def manifest_doc(checks, describe, base, rj, rjb):
    launch = base["launch"]
    return {
        "schema": "lean-rj-isa/native-baseline/v1",
        "fixture_id": FIXTURE_ID,
        "pins": {"rocm_systems": checks["rocm_systems_commit"], "rocjitsu": "emulation/rocjitsu",
                 "rjb": rjb, "rj": rj},
        "code_object": {
            "source": f"$RJ/tests/kernels/{KERNEL}.hip",
            "host_object": f"$RJB/kernels/{KERNEL}.o",
            "host_object_sha256": checks["kernel_object_sha256"],
            "device_elf": f"{FROZEN_DIR}/code_object.gfx950.elf",
            "device_elf_sha256": checks["code_object_sha256"],
            "loader": "rocjitsu::Executable(host .o) -> code_object(ROCJITSU_CODE_TARGET_GFX950, 0) "
                      "-> load_to_memory(base); PT_LOAD segments at base + p_vaddr",
            "symbol": KERNEL, "kd_symbol": KERNEL + ".kd",
        },
        "kernel_descriptor": {"address": launch["kernel_object"], "bytes": launch["kernel_descriptor"],
                              "fields": describe["kernel_descriptor_fields"]},
        "launch": {
            "config": f"$RJ/{CONFIG}", "config_sha256": checks["config_sha256"],
            "code_object_base": launch["code_object_base"], "text_vaddr": launch["text_vaddr"],
            "grid": launch["grid"], "workgroup": launch["workgroup"],
            "workgroups": GRID // BLOCK, "n": N,
            "kernarg_address": launch["kernarg_address"], "kernarg": launch["kernarg"],
            "kernarg_layout": "u64 A, u64 B, u64 C, u32 N, 4 zero bytes",
            "aql_packet": launch["aql_packet"],
            "aql_packet_fields": "KERNEL_DISPATCH, acquire+release SYSTEM, setup dims=1, "
                                 "completion_signal = signal address",
            "queue": launch["queue"], "signal": launch["signal"], "regions": launch["regions"],
            "engine_threads": 1, "dispatch_threads": 1, "load_config_host_threads": 1,
            "inputs": "A[i] = float(i % 17) * 0.1f, B[i] = float(i % 13) * 0.1f "
                      "(tests/matmul_test.cpp:318-321); C and its 64 guard words = 0xa5a5a5a5",
        },
        "arithmetic_policy": {
            "semantics": describe["effective_flags"],
            "cpu_limit": "ComputeUnitCore::limit_arithmetic_cpu_level(RJ_CPU_BASELINE) on all "
                         f"{base['arithmetic']['num_cus']} CUs after engine->create() "
                         "(compute_unit.h:928 -> arithmetic_policy.cpp:68-71)",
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
            "device": describe["device_toolchain"],
        },
        "expected_outcome": {
            "exit": "every wave reaches s_endpgm; completion signal 1 -> 0; no CU active; "
                    "no trap, cancellation or instruction execution error",
            "output": "C[0:N*N] equals the sequential fmaf reference bit for bit and the upstream "
                      "tolerance check (matmul_test.cpp:339-351); the 64 guard words keep the "
                      "canary; A and B are unchanged",
            "waves": "4 workgroups x 1 wave: workgroups 0-1 full, workgroup 2 has 16 lanes in "
                     "bounds, workgroup 3 exits through s_cbranch_execz",
        },
        "observation_boundary": {
            "memory": "every resident page of GpuMemory (SparseMemory::for_each_page) after "
                      "engine->run() returns and soc->flush_all() has written back the caches, "
                      "with the completion signal's start_ts/end_ts (signal + 0x20, 16 bytes) "
                      "zeroed: the CP writes them from the host steady clock "
                      "(hsa_clock.h:20-47, completion_tracker.cpp:511-555)",
            "wave_live_outs": "BaselineObserver::onAmdgpuWavefrontHalted, called from "
                              "Wavefront::halt() (wavefront.cpp:390) after s_endpgm executes and "
                              "before free_wavefront_resources; keyed by (dispatch_id, wg_id, "
                              "wave_in_group); EXEC, VCC, M0, STATUS, MODE, TRAPSTS, TTMP0-15, "
                              "SGPRs [0, num_sgprs), num_vgprs VGPRs x 64 lanes in unified "
                              "allocation order (v0.. below accum_vgpr_base, then AccVGPRs a0.. "
                              "read at rocjitsu VGPR 256 + n, wavefront.h:181-187), PC offset "
                              "from the code object base",
            "launch_state": "onAmdgpuWavefrontDispatched (command_processor.cpp:2941-2943), after "
                            "init_wavefront_regs and before the wave's first instruction, same fields",
            "instructions": "onAmdgpuBeforeExecuteInstruction(pc, inst, wf, fetch_window) for "
                            "every synchronously executed instruction: per PC words, mnemonic, "
                            "disassembly and count",
            "not_observed": "caches, LDS (none allocated), scratch (none), CP internal state, "
                            "timing; placement and halt order are recorded and checked but are "
                            "scheduler artifacts, not semantic state",
        },
        "dynamic_mnemonics": describe["dynamic_mnemonics"],
        "halt_order": describe["halt_order"],
        "checks": checks,
    }


def compare(expected, actual, prefix=""):
    diffs = []
    if isinstance(expected, dict) and isinstance(actual, dict):
        for k in sorted(set(expected) | set(actual)):
            if k not in expected or k not in actual:
                diffs.append(f"{prefix}{k}: only in {'manifest' if k in expected else 'run'}")
            else:
                diffs += compare(expected[k], actual[k], f"{prefix}{k}.")
    elif expected != actual:
        diffs.append(f"{prefix.rstrip('.')}: manifest {expected!r} != run {actual!r}")
    return diffs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["freeze", "check"])
    ap.add_argument("--root", required=True)
    ap.add_argument("--harness-dir", required=True)
    ap.add_argument("--keep", help="keep the raw harness outputs in this directory")
    a = ap.parse_args()
    rj, rjb = os.environ.get("RJ"), os.environ.get("RJB")
    if not rj or not rjb:
        sys.exit("native_baseline: RJ and RJB must be set")
    root = os.path.realpath(a.root)
    work = a.keep or tempfile.mkdtemp(prefix="rjisa-baseline-")
    if a.keep:
        shutil.rmtree(work, ignore_errors=True)
        os.makedirs(work)
    checks, artifacts, describe, base = collect(root, a.harness_dir, rj, rjb, work)

    hard = {
        "outcome.signal_value_after == 0": base["outcome"]["signal_value_after"] == 0,
        "no CU active after run": not base["outcome"]["any_cu_active_after"],
        "4 waves dispatched and halted": checks["waves_dispatched"] == 4 and checks["waves_halted"] == 4,
        "no cancellation or trap": checks["waves_cancelled"] == 0 and checks["traps"] == 0,
        "no instruction execution error": checks["instruction_execution_errors"] == [0],
        "every CU at CPU level 0": all(int(k, 16) & 0xFFFF == 0 for k in checks["arithmetic_cu_flags"]),
        "no per-instruction CPU flag violation": checks["cpu_flag_violations"] == 0,
        "output matches fused reference": checks["output_matches_fused_reference"],
        "output within upstream tolerance": checks["output_within_upstream_tolerance"],
        "guard words intact": checks["guard_words_intact"],
        "inputs unchanged": checks["inputs_unchanged"],
        "unobserved run gives the same memory": checks["unobserved_matches_observed"],
        "signal timestamps written in order": checks["signal_timestamps_ordered"],
        "libm probe matches lean-rj-arith lock": checks["host_libm_probe_matches_lean_rj_arith_lock"],
    }
    failed = [k for k, ok in hard.items() if not ok]
    for k, ok in hard.items():
        print(f"{'ok  ' if ok else 'FAIL'} {k}")

    frozen = os.path.join(root, FROZEN_DIR)
    if a.mode == "freeze":
        if failed:
            sys.exit("native_baseline: refusing to freeze a launch that fails its expectations")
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
    diffs = compare(manifest["checks"], checks, "checks.")
    for name, digest in checks["artifacts"].items():
        path = os.path.join(frozen, name)
        if not os.path.exists(path) or sha256_file(path) != digest:
            diffs.append(f"artifact {FROZEN_DIR}/{name} differs from this run")
    n_values = sum(len(v) if isinstance(v, dict) else 1 for v in checks.values())
    for d in diffs:
        print("DIFF", d)
    if diffs or failed:
        print(f"native_baseline: FAIL ({len(diffs)} differences, {len(failed)} failed expectations)")
        sys.exit(1)
    print(f"native_baseline: PASS {FIXTURE_ID}: {len(checks)} checks ({n_values} values) and "
          f"{len(artifacts)} artifacts match {MANIFEST}")


if __name__ == "__main__":
    main()
