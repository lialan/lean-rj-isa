#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Launch-state fixtures (docs/launch.md): objects, inputs, native records, manifest.

  launch_fixtures.py objects   [--out DIR]             rebuild the committed code objects
  launch_fixtures.py fixtures                          rewrite oracle/launch/fixtures.json
  launch_fixtures.py unpack    --out DIR               decompress the objects (sha256-checked)
  launch_fixtures.py record    --exporter EXE --records DIR [--jobs N] [--only NAME]...
  launch_fixtures.py manifest  --records DIR --build-json FILE
  launch_fixtures.py check     [--records DIR] [--build-json FILE]

Objects (oracle/launch/objects/<name>.gz, gzip without timestamps): the gfx950 kernels of the
pinned rocjitsu build ($RJB/kernels: device ELFs, host fatbins, the relocatable cdna4 Triton
objects), objects for other targets, a raw offload bundle, the synthetic kernels of
oracle/launch/src/enables.s and the FFI kernel ffi/test/mem_pair.s (assembled and linked with
the ROCm clang and ld.lld), a truncated ELF and an empty file. The pilot code object is read
from oracle/pilot (committed there).

Fixtures (oracle/launch/fixtures.json, schema rjisa-launch-inputs/1): one launch each: object,
kernel, grid, workgroup, dimension count, code base, kernarg address, kernarg (raw bytes, or
explicit arguments by explicit-argument index plus the hidden-argument rule), buffers, dynamic
group and private segment sizes. Values that are addresses or 64-bit are "0x" hex strings.

Records (<records>/<name>.json.gz, schema rjisa-launch-record/1): the fixture's name and digest,
the object digest, the exporter's exit code, its launch.json (object and config paths replaced
by the object name and the config path relative to RJ) and the nonzero memory pages of
memory.bin outside the harness queue (ring, read/write pointers, doorbell) and signal pages.

Manifest (inventory/isa/cdna4/launch_manifest.json): exporter source digest, rocjitsu build id
and compiler; config digest; object, fixture-file and record digests (of the uncompressed
bytes). `check` recomputes every digest from the tree; with --build-json it also requires the
exporter build to match.

Environment: RJ (pinned emulation/rocjitsu), RJB (pinned rocjitsu build).
"""

import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.realpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
RJ = os.environ.get("RJ", os.path.expanduser("~/rj-arith-upstream/rocm-systems/emulation/rocjitsu"))
RJB = os.environ.get("RJB", os.path.expanduser("~/rj-arith-upstream/build-rocjitsu-e74d2436"))
LLVM_BIN = "/opt/rocm/lib/llvm/bin"
OBJ_DIR = os.path.join(ROOT, "oracle/launch/objects")
FIXTURES = os.path.join(ROOT, "oracle/launch/fixtures.json")
MANIFEST = os.path.join(ROOT, "inventory/isa/cdna4/launch_manifest.json")
EXPORTER_SRC = "oracle/launch/src/launch_export.cpp"
CONFIG = "configs/gfx950_mi350x.json"
PILOT = "oracle/pilot/gfx950/pilot_alu/code_object.gfx950.elf"
PAGE = 4096
# Harness pages (launch_export.cpp): AQL ring, read/write pointers and doorbell, signal.
HARNESS_PAGES = {0xF0000000, 0xF0010000, 0x500000}

RJB_OBJECTS = [
    "vector_add.o", "vector_add_probe_gfx950.o", "virtual_lds_smoke.o", "scratch_spill_probe.o",
    "matmul_naive.o", "matmul_tiled.o", "matmul_mfma.o", "matmul_mfma_16x16.o",
    "multikernel_indirect_branch.o", "multikernel_indirect_branch_part0.o",
    "multikernel_indirect_branch_part1.o", "cvt_pk_bf16_f32.o", "dynamic_copy_loop.o",
    "triton_cdna4_matmul_dynamic_32x32x64.hsaco", "triton_cdna4_matmul_buffer_async_1024.hsaco",
    "triton_cdna4_flash_attention_buffer_async_1024.hsaco",
    "triton_cdna4_flash_attention_no_async_1024.hsaco",
    "triton_cdna4_matmul_dynamic_32x32x64.asm.o", "triton_cdna4_matmul_buffer_async_1024.asm.o",
    "triton_cdna4_flash_attention_buffer_async_1024.asm.o",
    "triton_cdna4_flash_attention_no_async_1024.asm.o",
    "hipkittens_bf16fp32_256_256_64_32_with16x32.hsaco",
    "hipkittens_bf16fp32_256_256_64_32_with32x16.hsaco",
    "hipkittens_bf16fp32_256_256_64_32_with16x32.asm.o",
    "hipkittens_bf16fp32_256_256_64_32_with32x16.asm.o",
    "callable_sgpr_probe_gfx950.hsaco", "fault_injection_pc_global.hsaco",
    "rj_nop_probe_gfx950.hsaco", "rj_nop_probe_gfx950.bundle", "vector_add_gfx90a.o",
    "vector_add_gfx1201.o", "relocation_function_table_dispatch.o",
    "relocation_function_table_dispatch_gfx1250.hsaco", "triton_cdna3_matmul_dynamic_32x32x64.hsaco",
]
ASM_OBJECTS = {"enables.co": "oracle/launch/src/enables.s", "mem_pair.co": "ffi/test/mem_pair.s"}
TRUNCATED_BYTES = 0x200


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_file(path):
    with open(path, "rb") as f:
        return sha256_bytes(f.read())


def gz_bytes(data):
    return gzip.compress(data, compresslevel=9, mtime=0)


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def object_origins():
    o = {n: f"$RJB/kernels/{n}" for n in RJB_OBJECTS}
    o.update({n: src for n, src in ASM_OBJECTS.items()})
    o["truncated.co"] = f"the first {TRUNCATED_BYTES:#x} bytes of enables.co"
    o["empty.bin"] = "an empty file"
    o["pilot_alu.elf"] = PILOT
    return o


def object_path(name):
    return os.path.join(ROOT, PILOT) if name == "pilot_alu.elf" else os.path.join(OBJ_DIR, name + ".gz")


def read_object(name):
    with open(object_path(name), "rb") as f:
        data = f.read()
    return data if name == "pilot_alu.elf" else gzip.decompress(data)


def assemble(src, tmp):
    obj = os.path.join(tmp, "k.o")
    co = os.path.join(tmp, "k.co")
    subprocess.run([f"{LLVM_BIN}/clang", "-x", "assembler", "-target", "amdgcn-amd-amdhsa",
                    "-mcpu=gfx950", "-c", "-o", obj, os.path.join(ROOT, src)], check=True)
    subprocess.run([f"{LLVM_BIN}/ld.lld", "-shared", "-o", co, obj], check=True)
    with open(co, "rb") as f:
        return f.read()


def cmd_objects(a):
    out = a.out or OBJ_DIR
    os.makedirs(out, exist_ok=True)
    blobs = {}
    for n in RJB_OBJECTS:
        with open(os.path.join(RJB, "kernels", n), "rb") as f:
            blobs[n] = f.read()
    with tempfile.TemporaryDirectory() as tmp:
        for n, src in ASM_OBJECTS.items():
            blobs[n] = assemble(src, tmp)
    blobs["truncated.co"] = blobs["enables.co"][:TRUNCATED_BYTES]
    blobs["empty.bin"] = b""
    for n, b in sorted(blobs.items()):
        with open(os.path.join(out, n + ".gz"), "wb") as f:
            f.write(gz_bytes(b))
    print(f"objects: {len(blobs)} written to {out}")


# ---------------------------------------------------------------------------------------------
# Fixtures

A, B, C = "0x100000", "0x200000", "0x300000"


def u64(i, v):
    return {"index": i, "u64": v}


def u32(i, v):
    return {"index": i, "u32": v}


def fx(name, obj, kernel, grid, wg, dims=1, kernarg=None, buffers=(), group=0, priv=0,
       code_base="0x10000", kernarg_address="0x400000", note=""):
    g = list(grid) + [1] * (3 - len(grid))
    w = list(wg) + [1] * (3 - len(wg))
    return {"name": name, "code_object": obj, "kernel": kernel, "grid": g, "workgroup": w,
            "dims": dims, "code_base": code_base, "kernarg_address": kernarg_address,
            "kernarg": kernarg if kernarg is not None else {"args": [], "hidden": "clr"},
            "buffers": list(buffers), "group_segment_size": group, "private_segment_size": priv,
            "note": note}


def args(*xs, hidden="clr"):
    return {"args": list(xs), "hidden": hidden}


def raw(hexstr):
    return {"hex": hexstr.replace(" ", "")}


def ramp(addr, size, start, step):
    return {"address": addr, "size": size, "ramp32": [start, step]}


def word(addr, size, w):
    return {"address": addr, "size": size, "word": w}


def words_hex(*ws):
    return "".join(int(w).to_bytes(4, "little").hex() for w in ws)


def fixture_list():
    abc = lambda n: args(u64(0, A), u64(1, B), u64(2, C), u32(3, n))  # noqa: E731
    mk = lambda n: args(u64(0, A), u64(1, B), u32(2, n))  # noqa: E731
    mk_obj = "multikernel_indirect_branch.o"
    enables_kernarg = raw(words_hex(*[0x01010101 * (k + 1) for k in range(8)]))
    pilot_kernarg = raw("0000100000000000 0000200000000000 0000300000000000 5000000000000000")
    tiled_kernarg = raw("0000100000000000 0000200000000000 0000300000000000 0c00000000000000")
    mem_pair_kernarg = raw("0000300000000000 0000310000000000 0000320000000000 1100000000000000")
    hk_globals = {"index": 0, "hex": bytes(range(1, 169)).hex()}
    F = [
        # HIP kernels (host fatbins with one gfx950 bundle)
        fx("vector_add_partial", "vector_add.o", "vector_add", [130], [64], kernarg=abc(130),
           buffers=[ramp(A, 520, 0x3F800000, 1), ramp(B, 520, 0x40000000, 3)],
           note="3 workgroups, the last wave with 2 lanes"),
        fx("vector_add_40wg", "vector_add.o", "vector_add", [10240], [256], kernarg=abc(10240),
           note="40 workgroups of 4 waves: shader engine 0, round robin over its CUs, second slots"),
        fx("vector_add_bases", "vector_add.o", "vector_add", [64], [64], kernarg=abc(64),
           code_base="0x1230000", kernarg_address="0x7fff0000",
           note="non-default code base and kernarg address"),
        fx("vector_add_probe", "vector_add_probe_gfx950.o", "vector_add", [256], [128],
           kernarg=abc(256)),
        fx("virtual_lds_smoke_30wg", "virtual_lds_smoke.o", "virtual_lds_smoke", [3840], [128],
           kernarg=mk(3840),
           note="108288 bytes of LDS: one workgroup per CU, shader engines 0-3 in order"),
        fx("scratch_spill_probe", "scratch_spill_probe.o", "scratch_spill_probe", [256], [128],
           kernarg=args(u64(0, A), u32(1, 7), u32(2, 9)), note="272-byte private segment"),
        fx("matmul_naive_2d", "matmul_naive.o", "matmul_naive", [50, 30], [10, 5], dims=2,
           kernarg=abc(50), note="2D, 30 workgroups of one 50-lane wave"),
        fx("matmul_tiled_baseline", "matmul_tiled.o", "matmul_tiled", [256], [64],
           kernarg=tiled_kernarg, buffers=[ramp(A, 576, 0x3F800000, 0x1000),
                                           ramp(B, 576, 0x40000000, 0x800)]),
        fx("matmul_mfma", "matmul_mfma.o", "matmul_mfma", [64], [64], kernarg=abc(16)),
        fx("matmul_mfma_16x16", "matmul_mfma_16x16.o", "matmul_mfma_16x16", [64], [64],
           kernarg=args(u64(0, A), u64(1, B), u64(2, C))),
        fx("multikernel_a_3d", mk_obj, "multikernel_indirect_branch_a", [130, 3, 2], [64, 1, 2],
           dims=3, kernarg=mk(130), note="3D hidden block counts, group sizes and remainders"),
        fx("multikernel_b", mk_obj, "multikernel_indirect_branch_b", [128], [64], kernarg=mk(128)),
        fx("multikernel_c_zero_hidden", mk_obj, "multikernel_indirect_branch_c", [128], [64],
           kernarg=args(u64(0, A), u64(1, B), u32(2, 128), hidden="zero")),
        fx("multikernel_d", mk_obj, "multikernel_indirect_branch_d", [192], [64], kernarg=mk(192)),
        fx("multikernel_e", mk_obj, "multikernel_indirect_branch_e", [64], [32], kernarg=mk(64)),
        fx("multikernel_scall", mk_obj, "multikernel_indirect_branch_scall", [128], [128],
           kernarg=mk(128)),
        fx("multikernel_setpc", mk_obj, "multikernel_indirect_branch_setpc", [128], [64],
           kernarg=mk(128)),
        fx("multikernel_part0_b", "multikernel_indirect_branch_part0.o",
           "multikernel_indirect_branch_b", [128], [64], kernarg=mk(128)),
        fx("multikernel_part1_setpc", "multikernel_indirect_branch_part1.o",
           "multikernel_indirect_branch_setpc", [128], [64], kernarg=mk(128)),
        fx("cvt_pk_bf16_f32", "cvt_pk_bf16_f32.o", "cvt_pk_bf16_f32_kernel", [64], [64],
           kernarg=args(u64(0, A), u64(1, B)), buffers=[ramp(A, 512, 0x3F800000, 0x10001)]),
        fx("dynamic_copy_loop", "dynamic_copy_loop.o", "dynamic_copy_loop", [1000], [100],
           kernarg=args(u64(0, A), u64(1, B), u32(2, 1000), u32(3, 3), u32(4, 5)),
           note="10 workgroups of a full and a 36-lane wave"),
        # Triton cdna4 device objects (code object V5)
        fx("triton_matmul_dynamic", "triton_cdna4_matmul_dynamic_32x32x64.hsaco",
           "triton_cdna4_matmul_kernel", [1024], [256],
           kernarg=args(u64(0, A), u64(1, B), u64(2, C), u32(3, 64), u32(4, 64), u32(5, 64))),
        fx("triton_matmul_async", "triton_cdna4_matmul_buffer_async_1024.hsaco",
           "matmul_async_buffer_load_lds", [512], [256],
           kernarg=args(u64(0, A), u64(1, B), u64(2, C))),
        fx("triton_fa_async_2d", "triton_cdna4_flash_attention_buffer_async_1024.hsaco",
           "flash_attention_fwd_async_buffer_kernel", [512, 3], [256], dims=2,
           kernarg=args(u64(0, A), u64(1, B), u64(2, C), u64(3, "0x400000000"), u32(4, 0x3E000000))),
        fx("triton_fa_no_async_3d", "triton_cdna4_flash_attention_no_async_1024.hsaco",
           "flash_attention_fwd_no_async_kernel", [256, 2, 2], [256], dims=3,
           kernarg=args(u64(0, A), u64(1, B), u64(2, C), u64(3, "0x400000000"), u32(4, 0x3E000000))),
        # HipKittens (code object V6), dynamic LDS
        fx("hipkittens_16x32", "hipkittens_bf16fp32_256_256_64_32_with16x32.hsaco",
           "_Z8micro_tk13micro_globalsiii", [1024], [512], group=65536,
           kernarg=args(hk_globals, u32(1, 256), u32(2, 256), u32(3, 64)),
           note="2 workgroups of 8 waves, 64 KiB dynamic LDS"),
        fx("hipkittens_32x16_2d", "hipkittens_bf16fp32_256_256_64_32_with32x16.hsaco",
           "_Z8micro_tk13micro_globals", [512, 2], [512], dims=2, group=32768,
           kernarg=args({"index": 0, "hex": bytes(range(7, 159)).hex()})),
        fx("callable_sgpr_probe", "callable_sgpr_probe_gfx950.hsaco", "kernel_calls_s40", [64],
           [64]),
        fx("fault_injection_selected", "fault_injection_pc_global.hsaco", "selected", [64], [64],
           kernarg=args(u64(0, A))),
        fx("fault_injection_sibling", "fault_injection_pc_global.hsaco", "sibling", [128], [64],
           kernarg=args(u64(0, A))),
        # pilot and FFI kernels
        fx("pilot_alu", "pilot_alu.elf", "pilot_alu", [192], [64], kernarg=pilot_kernarg,
           buffers=[ramp(A, 320, 0x3F800000, 0x01000000), ramp(B, 320, 0xC0000000, 0x00100000)]),
        fx("mem_pair", "mem_pair.co", "mem_pair", [64], [64], kernarg=mem_pair_kernarg, group=256,
           buffers=[word("0x300000", PAGE, 0xB0B0B0B0), word("0x310000", PAGE, 0xA5A5A5A5),
                    ramp("0x320000", PAGE, 0x5EC00000, 7)],
           note="no metadata note: the descriptor's kernarg_size"),
        # synthetic kernels (oracle/launch/src/enables.s)
        fx("enables_all_3d", "enables.co", "enables_all", [20, 6, 3], [8, 4, 2], dims=3,
           kernarg=enables_kernarg,
           note="every assembler user SGPR, preload, ids x/y/z, info, 3 TID components, scratch, "
                "partial workgroups in x, y and z"),
        fx("enables_all_packet_segments", "enables.co", "enables_all", [128], [64], group=8192,
           priv=100, kernarg=enables_kernarg,
           note="packet group and private sizes above the descriptor's"),
        fx("multiwave", "enables.co", "multiwave", [600], [200], kernarg=raw("00" * 16),
           note="3 workgroups of 4 waves, the last with 8 lanes"),
        fx("lds_full", "enables.co", "lds_full", [128], [64], kernarg=raw("00" * 8),
           note="the whole 160 KiB LDS: one workgroup per CU"),
        fx("wgid_x_only_2d", "enables.co", "wgid_x_only", [128, 3], [64], dims=2,
           kernarg=raw("00" * 8), note="workgroup id x without y/z: the flat id"),
        fx("wgid_x_only_wg_y2", "enables.co", "wgid_x_only", [256], [32, 2],
           kernarg=raw("00" * 8), note="1D grid with a 2D workgroup: packed y ids"),
        fx("dims1_grid_y3", "enables.co", "wgid_x_only", [128, 3], [64], dims=1,
           kernarg=raw("00" * 8),
           note="one dimension with a packet grid y of 3: 6 workgroups along x, the last 4 "
                "outside the grid (EXEC 0)"),
        fx("raw_psb_2d", "enables.co", "raw_psb", [64, 4], [32, 2], dims=2,
           kernarg=raw(words_hex(0xAAAA0001, 0xAAAA0002, 0xAAAA0003, 0xAAAA0004)),
           note="private segment buffer, queue ptr, FLAT_SCRATCH_INIT, segment size"),
        fx("raw_legacy", "enables.co", "raw_legacy", [64], [64], kernarg=raw("ff" * 8),
           note="KERNEL_CODE_PROPERTIES 0: kernarg pointer in s[0:1]"),
        fx("raw_legacy_kernarg0", "enables.co", "raw_legacy", [64], [64], kernarg=raw("ff" * 8),
           kernarg_address="0x0", note="kernarg address 0: s[0:1] stays 0"),
        # rejected launches
        fx("lds_over", "enables.co", "lds_over", [64], [64], kernarg=raw("00" * 8),
           note="admission: LDS capacity exceeded"),
        fx("raw_preload_bad", "enables.co", "raw_preload_bad", [64], [64], kernarg=raw("00" * 32),
           note="init_wavefront_regs: preload past the user SGPRs"),
        fx("lds_full_37wg", "enables.co", "lds_full", [37 * 64], [64], kernarg=raw("00" * 8),
           note="unsupported: workgroup 36 waits for a CU (multi-round residency)"),
        fx("rj_nop_probe", "rj_nop_probe_gfx950.hsaco", "rj_nop_probe", [64], [64],
           note="no kernel in the object"),
        fx("missing_kernel", "vector_add.o", "no_such_kernel", [64], [64]),
        fx("rel_triton_matmul", "triton_cdna4_matmul_dynamic_32x32x64.asm.o",
           "triton_cdna4_matmul_kernel", [64], [64], note="relocatable ELF"),
        fx("rel_triton_matmul_async", "triton_cdna4_matmul_buffer_async_1024.asm.o",
           "matmul_async_buffer_load_lds", [64], [64], note="relocatable ELF"),
        fx("rel_triton_fa_async", "triton_cdna4_flash_attention_buffer_async_1024.asm.o",
           "flash_attention_fwd_async_buffer_kernel", [64], [64], note="relocatable ELF"),
        fx("rel_triton_fa_no_async", "triton_cdna4_flash_attention_no_async_1024.asm.o",
           "flash_attention_fwd_no_async_kernel", [64], [64], note="relocatable ELF"),
        fx("rel_hipkittens_16x32", "hipkittens_bf16fp32_256_256_64_32_with16x32.asm.o",
           "_Z8micro_tk13micro_globalsiii", [64], [64], note="relocatable ELF"),
        fx("rel_hipkittens_32x16", "hipkittens_bf16fp32_256_256_64_32_with32x16.asm.o",
           "_Z8micro_tk13micro_globals", [64], [64], note="relocatable ELF"),
        fx("gfx90a_fatbin", "vector_add_gfx90a.o", "vector_add", [64], [64]),
        fx("gfx1201_fatbin", "vector_add_gfx1201.o", "vector_add", [64], [64]),
        fx("gfx1250_fatbin", "relocation_function_table_dispatch.o", "main_kernel", [64], [64]),
        fx("gfx1250_device", "relocation_function_table_dispatch_gfx1250.hsaco", "main_kernel",
           [64], [64]),
        fx("gfx942_device", "triton_cdna3_matmul_dynamic_32x32x64.hsaco",
           "triton_cdna3_matmul_kernel", [64], [64]),
        fx("raw_bundle", "rj_nop_probe_gfx950.bundle", "rj_nop_probe", [64], [64],
           note="an offload bundle is not an ELF"),
        fx("truncated", "truncated.co", "enables_all", [64], [64]),
        fx("empty", "empty.bin", "enables_all", [64], [64]),
    ]
    return F


def cmd_fixtures(_a):
    doc = {"schema": "rjisa-launch-inputs/1", "device": "mi350x", "config": CONFIG,
           "objects": object_origins(), "fixtures": fixture_list()}
    names = [f["name"] for f in doc["fixtures"]]
    if len(set(names)) != len(names):
        sys.exit("fixtures: duplicate names")
    for f in doc["fixtures"]:
        if f["code_object"] not in doc["objects"]:
            sys.exit(f"fixtures: {f['name']}: unknown object {f['code_object']}")
    with open(FIXTURES, "w") as fh:
        json.dump(doc, fh, indent=1, sort_keys=True)
        fh.write("\n")
    print(f"fixtures: {len(names)} written to {FIXTURES}")


def load_fixtures():
    with open(FIXTURES) as fh:
        return json.load(fh)


# ---------------------------------------------------------------------------------------------
# Inputs to exporter arguments

def num(v):
    return int(v, 0) if isinstance(v, str) else int(v)


def arg_bytes(x):
    if "hex" in x:
        return bytes.fromhex(x["hex"])
    if "u64" in x:
        return num(x["u64"]).to_bytes(8, "little")
    return num(x["u32"]).to_bytes(4, "little")


def buffer_bytes(b):
    if "hex" in b:
        return bytes.fromhex(b["hex"])
    n = num(b["size"])
    if "word" in b:
        w = num(b["word"]).to_bytes(4, "little")
        return (w * (n // 4 + 1))[:n]
    s, d = b["ramp32"]
    out = b"".join(((num(s) + num(d) * i) % (1 << 32)).to_bytes(4, "little") for i in range(n // 4 + 1))
    return out[:n]


def exporter_args(f, obj_path, cfg, out):
    a = ["--kernel-object", obj_path, "--kernel", f["kernel"], "--config", cfg, "--out", out,
         "--grid", ",".join(map(str, f["grid"])), "--block", ",".join(map(str, f["workgroup"])),
         "--dims", str(f["dims"]), "--code-base", f["code_base"],
         "--kernarg-addr", f["kernarg_address"],
         "--group-segment-size", str(f["group_segment_size"]),
         "--private-segment-size", str(f["private_segment_size"])]
    k = f["kernarg"]
    if "hex" in k:
        a += ["--kernarg-hex", k["hex"]]
    else:
        for x in k["args"]:
            a += ["--arg", f"{x['index']}:{arg_bytes(x).hex()}"]
        a += ["--hidden", k["hidden"]]
    for b in f["buffers"]:
        a += ["--buffer", f"{b['address']}:{buffer_bytes(b).hex()}"]
    return a


def read_pages(path):
    pages = []
    with open(path, "rb") as fh:
        data = fh.read()
    step = 8 + PAGE
    if len(data) % step:
        raise ValueError("memory.bin: truncated page")
    for o in range(0, len(data), step):
        addr = int.from_bytes(data[o:o + 8], "little")
        page = data[o + 8:o + step]
        if addr in HARNESS_PAGES or not any(page):
            continue
        pages.append({"address": f"0x{addr:016x}", "bytes": page.hex()})
    return pages


def record_one(f, objects_dir, exporter, cfg, records):
    obj = os.path.join(objects_dir, f["code_object"])
    with tempfile.TemporaryDirectory() as out:
        p = subprocess.run([exporter] + exporter_args(f, obj, cfg, out), capture_output=True,
                           text=True, timeout=1800)
        lj = os.path.join(out, "launch.json")
        if not os.path.exists(lj):
            return f["name"], f"no launch.json (exit {p.returncode}): {p.stderr[-400:]}"
        with open(lj) as fh:
            launch = json.load(fh)
        launch["inputs"]["kernel_object_path"] = f["code_object"]
        launch["inputs"]["config_path"] = CONFIG
        mb = os.path.join(out, "memory.bin")
        memory = read_pages(mb) if os.path.exists(mb) else []
    rec = {"schema": "rjisa-launch-record/1", "fixture": f["name"],
           "fixture_sha256": sha256_bytes(canon(f).encode()),
           "object_sha256": sha256_file(obj), "exit_code": p.returncode, "launch": launch,
           "memory": memory}
    data = (canon(rec) + "\n").encode()
    with open(os.path.join(records, f["name"] + ".json.gz"), "wb") as fh:
        fh.write(gz_bytes(data))
    return f["name"], None


def unpack(out):
    os.makedirs(out, exist_ok=True)
    man = load_manifest()
    for n in object_origins():
        b = read_object(n)
        want = man["objects"].get(n, {}).get("sha256") if man else None
        if want is not None and sha256_bytes(b) != want:
            sys.exit(f"unpack: {n}: digest differs from the manifest")
        with open(os.path.join(out, n), "wb") as fh:
            fh.write(b)


def cmd_unpack(a):
    unpack(a.out)
    print(f"unpack: {len(object_origins())} objects in {a.out}")


def cmd_record(a):
    os.makedirs(a.records, exist_ok=True)
    doc = load_fixtures()
    cfg = os.path.join(RJ, CONFIG)
    fixtures = [f for f in doc["fixtures"] if not a.only or f["name"] in a.only]
    with tempfile.TemporaryDirectory() as objs:
        unpack(objs)
        with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
            futs = [ex.submit(record_one, f, objs, a.exporter, cfg, a.records) for f in fixtures]
            bad = [r for r in (x.result() for x in futs) if r[1]]
    for n, why in bad:
        print(f"record: {n}: {why}")
    print(f"record: {len(fixtures) - len(bad)}/{len(fixtures)} records in {a.records}")
    sys.exit(1 if bad else 0)


# ---------------------------------------------------------------------------------------------
# Manifest

def load_manifest():
    if not os.path.exists(MANIFEST):
        return None
    with open(MANIFEST) as fh:
        return json.load(fh)


def record_summary(path):
    with open(path, "rb") as fh:
        data = gzip.decompress(fh.read())
    rec = json.loads(data)
    l = rec["launch"]
    s = {"sha256": sha256_bytes(data), "outcome": l["load"].get("outcome")}
    if "stop" in l:
        s.update(stop=l["stop"]["reason"], waves=len(l["waves"]), dispatches=len(l["dispatches"]))
    return s


def current(records, build_json):
    doc = load_fixtures()
    m = {"schema": "rjisa-launch-manifest/1",
         "exporter": {"source": EXPORTER_SRC, "source_sha256": sha256_file(os.path.join(ROOT, EXPORTER_SRC))},
         "config": {"path": CONFIG, "sha256": sha256_file(os.path.join(RJ, CONFIG))},
         "objects": {n: {"origin": o, "sha256": sha256_bytes(read_object(n))}
                     for n, o in object_origins().items()},
         "fixtures": {"path": os.path.relpath(FIXTURES, ROOT), "sha256": sha256_file(FIXTURES),
                      "count": len(doc["fixtures"])}}
    if build_json:
        with open(build_json) as fh:
            b = json.load(fh)
        m["exporter"].update(rocjitsu_build_id=b["rocjitsu_build_id"], compiler=b["compiler_version"])
    if records:
        m["records"] = {f["name"]: record_summary(os.path.join(records, f["name"] + ".json.gz"))
                        for f in doc["fixtures"]}
    return m


def cmd_manifest(a):
    m = current(a.records, a.build_json)
    with open(MANIFEST, "w") as fh:
        json.dump(m, fh, indent=1, sort_keys=True)
        fh.write("\n")
    print(f"manifest: written {os.path.relpath(MANIFEST, ROOT)}")


def cmd_check(a):
    want = load_manifest()
    if want is None:
        sys.exit("check: no manifest")
    have = current(a.records, a.build_json)
    bad = []
    for k in ("schema", "config", "objects", "fixtures"):
        if want.get(k) != have.get(k):
            bad.append(k)
    if want["exporter"]["source_sha256"] != have["exporter"]["source_sha256"]:
        bad.append("exporter source")
    if a.build_json and want["exporter"] != have["exporter"]:
        bad.append("exporter build (rocjitsu build id or compiler)")
    if a.records and want.get("records") != have.get("records"):
        diff = sorted(n for n in set(want.get("records", {})) | set(have["records"])
                      if want.get("records", {}).get(n) != have["records"].get(n))
        bad.append(f"records {diff[:8]}")
    extra = sorted(set(os.listdir(OBJ_DIR)) - {n + ".gz" for n in object_origins()})
    if extra:
        bad.append(f"unlisted object files {extra}")
    if a.records:
        names = {f["name"] + ".json.gz" for f in load_fixtures()["fixtures"]}
        extra = sorted(set(os.listdir(a.records)) - names)
        if extra:
            bad.append(f"unlisted record files {extra}")
    if bad:
        sys.exit("check: manifest differs: " + "; ".join(bad))
    print("check: manifest matches" + (" (records)" if a.records else ""))


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("objects")
    p.add_argument("--out")
    sub.add_parser("fixtures")
    p = sub.add_parser("unpack")
    p.add_argument("--out", required=True)
    p = sub.add_parser("record")
    p.add_argument("--exporter", required=True)
    p.add_argument("--records", required=True)
    p.add_argument("--jobs", type=int, default=os.cpu_count())
    p.add_argument("--only", action="append")
    p = sub.add_parser("manifest")
    p.add_argument("--records", required=True)
    p.add_argument("--build-json", required=True)
    p = sub.add_parser("check")
    p.add_argument("--records")
    p.add_argument("--build-json")
    a = ap.parse_args()
    {"objects": cmd_objects, "fixtures": cmd_fixtures, "unpack": cmd_unpack, "record": cmd_record,
     "manifest": cmd_manifest, "check": cmd_check}[a.cmd](a)


if __name__ == "__main__":
    main()
