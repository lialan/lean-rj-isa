#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate oracle/baseline/gfx950_launches.json, the gfx950 launch manifest (plan Phase 4 item 5).

Sources: $RJ/tests/kernels/CMakeLists.txt (fixture rules), the configured and built tree
$RJB (CMakeCache.txt, kernels/, test binaries, `ctest -N`) and the tests that launch the
fixtures. The launch table below is curated from those tests; every row carries an anchor
(file:line plus the text expected on that line) and every ctest name is looked up in
`ctest -N`, so a moved test, a renamed registration or a fixture added upstream fails the
generator instead of going stale. Artifacts are hashed and their device code objects are
unbundled and inspected (target, kernel descriptor symbols) with the ROCm LLVM tools.

Launch classes:
  native             gfx950 code from the fixture runs on a simulated cdna4 agent
  native-patched     same, but the code was DBI-instrumented first (the original also runs
                     when the row says so)
  translated         the fixture is translated (DBT) and the result runs on another target
  host-gpu           the launch needs a physical GPU; not registered on this host
An eligible launch is native or native-patched, registered with ctest (or driven by this
repo) and its test binary exists. Every other launch is listed with the reason it is not
eligible; all of them count in the denominator. Uses that never execute the fixture
(decode, descriptor inspection, translation only) are listed per fixture under other_uses.

Usage: gen_launch_manifest.py --root REPO [--check]
Environment: RJ (pinned rocjitsu source), RJB (pinned Release build).
"""

import argparse
import glob
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

OUT = "oracle/baseline/gfx950_launches.json"
K = "tests/kernels/CMakeLists.txt"
CM = "tests/CMakeLists.txt"

# ---------------------------------------------------------------------------------------
# The 31 entries of $RJ/tests/kernels.
DIRECTORY = {
    "CMakeLists.txt": "build input: fixture rules",
    "multikernel_indirect_branch_common.h": "build input: header of the three multikernel_indirect_branch*.hip",
    "callable_sgpr_probe.hip": "gfx950 probe-object source",
    "cvt_pk_bf16_f32.hip": "gfx950 fixture source",
    "dynamic_copy_loop.hip": "gfx950 fixture source",
    "fault_injection_pc_global.hip": "gfx950 probe-object source",
    "hipkittens_bf16fp32_256_256_64_32_with16x32.s": "gfx950 assembly fixture source",
    "hipkittens_bf16fp32_256_256_64_32_with32x16.s": "gfx950 assembly fixture source",
    "matmul_mfma.hip": "gfx950 fixture source",
    "matmul_mfma_16x16.hip": "gfx950 fixture source",
    "matmul_naive.hip": "gfx950 fixture source (also built for gfx1251)",
    "matmul_tiled.hip": "gfx950 fixture source",
    "mfma_broadcast.hip": "unreferenced: no CMake rule builds it; a standalone hipcc hardware-capture "
                          "program cited only in lib/arith/tests/mfma/broadcast_test.h:15",
    "multikernel_indirect_branch.hip": "gfx950 fixture source",
    "multikernel_indirect_branch_part0.hip": "gfx950 fixture source (linked multi-file fixture, part 0)",
    "multikernel_indirect_branch_part1.hip": "gfx950 fixture source (linked multi-file fixture, part 1)",
    "relocation_function_table_dispatch.hip": "other target: gfx1250",
    "rj_arg_probe.hip": "other target: gfx90a probe object",
    "rj_nop_probe.hip": "gfx950 probe-object source (also gfx90a, gfx1201)",
    "scratch_spill_probe.hip": "gfx950 fixture source",
    "triton_cdna3_flash_attention_buffer_async_1024.s": "other target: gfx942",
    "triton_cdna3_flash_attention_no_async_1024.s": "other target: gfx942",
    "triton_cdna3_matmul_buffer_async_1024.s": "other target: gfx942",
    "triton_cdna3_matmul_dynamic_32x32x64.s": "other target: gfx942",
    "triton_cdna4_flash_attention_buffer_async_1024.s": "gfx950 assembly fixture source",
    "triton_cdna4_flash_attention_no_async_1024.s": "gfx950 assembly fixture source",
    "triton_cdna4_matmul_buffer_async_1024.s": "gfx950 assembly fixture source",
    "triton_cdna4_matmul_dynamic_32x32x64.s": "gfx950 assembly fixture source",
    "vector_add.hip": "gfx950 fixture source (also gfx90a, gfx1201, gfx1251)",
    "vector_add_probe.hip": "gfx950 fixture source (also gfx90a, gfx1201)",
    "virtual_lds_smoke.hip": "gfx950 fixture source",
}


def fx(artifact, sources, rule_line, rule_text, kind):
    return {"artifact": artifact, "sources": sources, "rule": [K, rule_line, rule_text], "kind": kind}


# gfx950 fixtures built by $RJ/tests/kernels/CMakeLists.txt; fixture id = artifact stem.
FIXTURES = {
    "matmul_naive": fx("matmul_naive.o", ["matmul_naive.hip"], 41, "rj_add_device_kernel(matmul_naive gfx950)", "hip"),
    "matmul_mfma": fx("matmul_mfma.o", ["matmul_mfma.hip"], 42, "rj_add_device_kernel(matmul_mfma gfx950)", "hip"),
    "matmul_mfma_16x16": fx("matmul_mfma_16x16.o", ["matmul_mfma_16x16.hip"], 43,
                            "rj_add_device_kernel(matmul_mfma_16x16 gfx950)", "hip"),
    "matmul_tiled": fx("matmul_tiled.o", ["matmul_tiled.hip"], 44, "rj_add_device_kernel(matmul_tiled gfx950)", "hip"),
    "vector_add": fx("vector_add.o", ["vector_add.hip"], 45, "rj_add_device_kernel(vector_add gfx950)", "hip"),
    "dynamic_copy_loop": fx("dynamic_copy_loop.o", ["dynamic_copy_loop.hip"], 46,
                            "rj_add_device_kernel(dynamic_copy_loop gfx950)", "hip"),
    "scratch_spill_probe": fx("scratch_spill_probe.o", ["scratch_spill_probe.hip"], 47,
                              "rj_add_device_kernel(scratch_spill_probe gfx950)", "hip"),
    "virtual_lds_smoke": fx("virtual_lds_smoke.o", ["virtual_lds_smoke.hip"], 48,
                            "rj_add_device_kernel(virtual_lds_smoke gfx950)", "hip"),
    "cvt_pk_bf16_f32": fx("cvt_pk_bf16_f32.o", ["cvt_pk_bf16_f32.hip"], 49,
                          "rj_add_device_kernel(cvt_pk_bf16_f32 gfx950)", "hip"),
    "multikernel_indirect_branch": fx("multikernel_indirect_branch.o",
                                      ["multikernel_indirect_branch.hip", "multikernel_indirect_branch_common.h"],
                                      50, "rj_add_device_kernel(multikernel_indirect_branch gfx950)", "hip"),
    "multikernel_indirect_branch_part0": fx("multikernel_indirect_branch_part0.o",
                                            ["multikernel_indirect_branch_part0.hip",
                                             "multikernel_indirect_branch_common.h"],
                                            51, "rj_add_device_kernel(multikernel_indirect_branch_part0 gfx950)", "hip"),
    "multikernel_indirect_branch_part1": fx("multikernel_indirect_branch_part1.o",
                                            ["multikernel_indirect_branch_part1.hip",
                                             "multikernel_indirect_branch_common.h"],
                                            52, "rj_add_device_kernel(multikernel_indirect_branch_part1 gfx950)", "hip"),
    "triton_cdna4_matmul_dynamic_32x32x64": fx("triton_cdna4_matmul_dynamic_32x32x64.hsaco",
                                               ["triton_cdna4_matmul_dynamic_32x32x64.s"], 133,
                                               "rj_add_asm_fixture(triton_cdna4_matmul_dynamic_32x32x64 gfx950)", "asm"),
    "triton_cdna4_matmul_buffer_async_1024": fx("triton_cdna4_matmul_buffer_async_1024.hsaco",
                                                ["triton_cdna4_matmul_buffer_async_1024.s"], 134,
                                                "rj_add_asm_fixture(triton_cdna4_matmul_buffer_async_1024 gfx950)", "asm"),
    "triton_cdna4_flash_attention_no_async_1024": fx(
        "triton_cdna4_flash_attention_no_async_1024.hsaco", ["triton_cdna4_flash_attention_no_async_1024.s"], 135,
        "rj_add_asm_fixture(triton_cdna4_flash_attention_no_async_1024 gfx950)", "asm"),
    "triton_cdna4_flash_attention_buffer_async_1024": fx(
        "triton_cdna4_flash_attention_buffer_async_1024.hsaco", ["triton_cdna4_flash_attention_buffer_async_1024.s"],
        136, "rj_add_asm_fixture(triton_cdna4_flash_attention_buffer_async_1024 gfx950)", "asm"),
    "hipkittens_bf16fp32_256_256_64_32_with16x32": fx(
        "hipkittens_bf16fp32_256_256_64_32_with16x32.hsaco", ["hipkittens_bf16fp32_256_256_64_32_with16x32.s"], 146,
        "rj_add_asm_fixture(hipkittens_bf16fp32_256_256_64_32_with16x32 gfx950)", "asm"),
    "hipkittens_bf16fp32_256_256_64_32_with32x16": fx(
        "hipkittens_bf16fp32_256_256_64_32_with32x16.hsaco", ["hipkittens_bf16fp32_256_256_64_32_with32x16.s"], 147,
        "rj_add_asm_fixture(hipkittens_bf16fp32_256_256_64_32_with32x16 gfx950)", "asm"),
    "vector_add_probe_gfx950": fx("vector_add_probe_gfx950.o", ["vector_add_probe.hip"], 163,
                                  "rj_add_device_kernel(vector_add_probe gfx950 OUTPUT_NAME vector_add_probe_gfx950)",
                                  "hip"),
    "fault_injection_pc_global": fx("fault_injection_pc_global.hsaco", ["fault_injection_pc_global.hip"], 229,
                                    "rj_add_probe_object(fault_injection_pc_global gfx950)", "probe"),
    "rj_nop_probe_gfx950": fx("rj_nop_probe_gfx950.hsaco", ["rj_nop_probe.hip"], 231,
                              "rj_add_probe_object(rj_nop_probe gfx950 OUTPUT_NAME rj_nop_probe_gfx950)", "probe"),
    "callable_sgpr_probe_gfx950": fx("callable_sgpr_probe_gfx950.hsaco", ["callable_sgpr_probe.hip"], 237,
                                     "OUTPUT_NAME callable_sgpr_probe_gfx950", "probe"),
}

GATES = [
    {"gate": "AMDCXX found (amdclang++)", "where": [K, 14, "if(NOT AMDCXX)"], "cache": "AMDCXX"},
    {"gate": "SKIP_DEVICE_KERNELS unset", "where": [K, 22, "if(DEFINED SKIP_DEVICE_KERNELS AND SKIP_DEVICE_KERNELS)"],
     "cache": "SKIP_DEVICE_KERNELS"},
    {"gate": "RJ_HAS_HIP_KERNEL_TOOLCHAIN", "where": [K, 30, "if(NOT RJ_HAS_HIP_KERNEL_TOOLCHAIN)"], "cache": None},
    {"gate": "clang-offload-bundler found (probe objects)", "where": [K, 228, "if(CLANG_OFFLOAD_BUNDLER)"],
     "cache": "CLANG_OFFLOAD_BUNDLER"},
]

VA_IN_PROCESS = {
    "binary": "tests/rocjitsu_tests",
    "driver": "in-process: config::load_config(gfx950_mi350x.json) -> simdojo::SimulationEngine; "
              "code object at 0x10000, A@0x100000 B@0x200000 C@0x300000 kernarg@0x400000; "
              "engine->run(), soc->flush_all()",
    "config": "configs/gfx950_mi350x.json",
    "kernel": "vector_add",
    "kernarg": "{u64 A, u64 B, u64 C, u32 N}",
    "inputs": "N = 18432; A[i] = (i % 97) * 0.1f, B[i] = (i % 61) * 0.2f, C zero-filled "
              "(vector_add_test.cpp:60,119-129)",
}
MM_IN_PROCESS = {
    "binary": "tests/rocjitsu_tests",
    "driver": VA_IN_PROCESS["driver"],
    "config": "configs/gfx950_mi350x.json",
    "kernarg": "{u64 A, u64 B, u64 C, u32 N}",
}
DBI = {
    "config": "configs/gfx950_mi350x_kmd.json",
    "kernel": "vector_add",
    "dispatch": "hsa_queue_create + one AQL packet: grid 1024, workgroup 64, barrier bit, system-scope "
                "acquire/release, completion signal 1 (dbi/hsa_dispatch_util.h:300-333)",
    "kernarg": "256-byte buffer zeroed, then {u64 A, u64 B, u64 C, u32 N = 1024} at its start "
               "(dbi/hsa_dispatch_util.h:198,280-291)",
    "inputs": "1024 floats each, mt19937(42) uniform [-100, 100] (dbi/dbi_test_fixtures.h:93-97); "
              "dispatch_vector_add zeroes C before every dispatch",
    "observations": ["C buffer read back through HSA after the completion signal (5 s timeout, "
                     "dbi/hsa_dispatch_util.h:333)"],
    "notes": "launch addresses come from ROCR at run time; capture at the dispatch boundary to replay",
}


def launch(lid, fixture, cls, anchor, ctest, **kw):
    row = {"id": lid, "fixture": fixture, "class": cls, "anchor": anchor, "ctest": ctest}
    row.update(kw)
    return row


LAUNCHES = [
    # -- vector_add.o, in-process (rocjitsu_tests) ------------------------------------------
    launch("vector_add@VectorAddStressTest.AllCUsGoldenReference", "vector_add", "native",
           ["tests/vector_add_test.cpp", 197, "TEST(VectorAddStressTest, AllCUsGoldenReference)"],
           "VectorAddStressTest.AllCUsGoldenReference", **VA_IN_PROCESS,
           dispatch="8 AQL queues, one per XCD CP (workgroup id offset 36*xcd), each grid 2304 / workgroup 64: "
                    "288 workgroups; 1 engine thread, dispatch_threads 1",
           expected="C[i] == A[i] + B[i] within 1e-6 for all 18432 elements",
           observations=["C via GpuMemory::read32 after flush_all()"]),
    launch("vector_add@VectorAddStressTest.CpuDispatchThreadsPreserveOutputBytes", "vector_add", "native",
           ["tests/vector_add_test.cpp", 203, "TEST(VectorAddStressTest, CpuDispatchThreadsPreserveOutputBytes)"],
           "VectorAddStressTest.CpuDispatchThreadsPreserveOutputBytes", **VA_IN_PROCESS,
           dispatch="the AllCUsGoldenReference dispatch run twice, dispatch_threads 1 and 8",
           expected="both runs golden and their output words bit-identical",
           observations=["C words of both runs"]),
    launch("vector_add@VectorAddStressTest.AllCUsGoldenReference_MultiThreaded", "vector_add", "native",
           ["tests/vector_add_test.cpp", 217, "TEST(VectorAddStressTest, AllCUsGoldenReference_MultiThreaded)"],
           "VectorAddStressTest.AllCUsGoldenReference_MultiThreaded", **VA_IN_PROCESS,
           dispatch="as AllCUsGoldenReference with 8 engine threads partitioned by XCD",
           expected="golden C", observations=["C after flush_all()"],
           notes="host-thread interleaving is nondeterministic; final memory is not"),
    launch("vector_add@VectorAddStressTest.FanoutAgentAcquireReachesEveryXcdsCaches", "vector_add", "native",
           ["tests/vector_add_test.cpp", 495, "TEST(VectorAddStressTest, FanoutAgentAcquireReachesEveryXcdsCaches)"],
           "VectorAddStressTest.FanoutAgentAcquireReachesEveryXcdsCaches", **VA_IN_PROCESS,
           dispatch="stale -1.0f inputs primed into every XCD L2, then real inputs; one fan-out queue, grid 18432 / "
                    "workgroup 64, acquire AGENT",
           expected="0 mismatches", observations=["C after flush_all()"],
           notes="outcome depends on the L2 cache model (acquire invalidation)"),
    launch("vector_add@VectorAddStressTest.FanoutWithoutAcquireKeepsStalePeerCaches", "vector_add", "native",
           ["tests/vector_add_test.cpp", 506, "TEST(VectorAddStressTest, FanoutWithoutAcquireKeepsStalePeerCaches)"],
           "VectorAddStressTest.FanoutWithoutAcquireKeepsStalePeerCaches", **VA_IN_PROCESS,
           dispatch="as FanoutAgentAcquire... with acquire NONE",
           expected="mismatches > 0 (negative control: stale cached inputs survive)",
           observations=["C after flush_all()"],
           notes="outcome depends on the L2 cache model; a cache-free machine computes the golden C instead"),
    launch("vector_add@VectorAddStressTest.FanoutHoldsTheSignalUntilTheWholeGridRetires", "vector_add", "native",
           ["tests/vector_add_test.cpp", 690,
            "TEST(VectorAddStressTest, FanoutHoldsTheSignalUntilTheWholeGridRetires)"],
           "VectorAddStressTest.FanoutHoldsTheSignalUntilTheWholeGridRetires", **VA_IN_PROCESS,
           dispatch="one fan-out queue, grid 18432 / workgroup 64, acquire AGENT, completion signal at 0x500000 "
                    "starting at 5; SignalOrderPlugin installed",
           expected="36 workgroups per XCD, 288 workgroup completions, signal 5 -> 4 only after the last "
                    "workgroup with all results visible, golden C",
           observations=["onAmdgpuWorkgroupCompleted samples of the signal and C",
                         "Soc::dispatched_workgroups_per_xcd", "signal value", "C"]),
    launch("vector_add@VectorAddStressTest.FanoutHoldsTheSignalUntilTheWholeGridRetires_MultiThreaded",
           "vector_add", "native",
           ["tests/vector_add_test.cpp", 694,
            "TEST(VectorAddStressTest, FanoutHoldsTheSignalUntilTheWholeGridRetires_MultiThreaded)"],
           "VectorAddStressTest.FanoutHoldsTheSignalUntilTheWholeGridRetires_MultiThreaded", **VA_IN_PROCESS,
           dispatch="as above with 8 engine threads", expected="as above",
           observations=["as above"], notes="host-thread interleaving is nondeterministic"),
    launch("vector_add@VectorAddStressTest.FanoutSingleQueueGoldenReference", "vector_add", "native",
           ["tests/vector_add_test.cpp", 698, "TEST(VectorAddStressTest, FanoutSingleQueueGoldenReference)"],
           "VectorAddStressTest.FanoutSingleQueueGoldenReference", **VA_IN_PROCESS,
           dispatch="one fan-out queue (assign_queue_owner_cp(0)), grid 18432 / workgroup 64",
           expected="36 workgroups per XCD, golden C",
           observations=["Soc::dispatched_workgroups_per_xcd", "C after flush_all()"]),
    launch("vector_add@VectorAddStressTest.FanoutSingleQueueGoldenReference_MultiThreaded", "vector_add", "native",
           ["tests/vector_add_test.cpp", 706,
            "TEST(VectorAddStressTest, FanoutSingleQueueGoldenReference_MultiThreaded)"],
           "VectorAddStressTest.FanoutSingleQueueGoldenReference_MultiThreaded", **VA_IN_PROCESS,
           dispatch="as above with 8 engine threads", expected="as above", observations=["as above"],
           notes="host-thread interleaving is nondeterministic"),
    # -- matmul_tiled.o / matmul_mfma.o ------------------------------------------------------
    launch("matmul_tiled@MatmulStressTest.TiledAllCUs", "matmul_tiled", "native",
           ["tests/matmul_test.cpp", 356, "TEST(MatmulStressTest, TiledAllCUs)"], "MatmulStressTest.TiledAllCUs",
           **MM_IN_PROCESS, kernel="matmul_tiled",
           inputs="N = 128; A[i] = (i % 17) * 0.1f, B[i] = (i % 13) * 0.1f (matmul_test.cpp:303,318-320)",
           dispatch="8 per-XCD AQL queues, grid 2304 / workgroup 64 each: 288 workgroups, the last 32 exit through "
                    "the gid bounds check; 1 engine thread",
           expected="C within 1e-3*|ref| + 1e-6 of cpu_matmul (matmul_test.cpp:339-351)",
           observations=["C after flush_all()"]),
    launch("matmul_tiled@MatmulStressTest.TiledAllCUs_MultiThreaded", "matmul_tiled", "native",
           ["tests/matmul_test.cpp", 365, "TEST(MatmulStressTest, TiledAllCUs_MultiThreaded)"],
           "MatmulStressTest.TiledAllCUs_MultiThreaded", **MM_IN_PROCESS, kernel="matmul_tiled",
           inputs="as TiledAllCUs", dispatch="as TiledAllCUs with 8 engine threads partitioned by XCD",
           expected="as TiledAllCUs", observations=["C after flush_all()"],
           notes="host-thread interleaving is nondeterministic"),
    launch("matmul_mfma@MatmulStressTest.MfmaAllCUs", "matmul_mfma", "native",
           ["tests/matmul_test.cpp", 360, "TEST(MatmulStressTest, MfmaAllCUs)"], "MatmulStressTest.MfmaAllCUs",
           **MM_IN_PROCESS, kernel="matmul_mfma",
           inputs="N = 64 (matmul_test.cpp:359); A[i] = (i % 17) * 0.1f, B[i] = (i % 13) * 0.1f",
           dispatch="8 per-XCD AQL queues, grid 2304 / workgroup 64 each: 288 workgroups, 256 useful 4x4 tiles",
           expected="C within 1e-3*|ref| + 1e-6 of cpu_matmul", observations=["C after flush_all()"]),
    launch("matmul_mfma@MatmulStressTest.MfmaAllCUs_MultiThreaded", "matmul_mfma", "native",
           ["tests/matmul_test.cpp", 369, "TEST(MatmulStressTest, MfmaAllCUs_MultiThreaded)"],
           "MatmulStressTest.MfmaAllCUs_MultiThreaded", **MM_IN_PROCESS, kernel="matmul_mfma",
           inputs="as MfmaAllCUs", dispatch="as MfmaAllCUs with 8 engine threads", expected="as MfmaAllCUs",
           observations=["C after flush_all()"], notes="host-thread interleaving is nondeterministic"),
    # -- scratch_spill_probe.o ---------------------------------------------------------------
    launch("scratch_spill_probe@XcdFanoutKfdTest.FanoutRunsAPrivateMemoryKernelAcrossEveryXcd",
           "scratch_spill_probe", "native",
           ["tests/xcd_fanout_kfd_test.cpp", 222, "TEST(XcdFanoutKfdTest, FanoutRunsAPrivateMemoryKernelAcrossEveryXcd)"],
           "XcdFanoutKfdTest.FanoutRunsAPrivateMemoryKernelAcrossEveryXcd",
           binary="tests/rocjitsu_tests", config="configs/gfx950_mi350x.json", kernel="scratch_spill_probe",
           driver="in-process SimulatedKfd ioctls: USERPTR arenas, SET_SCRATCH_BACKING_VA (8 MiB), CREATE_QUEUE "
                  "COMPUTE_AQL fanned out to the 8 XCD CPs, doorbell page from the driver; 1 engine thread",
           kernarg="{u64 out, u32 n = 512, u32 workgroup_size = 64} (xcd_fanout_kfd_test.cpp:71-75,288)",
           inputs="none besides kernarg; descriptor private_segment_fixed_size > 0 asserted",
           dispatch="grid 512 / workgroup 64 (8 workgroups, one per XCD), private_segment_size from the "
                    "descriptor, completion signal 1",
           expected="signal decremented to 0 within 60 s; one workgroup per XCD; out[gid] == 4096*gid + 2016 "
                    "(the sum of its 64 private slots) for all 512 (xcd_fanout_kfd_test.cpp:357-396)",
           observations=["signal", "per-XCD workgroup counts", "out buffer"],
           notes="exercises scratch (private segment) through the KFD path"),
    # -- vector_add.o / vector_add_probe_gfx950.o through the CLI (ROCR + interposer) ---------
    launch("vector_add@HsaDbiNopAsmCdna4Sim.PatchedKernelDispatchMatchesOriginal", "vector_add", "native-patched",
           ["tests/dbi/hsa_dbi_nop_asm_test.cpp", 474,
            "TEST_F(HsaDbiNopAsmCdna4Hardware, PatchedKernelDispatchMatchesOriginal)"],
           "HsaDbiNopAsmCdna4Sim.PatchedKernelDispatchMatchesOriginal",
           binary="tests/hsa_dbi_nop_asm_test",
           driver="rocjitsu CLI --config configs/gfx950_mi350x_kmd.json -- hsa_dbi_nop_asm_test "
                  "--gtest_filter=HsaDbiNopAsmCdna4Hardware.PatchedKernelDispatchMatchesOriginal "
                  "(cmake/rj_run_filtered_gtest.cmake, FAIL_ON_SKIP; registered at tests/CMakeLists.txt:5372)",
           runs_original=True, **DBI,
           expected="original kernel golden for 1024/1024 within 1e-5; DBI-patched kernel output equals the original",
           ),
    launch("vector_add@HsaDbiNopAsmCdna4Sim.TrampolineIsActuallyExecutedByGpu", "vector_add", "native-patched",
           ["tests/dbi/hsa_dbi_nop_asm_test.cpp", 478, "TEST_F(HsaDbiNopAsmCdna4Hardware, TrampolineIsActuallyExecutedByGpu)"],
           "HsaDbiNopAsmCdna4Sim.TrampolineIsActuallyExecutedByGpu",
           binary="tests/hsa_dbi_nop_asm_test",
           driver="rocjitsu CLI --config configs/gfx950_mi350x_kmd.json (FAIL_ON_SKIP)", runs_original=False, **DBI,
           expected="3 patched dispatches: cave 0 s_endpgm -> C all zero; restored -> golden; cave 1 s_endpgm -> "
                    "C all zero (hsa_dbi_nop_asm_test.cpp:196-249)"),
    launch("vector_add_probe_gfx950@HsaDbiNopProbeCdna4Sim.PatchedKernelDispatchMatchesOriginal",
           "vector_add_probe_gfx950", "native-patched",
           ["tests/dbi/hsa_dbi_nop_probe_test.cpp", 398,
            "TEST_F(HsaDbiNopProbeCdna4Hardware, PatchedKernelDispatchMatchesOriginal)"],
           "HsaDbiNopProbeCdna4Sim.PatchedKernelDispatchMatchesOriginal",
           binary="tests/hsa_dbi_nop_probe_test", also_uses=["rj_nop_probe_gfx950"],
           driver="rocjitsu CLI --config configs/gfx950_mi350x_kmd.json (FAIL_ON_SKIP)", runs_original=True, **DBI,
           expected="original golden; kernel with an s_swappc_b64 call into rj_nop_probe equals the original"),
    launch("vector_add_probe_gfx950@HsaDbiNopProbeCdna4Sim.ProbeBodyIsActuallyCalledByGpu",
           "vector_add_probe_gfx950", "native-patched",
           ["tests/dbi/hsa_dbi_nop_probe_test.cpp", 402, "TEST_F(HsaDbiNopProbeCdna4Hardware, ProbeBodyIsActuallyCalledByGpu)"],
           "HsaDbiNopProbeCdna4Sim.ProbeBodyIsActuallyCalledByGpu",
           binary="tests/hsa_dbi_nop_probe_test", also_uses=["rj_nop_probe_gfx950"],
           driver="rocjitsu CLI --config configs/gfx950_mi350x_kmd.json (FAIL_ON_SKIP)", runs_original=False, **DBI,
           expected="probe body's first word replaced by s_endpgm -> C all zero; reverted -> golden"),
    # -- this repository ----------------------------------------------------------------------
    launch("matmul_tiled@lean-rj-isa/native_baseline", "matmul_tiled", "native",
           ["oracle/baseline/manifest.json", None, None], None,
           binary="tools/baseline/build_harness.py -> native_launch",
           driver="scripts/run_native_baseline.sh (oracle/baseline/README.md)",
           config="configs/gfx950_mi350x.json", kernel="matmul_tiled",
           kernarg="{u64 A, u64 B, u64 C, u32 N = 12, 4 zero bytes}",
           inputs="A[i] = (i % 17) * 0.1f, B[i] = (i % 13) * 0.1f, C and 64 guard words 0xa5a5a5a5",
           dispatch="one AQL packet on XCD 0: grid 256 / workgroup 64 (workgroup 2 partial, 3 out of bounds), "
                    "system-scope fences, completion signal 1; 1 engine thread; CPU level 0 on every CU",
           expected="see oracle/baseline/manifest.json expected_outcome",
           observations=["all resident memory pages before and after", "wave state at dispatch and halt",
                         "per-PC instruction counts"]),
]

TRANSLATED = [
    # (fixture, ctest, gtest anchor line, gtest text, how)
    ("dynamic_copy_loop", "Cdna4ToCdna3SimulatedDispatchTest.DynamicCopyLoopDispatchAndRun", 1988,
     "TEST(Cdna4ToCdna3DispatchTest, DynamicCopyLoopDispatchAndRun)", "gfx942_cdna3_kmd.json"),
    ("dynamic_copy_loop", "Cdna4ToCdna3DbtGuestTest.DynamicCopyLoopDispatchAndRun", 2017,
     "TEST(Cdna4ToCdna3DbtGuestTest, DynamicCopyLoopDispatchAndRun)", "guest_gfx950_on_simulated_gfx942.json"),
    ("cvt_pk_bf16_f32", "Cdna4ToCdna3SimulatedDispatchTest.VCvtPkBf16F32DispatchAndRun", 2127,
     "TEST(Cdna4ToCdna3DispatchTest, VCvtPkBf16F32DispatchAndRun)", "gfx942_cdna3_kmd.json"),
    ("virtual_lds_smoke", "Cdna4ToCdna3SimulatedDispatchTest.VirtualLdsSmokeDispatchAndRun", 2146,
     "TEST(Cdna4ToCdna3DispatchTest, VirtualLdsSmokeDispatchAndRun)", "gfx942_cdna3_kmd.json"),
    ("triton_cdna4_matmul_dynamic_32x32x64", "Cdna4ToCdna3SimulatedDispatchTest.TritonDynamicMatmulDispatchAndRun",
     2165, "TEST(Cdna4ToCdna3DispatchTest, TritonDynamicMatmulDispatchAndRun)", "gfx942_cdna3_kmd.json"),
    ("triton_cdna4_matmul_dynamic_32x32x64", "Cdna4ToCdna3DbtGuestTest.TritonDynamicMatmulDispatchAndRun", 2040,
     "TEST(Cdna4ToCdna3DbtGuestTest, TritonDynamicMatmulDispatchAndRun)", "guest_gfx950_on_simulated_gfx942.json"),
    ("triton_cdna4_matmul_buffer_async_1024", "Cdna4ToCdna3SimulatedDispatchTest.TritonBufferAsyncMatmulDispatchAndRun",
     2190, "TEST(Cdna4ToCdna3DispatchTest, TritonBufferAsyncMatmulDispatchAndRun)", "gfx942_cdna3_kmd.json"),
    ("triton_cdna4_matmul_buffer_async_1024",
     "Cdna4ToCdna3SimulatedDispatchTest.TritonBufferAsyncMatmulConservativeLivenessDispatchAndRun", 2219,
     "TEST(Cdna4ToCdna3DispatchTest, TritonBufferAsyncMatmulConservativeLivenessDispatchAndRun)",
     "gfx942_cdna3_kmd.json"),
    ("triton_cdna4_matmul_buffer_async_1024", "Cdna4ToCdna3DbtGuestTest.TritonBufferAsyncMatmulDispatchAndRun", 2065,
     "TEST(Cdna4ToCdna3DbtGuestTest, TritonBufferAsyncMatmulDispatchAndRun)", "guest_gfx950_on_simulated_gfx942.json"),
    ("triton_cdna4_flash_attention_no_async_1024",
     "Cdna4ToCdna3SimulatedDispatchTest.TritonFlashAttentionNoAsyncDispatchAndRun", 2255,
     "TEST(Cdna4ToCdna3DispatchTest, TritonFlashAttentionNoAsyncDispatchAndRun)", "gfx942_cdna3_kmd.json"),
    ("triton_cdna4_flash_attention_no_async_1024", "Cdna4ToCdna3DbtGuestTest.TritonFlashAttentionNoAsyncDispatchAndRun",
     2085, "TEST(Cdna4ToCdna3DbtGuestTest, TritonFlashAttentionNoAsyncDispatchAndRun)",
     "guest_gfx950_on_simulated_gfx942.json"),
    ("triton_cdna4_flash_attention_buffer_async_1024",
     "Cdna4ToCdna3SimulatedDispatchTest.TritonFlashAttentionBufferAsyncDispatchAndRun", 2286,
     "TEST(Cdna4ToCdna3DispatchTest, TritonFlashAttentionBufferAsyncDispatchAndRun)", "gfx942_cdna3_kmd.json"),
    ("triton_cdna4_flash_attention_buffer_async_1024",
     "Cdna4ToCdna3DbtGuestTest.TritonFlashAttentionBufferAsyncDispatchAndRun", 2106,
     "TEST(Cdna4ToCdna3DbtGuestTest, TritonFlashAttentionBufferAsyncDispatchAndRun)",
     "guest_gfx950_on_simulated_gfx942.json"),
]
for fixture, ctest, line, text, config in TRANSLATED:
    LAUNCHES.append(launch(f"{fixture}@{ctest}", fixture, "translated",
                           ["tests/dbt/cdna4_to_cdna3_dispatch_test.cpp", line, text], ctest,
                           binary="tests/cdna4_to_cdna3_dispatch_test", config=f"configs/{config}",
                           driver=f"rocjitsu CLI --config configs/{config} (tests/CMakeLists.txt:5043-5108)",
                           reason="the gfx950 code is translated by DBT to gfx942 and the translation runs on a "
                                  "simulated cdna3 agent; no gfx950 instruction executes"))

HOST_GPU = [
    ("vector_add", "HsaTranslateTest.TranslateAndDispatchVectorAdd", "tests/dbt/hsa_translate_test.cpp", 151,
     "TEST(HsaTranslateTest, TranslateAndDispatchVectorAdd)", "HAS_RDNA4_GPU", 4924, "if(HAS_RDNA4_GPU)",
     "translate to the host ISA, dispatch on the physical GPU"),
    ("vector_add", "HsaDbiNopAsmCdna4Hardware.PatchedKernelDispatchMatchesOriginal",
     "tests/dbi/hsa_dbi_nop_asm_test.cpp", 474, "TEST_F(HsaDbiNopAsmCdna4Hardware, PatchedKernelDispatchMatchesOriginal)",
     "HAS_CDNA4_GPU", 5391, "if(HAS_CDNA4_GPU)", "bare-hardware gfx950"),
    ("vector_add", "HsaDbiNopAsmCdna4Hardware.TrampolineIsActuallyExecutedByGpu",
     "tests/dbi/hsa_dbi_nop_asm_test.cpp", 478, "TEST_F(HsaDbiNopAsmCdna4Hardware, TrampolineIsActuallyExecutedByGpu)",
     "HAS_CDNA4_GPU", 5391, "if(HAS_CDNA4_GPU)", "bare-hardware gfx950"),
    ("vector_add_probe_gfx950", "HsaDbiNopProbeCdna4Hardware.PatchedKernelDispatchMatchesOriginal",
     "tests/dbi/hsa_dbi_nop_probe_test.cpp", 398,
     "TEST_F(HsaDbiNopProbeCdna4Hardware, PatchedKernelDispatchMatchesOriginal)", "HAS_CDNA4_GPU", 5744,
     "if(HAS_CDNA4_GPU)", "bare-hardware gfx950"),
    ("vector_add_probe_gfx950", "HsaDbiNopProbeCdna4Hardware.ProbeBodyIsActuallyCalledByGpu",
     "tests/dbi/hsa_dbi_nop_probe_test.cpp", 402, "TEST_F(HsaDbiNopProbeCdna4Hardware, ProbeBodyIsActuallyCalledByGpu)",
     "HAS_CDNA4_GPU", 5744, "if(HAS_CDNA4_GPU)", "bare-hardware gfx950"),
    ("matmul_mfma_16x16", "HsaTranslateTest.TranslateAndDispatchMfma16x16", "tests/dbt/hsa_translate_test.cpp", 315,
     "TEST(HsaTranslateTest, TranslateAndDispatchMfma16x16)", "HAS_RDNA4_GPU", 4960, "if(HAS_RDNA4_GPU)",
     "translate to the host ISA (RDNA4), dispatch on the physical GPU"),
    ("matmul_mfma_16x16", "HsaHooksTest.TranslateGfx950Mfma16x16ThroughToolsLib", "tests/dbt/hsa_hooks_test.cpp", 155,
     "TEST(HsaHooksTest, TranslateGfx950Mfma16x16ThroughToolsLib)", "HAS_GFX1201_GPU", 4935, "if(HAS_GFX1201_GPU)",
     "rocjitsu --config guest_gfx950_on_gfx1201.json on a physical gfx1201"),
    ("hipkittens_bf16fp32_256_256_64_32_with16x32", "HipKittensBf16MatmulDbtTest.With16x32DispatchesAndMatchesReference",
     "tests/dbt/cdna4_to_cdna3_hipkittens_test.cpp", 128,
     "TEST(HipKittensBf16MatmulDbtTest, With16x32DispatchesAndMatchesReference)", "HAS_CDNA3_GPU", 6581,
     "if(DEFINED HAS_CDNA3_GPU AND HAS_CDNA3_GPU)", "guest_gfx950_on_gfx942.json on a physical gfx942"),
    ("hipkittens_bf16fp32_256_256_64_32_with32x16", "HipKittensBf16MatmulDbtTest.With32x16DispatchesAndMatchesReference",
     "tests/dbt/cdna4_to_cdna3_hipkittens_test.cpp", 182,
     "TEST(HipKittensBf16MatmulDbtTest, With32x16DispatchesAndMatchesReference)", "HAS_CDNA3_GPU", 6581,
     "if(DEFINED HAS_CDNA3_GPU AND HAS_CDNA3_GPU)", "guest_gfx950_on_gfx942.json on a physical gfx942"),
]
for fixture, test, path, line, text, gate, gline, gtext, how in HOST_GPU:
    LAUNCHES.append(launch(f"{fixture}@{test}", fixture, "host-gpu", [path, line, text], None,
                           gtest=test, gate=[CM, gline, gtext], driver=how,
                           reason=f"needs a physical GPU ({gate} is FALSE: nod has no /dev/kfd), so the ctest is "
                                  "not registered"))
for fixture, _ctest, line, text, _config in TRANSLATED:
    if "DbtGuestTest" in _ctest:
        continue
    gtest = text.split("(")[1].rstrip(")").replace(", ", ".")
    LAUNCHES.append(launch(f"{fixture}@{gtest}", fixture, "host-gpu",
                           ["tests/dbt/cdna4_to_cdna3_dispatch_test.cpp", line, text], None, gtest=gtest,
                           gate=[CM, 5112, "if(HAS_CDNA3_GPU)"],
                           driver="translated to gfx942 and dispatched on a physical gfx942",
                           reason="needs a physical gfx942 (HAS_CDNA3_GPU is FALSE), so the bare-hardware ctest is "
                                  "not registered"))

# Uses that never execute fixture code; ctest names (or gtest names where noted).
OTHER_USES = {
    "vector_add": {
        "inspect": ["VectorAddCodeObjectTest.LoadsAndDecodes",
                    "HsaDbiNopAsmCdna4Static.PatchedElfActuallyContainsInstrumentation",
                    "HsaDbiNopAsmCdna4Sim.PatchedElfLoadsAndValidatesInHsaExecutable"],
        "translate-only": ["BinaryTranslatorE2E.TranslateVectorAddCdna4ToRdna4",
                           "BinaryTranslatorE2E.TranslateVectorAddCdna4ToCdna3",
                           "KernelDescriptorTranslator.Cdna4ToRdna4MaterializesWorkgroupIdsFromTtmpGridPayload",
                           "KernelDescriptorTranslator.Cdna4ToRdna4MaterializesXOnlyWorkgroupId",
                           "KernelDescriptorTranslator.Cdna4ToRdna4RejectsGuestWorkgroupInfo",
                           "KernelDescriptorTranslator.RejectsMissingGuestPrivateSegmentWaveOffsetSgpr",
                           "KernelDescriptorTranslator.Cdna4ToRdna4SkipsPrologueWhenNoWorkgroupIdsAreEnabled",
                           "KernelDescriptorTranslator.CdnaAccVgprExpansionGrowsUnifiedVgprAllocationForRdna4",
                           "KernelDescriptorTranslator.CdnaToCdnaMovesAccVgprBaseAboveSemanticScratch",
                           "KernelDescriptorTranslator.CdnaToCdnaMovesAccVgprBaseWithoutReportedAccVgprs",
                           "KernelDescriptorTranslator.CdnaToCdnaAllowsFullVgprAndAccVgprDescriptorAllocation",
                           "KernelDescriptorTranslator.Cdna1KeepsVgprAndAccumulatorAllocationsSeparate",
                           "KernelDescriptorTranslator.CdnaDescriptorAllowsReservedSgprAllocationRounding",
                           "KernelDescriptorTranslator.RdnaWave64UsesAmdhsaDescriptorVgprEncoding",
                           "CodeObjectPatcher.RejectsOutOfRangeKernelDescriptorUpdates",
                           "BinaryTranslatorE2E.OutputDecodesAsValidRdna4",
                           "BinaryTranslatorE2E.NoGfx9WaitcntInOutput",
                           "BinaryTranslatorE2E.RelocatedTextIsAtLeastOriginalSize",
                           "BinaryTranslatorE2E.WriteTranslatedElfToFile",
                           "BinaryTranslatorE2E.DumpTranslation"],
        "disabled": ["BinaryTranslatorE2E.DescriptorPrologueRedirectsEntryWithoutOverwritingOriginalEntry"],
        "disabled-note": "gtest BinaryTranslatorE2E.DISABLED_DescriptorPrologueRedirectsEntryWithoutOverwriting"
                         "OriginalEntry (tests/dbt/device_kernels_translate_tests.cpp:664); ctest lists it as "
                         "(Disabled) and never runs it; translation only",
    },
    "matmul_naive": {"inspect": ["MatmulCodeObjectTest.NaiveLoadsAndDecodes", "MatmulCodeObjectTest.NaiveUsesVALU",
                                 "MatmulCodeObjectTest.KernelDescriptorParsesCorrectly"]},
    "matmul_tiled": {"inspect": ["MatmulCodeObjectTest.TiledLoadsAndDecodes", "MatmulCodeObjectTest.TiledKernelDescriptor"]},
    "matmul_mfma": {"inspect": ["MatmulCodeObjectTest.MfmaLoadsAndDecodes",
                                "MatmulCodeObjectTest.MfmaHasMultipleMfmaInstructions"]},
    "multikernel_indirect_branch": {
        "translate-only": ["BinaryTranslatorE2E.TranslatesRealMultiKernelSharedSwappcCodeObject"],
        "inspect": ["BinaryTranslatorE2E.BuildsCfgForRealMultiKernelIndirectBranches",
                    "BinaryTranslatorE2E.CountsRealMultiKernelIndirectBranchCfgBlocksPerKernel",
                    "BinaryTranslatorE2E.SplitFixturesMatchFullFixtureCfgBlockCounts"]},
    "multikernel_indirect_branch_part0": {"inspect": ["BinaryTranslatorE2E.SplitFixturesMatchFullFixtureCfgBlockCounts"]},
    "multikernel_indirect_branch_part1": {"inspect": ["BinaryTranslatorE2E.SplitFixturesMatchFullFixtureCfgBlockCounts"]},
    "dynamic_copy_loop": {"translate-only": ["Cdna4ToCdna3DispatchTest.DynamicCopyLoopTranslates"]},
    "cvt_pk_bf16_f32": {"translate-only": ["Cdna4ToCdna3DispatchTest.VCvtPkBf16F32Translates"]},
    "virtual_lds_smoke": {"translate-only": ["Cdna4ToCdna3DispatchTest.VirtualLdsSmokeTranslatesWithSidecarMetadata"]},
    "triton_cdna4_matmul_dynamic_32x32x64": {"translate-only": ["Cdna4ToCdna3DispatchTest.TritonDynamicMatmulTranslates"]},
    "triton_cdna4_matmul_buffer_async_1024": {
        "translate-only": ["Cdna4ToCdna3DispatchTest.TritonBufferAsyncMatmulTranslates"]},
    "triton_cdna4_flash_attention_no_async_1024": {
        "translate-only": ["Cdna4ToCdna3DispatchTest.TritonFlashAttentionNoAsyncTranslates"]},
    "triton_cdna4_flash_attention_buffer_async_1024": {
        "translate-only": ["Cdna4ToCdna3DispatchTest.TritonFlashAttentionBufferAsyncTranslates"]},
    "hipkittens_bf16fp32_256_256_64_32_with16x32": {
        "translate-only": ["Cdna4ToCdna3DispatchTest.HipKittensBf16Matmul16x32TranslatesWithVirtualLdsMetadata"]},
    "hipkittens_bf16fp32_256_256_64_32_with32x16": {
        "translate-only": ["Cdna4ToCdna3DispatchTest.HipKittensBf16Matmul32x16TranslatesWithVirtualLdsMetadata"]},
    "vector_add_probe_gfx950": {"inspect": ["HsaDbiNopProbeCdna4Static.PatchedElfContainsProbeCallInstrumentation",
                                            "HsaDbiNopProbeCdna4Sim.PatchedElfLoadsAndValidatesInHsaExecutable"]},
    "rj_nop_probe_gfx950": {"inspect": ["HsaDbiNopProbeCdna4Static.PatchedElfContainsProbeCallInstrumentation",
                                        "HsaDbiNopProbeCdna4Sim.PatchedElfLoadsAndValidatesInHsaExecutable"]},
    "callable_sgpr_probe_gfx950": {"inspect": ["ProbeFixture.CallableSgprUseExceedsKernelDescriptor"]},
    "fault_injection_pc_global": {
        "not-built": ["FaultDropBarrier.CompiledGlobalLoadRejectsDropBeforePublishingMutation"],
        "not-built-note": "gtest in tests/rocjitsu_fault_injection_tests "
                          "(tests/patch/fault_injection/drop_barrier_test.cpp:2318, object path from "
                          "tests/CMakeLists.txt:2635); the binary failed to compile in $RJB "
                          "(atomic_ds_test.cpp, -Werror=stringop-overflow), ctest has the placeholder "
                          "rocjitsu_fault_injection_tests_NOT_BUILT; the test only mutates the image, it never "
                          "executes it"},
}

# Targets present in $RJB/build.ninja whose executable is missing. Evidence is what the build tree
# holds ($RJB has no build log): which object files exist under tests/CMakeFiles/<target>.dir.
TEST_BINARIES_NOT_BUILT = [
    {"target": "rocjitsu_fault_injection_tests",
     "evidence": "12 of 13 objects built; patch/fault_injection/atomic_ds_test.cpp.o missing, so the link never ran; "
                 "ctest registers the placeholder rocjitsu_fault_injection_tests_NOT_BUILT",
     "fixture_use": "fault_injection_pc_global.hsaco (mutation only, never executed)"},
    {"target": "hsa_init_test", "evidence": "hsa_init_test.cpp.o built, executable missing (link failed or never ran)",
     "fixture_use": "none"},
    {"target": "interposer_dup_test", "evidence": "interposer_dup_test.cpp.o missing", "fixture_use": "none"},
    {"target": "daemon_test", "evidence": "daemon_test.cpp.o missing", "fixture_use": "none"},
]


# ---------------------------------------------------------------------------------------
def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def check_anchor(base, anchor, errors):
    path, line, text = anchor
    if line is None:
        if not os.path.exists(os.path.join(base, path)):
            errors.append(f"anchor {path} does not exist")
        return
    full = os.path.join(base, path)
    try:
        lines = open(full, encoding="utf-8", errors="replace").read().split("\n")
    except OSError as e:
        errors.append(f"anchor {path}: {e}")
        return
    if line > len(lines) or text not in lines[line - 1]:
        errors.append(f"anchor {path}:{line} does not contain {text!r}")


def ctest_names(rjb):
    """Map registered ctest name -> number, and the set of names ctest marks (Disabled)."""
    out = subprocess.run(["ctest", "-N"], cwd=rjb, capture_output=True, text=True, check=True).stdout
    names, disabled = {}, set()
    for line in out.splitlines():
        m = re.match(r"\s*Test\s+#(\d+): (\S+)( \(Disabled\))?\s*$", line)
        if m:
            names[m.group(2)] = int(m.group(1))
            if m.group(3):
                disabled.add(m.group(2))
    return names, disabled


def cmake_cache(rjb):
    cache = {}
    for line in open(os.path.join(rjb, "CMakeCache.txt")):
        if line.startswith(("#", "//")) or "=" not in line:
            continue
        name, _, value = line.rstrip("\n").partition("=")
        cache[name.split(":")[0]] = value
    return cache


def llvm_tool(cache, name):
    amdcxx = cache.get("AMDCXX", "/opt/rocm/lib/llvm/bin/amdclang++")
    return os.path.join(os.path.dirname(amdcxx), name)


def device_elf(cache, artifact, work):
    """Return (device ELF path, bundle targets) for a host object or a raw code object."""
    if not artifact.endswith(".o"):
        return artifact, None
    stem = os.path.basename(artifact)
    fatbin = os.path.join(work, stem + ".fatbin")
    subprocess.run([llvm_tool(cache, "llvm-objcopy"), f"--dump-section=.hip_fatbin={fatbin}", artifact,
                    os.path.join(work, stem + ".discard")], check=True)
    listed = subprocess.run([llvm_tool(cache, "clang-offload-bundler"), "--type=o", "--list", f"--input={fatbin}"],
                            capture_output=True, text=True, check=True).stdout.split()
    devices = [t for t in listed if t.startswith("hip")]
    if len(devices) != 1:
        return None, listed
    elf = os.path.join(work, stem + ".co")
    subprocess.run([llvm_tool(cache, "clang-offload-bundler"), "--type=o", "--unbundle",
                    f"--targets={devices[0]}", f"--input={fatbin}", f"--output={elf}"], check=True)
    return elf, listed


def inspect_elf(cache, elf):
    hdr = subprocess.run([llvm_tool(cache, "llvm-readelf"), "-h", elf], capture_output=True, text=True,
                         check=True).stdout
    m = re.search(r"Flags:.*?\b(gfx[0-9a-f]+)\b", hdr)
    syms = subprocess.run([llvm_tool(cache, "llvm-readelf"), "-s", "--wide", elf], capture_output=True, text=True,
                          check=True).stdout
    kds = sorted({line.split()[-1][:-3] for line in syms.splitlines() if line.split() and line.split()[-1].endswith(".kd")})
    return (m.group(1) if m else None), kds


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--check", action="store_true", help="compare with the committed manifest instead of writing")
    a = ap.parse_args()
    rj, rjb = os.environ.get("RJ"), os.environ.get("RJB")
    if not rj or not rjb:
        sys.exit("gen_launch_manifest: RJ and RJB must be set")
    root = os.path.realpath(a.root)
    errors = []
    cache = cmake_cache(rjb)
    ctests, ctests_disabled = ctest_names(rjb)
    work = tempfile.mkdtemp(prefix="rjisa-launches-")

    # Directory census.
    listing = sorted(os.listdir(os.path.join(rj, "tests/kernels")))
    if listing != sorted(DIRECTORY):
        errors.append(f"tests/kernels listing changed: extra {sorted(set(listing) - set(DIRECTORY))}, "
                      f"missing {sorted(set(DIRECTORY) - set(listing))}")

    # Fixtures.
    fixtures = []
    for fid, f in FIXTURES.items():
        check_anchor(rj, f["rule"], errors)
        path = os.path.join(rjb, "kernels", f["artifact"])
        row = {"id": f"gfx950:tests/kernels:{fid}", "fixture": fid, "kind": f["kind"],
               "sources": [{"path": f"$RJ/tests/kernels/{s}",
                            "sha256": sha256_file(os.path.join(rj, "tests/kernels", s))} for s in f["sources"]],
               "rule": f"$RJ/{f['rule'][0]}:{f['rule'][1]}", "artifact": f"$RJB/kernels/{f['artifact']}",
               "built": os.path.exists(path)}
        if row["built"]:
            elf, bundle = device_elf(cache, path, work)
            row["artifact_sha256"] = sha256_file(path)
            if bundle is not None:
                row["offload_bundle_entries"] = bundle
            if elf is None:
                errors.append(f"{fid}: expected one device bundle, found {bundle}")
                continue
            target, kds = inspect_elf(cache, elf)
            row["device_elf_sha256"] = sha256_file(elf)
            row["target"] = target
            row["kernels"] = kds
            if target != "gfx950":
                errors.append(f"{fid}: device target {target}, expected gfx950")
        else:
            row["reason"] = "not built in $RJB"
        fixtures.append(row)

    # Completeness: every gfx950 code object in $RJB/kernels is a listed fixture.
    listed = {f["artifact"] for f in FIXTURES.values()}
    other_targets = []
    for path in sorted(glob.glob(os.path.join(rjb, "kernels", "*"))):
        name = os.path.basename(path)
        if name.endswith((".asm.o", ".bundle")):
            continue
        elf, bundle = device_elf(cache, path, work)
        target = inspect_elf(cache, elf)[0] if elf else None
        if target == "gfx950" and name not in listed:
            errors.append(f"$RJB/kernels/{name} is a gfx950 code object missing from FIXTURES")
        if target != "gfx950":
            other_targets.append({"artifact": f"$RJB/kernels/{name}", "target": target})

    # Launches.
    binaries = {}
    launches = []
    for row in LAUNCHES:
        r = dict(row)
        base = root if r["anchor"][0].startswith("oracle/") else rj
        check_anchor(base, r["anchor"], errors)
        if r["anchor"][1] is not None:
            r["anchor"] = f"$RJ/{r['anchor'][0]}:{r['anchor'][1]}"
        else:
            r["anchor"] = r["anchor"][0]
        if "gate" in r:
            check_anchor(rj, r["gate"], errors)
            r["gate"] = f"$RJ/{r['gate'][0]}:{r['gate'][1]}"
        fixture = next((f for f in fixtures if f["fixture"] == r["fixture"]), None)
        if fixture is None:
            errors.append(f"{r['id']}: unknown fixture")
        else:
            r["fixture_record"] = {k: fixture.get(k) for k in ("id", "artifact", "artifact_sha256",
                                                                "device_elf_sha256", "target")}
            r["fixture_record"]["sources"] = [src["path"] for src in fixture["sources"]]
        if r["ctest"] is not None:
            r["ctest_number"] = ctests.get(r["ctest"])
            if r["ctest_number"] is None:
                errors.append(f"{r['id']}: ctest {r['ctest']} is not registered in $RJB")
            if r["ctest"] in ctests_disabled:
                errors.append(f"{r['id']}: ctest {r['ctest']} is disabled")
        elif r["class"] == "host-gpu":
            if r["gtest"] in ctests:
                errors.append(f"{r['id']}: {r['gtest']} is registered; it should not be on a GPU-less host")
        binary = r.get("binary", "")
        if binary.startswith("tests/"):
            if binary not in binaries:
                p = os.path.join(rjb, binary)
                binaries[binary] = {"path": f"$RJB/{binary}", "built": os.path.exists(p),
                                    "sha256": sha256_file(p) if os.path.exists(p) else None}
            r["binary"] = f"$RJB/{binary}"
            r["binary_sha256"] = binaries[binary]["sha256"]
            built = binaries[binary]["built"]
        else:
            built = True
        registered = r["ctest"] is not None and r.get("ctest_number") is not None
        if r["id"].endswith("@lean-rj-isa/native_baseline"):
            # Driven by this repository; the frozen record must describe the same fixture build.
            registered = True
            frozen = json.load(open(os.path.join(root, r["anchor"])))
            r["launch_record_id"] = frozen["fixture_id"]
            co = frozen["code_object"]
            if fixture and (co["host_object_sha256"] != fixture.get("artifact_sha256")
                            or co["device_elf_sha256"] != fixture.get("device_elf_sha256")):
                errors.append(f"{r['id']}: {r['anchor']} code object differs from the fixture build")
        r["eligible"] = r["class"] in ("native", "native-patched") and registered and built
        if not r["eligible"] and "reason" not in r:
            r["reason"] = "test binary not built" if not built else "not registered"
        launches.append(r)

    # Other uses.
    other = {}
    for fid, uses in OTHER_USES.items():
        if fid not in FIXTURES:
            errors.append(f"other_uses: unknown fixture {fid}")
        out = {}
        for kind, names in uses.items():
            if kind.endswith("-note"):
                out[kind] = names
                continue
            out[kind] = []
            for n in names:
                num = ctests.get(n)
                if kind == "not-built":
                    if "rocjitsu_fault_injection_tests_NOT_BUILT" not in ctests:
                        errors.append("expected the rocjitsu_fault_injection_tests_NOT_BUILT placeholder")
                    out[kind].append({"gtest": n, "ctest": None})
                    continue
                if (kind == "disabled") != (n in ctests_disabled):
                    errors.append(f"other_uses {fid}: ctest {n} disabled state does not match {kind!r}")
                if num is None:
                    errors.append(f"other_uses {fid}: ctest {n} is not registered")
                out[kind].append({"ctest": n, "ctest_number": num})
        other[fid] = out

    # Per-fixture rollup.
    rollup = []
    for f in fixtures:
        fid = f["fixture"]
        rows = [r for r in launches if r["fixture"] == fid or fid in r.get("also_uses", [])]
        native = [r["id"] for r in rows if r["eligible"]]
        if native:
            status = "native"
        elif any(r["class"] == "translated" for r in rows):
            status = "translated-only"
        elif rows:
            status = "host-gpu-only"
        else:
            status = "never-executed"
        rollup.append({"fixture": fid, "status": status, "eligible_launches": len(native),
                       "other_launches": len(rows) - len(native),
                       "other_uses": sum(len(v) for k, v in other.get(fid, {}).items() if not k.endswith("-note"))})

    gates = []
    for g in GATES:
        check_anchor(rj, g["where"], errors)
        gates.append({"gate": g["gate"], "where": f"$RJ/{g['where'][0]}:{g['where'][1]}",
                      "cache_value": cache.get(g["cache"]) if g["cache"] else None,
                      "state": "open: every fixture behind it is built"})
    cli = os.path.join(rjb, "tools/rocjitsu/rocjitsu")
    by_class = {}
    for r in launches:
        by_class.setdefault(r["class"], 0)
        by_class[r["class"]] += 1

    doc = {
        "schema": "lean-rj-isa/launch-manifest/v1",
        "target": "gfx950",
        "generator": "tools/baseline/gen_launch_manifest.py",
        "pins": {"rocm_systems": "e74d2436033fa1b00b26d3fbff0d9a7fbd70b9d3", "rj": rj, "rjb": rjb},
        "inputs": {
            "kernels_cmake_sha256": sha256_file(os.path.join(rj, K)),
            "tests_cmake_sha256": sha256_file(os.path.join(rj, CM)),
            "cmake_cache": {k: cache.get(k) for k in ("CMAKE_BUILD_TYPE", "AMDCXX", "CLANG_OFFLOAD_BUNDLER",
                                                       "ROCM_PATH", "ROCJITSU_ENABLE_INTERPOSER", "RJ_INSTALL_TESTS",
                                                       "ROCJITSU_HOST_CPU_BASELINE")},
            "ctest_registered": len(ctests),
            "host_gpu": "none (no /dev/kfd): HAS_CDNA3_GPU, HAS_CDNA4_GPU, HAS_RDNA4_GPU, HAS_GFX1201_GPU are FALSE "
                        "(tests/CMakeLists.txt:4824-4860)",
            "rocjitsu_cli": {"path": "$RJB/tools/rocjitsu/rocjitsu",
                             "sha256": sha256_file(cli) if os.path.exists(cli) else None},
        },
        "summary": {
            "gfx950_fixtures": len(fixtures),
            "gfx950_fixtures_built": sum(f["built"] for f in fixtures),
            "fixtures_by_status": {s: [f["fixture"] for f in rollup if f["status"] == s]
                                   for s in ("native", "translated-only", "host-gpu-only", "never-executed")},
            "launches": len(launches),
            "eligible_launches": sum(r["eligible"] for r in launches),
            "launches_by_class": by_class,
            "not_eligible": {r["id"]: r["reason"] for r in launches if not r["eligible"]},
        },
        "directory": [{"entry": k, "disposition": v} for k, v in sorted(DIRECTORY.items())],
        "build_gates": gates,
        "fixtures": fixtures,
        "fixture_rollup": rollup,
        "launches": launches,
        "other_uses": other,
        "test_binaries": sorted(binaries.values(), key=lambda b: b["path"]),
        "test_binaries_not_built": TEST_BINARIES_NOT_BUILT,
        "other_target_artifacts": other_targets,
    }
    for t in TEST_BINARIES_NOT_BUILT:
        if os.path.exists(os.path.join(rjb, "tests", t["target"])):
            errors.append(f"{t['target']} exists in $RJB/tests; update TEST_BINARIES_NOT_BUILT")
    if errors:
        for e in errors:
            print("ERROR", e)
        sys.exit(1)
    text = json.dumps(doc, indent=1) + "\n"
    out = os.path.join(root, OUT)
    if a.check:
        if open(out).read() != text:
            sys.exit(f"gen_launch_manifest: {OUT} is stale; regenerate it")
        print(f"gen_launch_manifest: {OUT} is current")
        return
    with open(out, "w") as f:
        f.write(text)
    s = doc["summary"]
    print(f"wrote {OUT}: {s['gfx950_fixtures']} gfx950 fixtures, {s['launches']} launches, "
          f"{s['eligible_launches']} eligible, by class {s['launches_by_class']}")


if __name__ == "__main__":
    main()
