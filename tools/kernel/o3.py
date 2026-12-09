#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O3 kernel oracle: fixture list, native recordings, manifest and checks (docs/o3.md).

Subcommands (run from the repo root on nod):
  fixtures [--check]   write inventory/isa/cdna4/o3_fixtures.json and the generated fixture
                       section of docs/o3.md from the gfx950 launch manifest
                       (oracle/baseline/gfx950_launches.json), the O3 table below and the
                       pinned build's artifacts; --check compares instead of writing
  record [--out DIR] [--only ID...] [--no-trace] [--jobs N]
                       run every recorded fixture with the recorder ($KERNELREC_BUILD); without
                       --out, write the committed recordings (oracle/kernel/recordings) and the
                       manifest (inventory/isa/cdna4/o3_manifest.json)
  check [--records DIR] [--manifest-only]
                       the manifest's identity matches the tree; every recording matches its
                       manifest entry (digest, corpus identity, fixture) and its declared expected
                       outcome (wave counts, outcome fields, the upstream golden check); every
                       relational fixture equals its reference under the relational rules
  relational DIR       the relational check alone, on the recordings in DIR (.json or .json.gz)
  outcomes DIR         the expected-outcome checks alone, on the recordings in DIR
  same DIR_A DIR_B [--ignore-trace]
                       deterministic fixtures: the two recording sets are identical (with
                       --ignore-trace, after dropping the trace and per-wave instruction counts)
  check-results FILE   results of isatest_o3 carry the current results identity
  baseline-crosscheck  the native_baseline recording equals oracle/baseline's frozen waves and C
  isatest-args         print the isatest_o3 arguments for the committed recordings

Environment: RJ (pinned rocjitsu source), RJB (pinned Release build), KERNELREC_BUILD (recorder
build, default ~/rjisa-builds/kernelrec).
"""

import argparse
import gzip
import hashlib
import io
import json
import math
import os
import shutil
import struct
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "baseline"))
import build_harness as bh  # noqa: E402  (compile_flags, link_statement, sha256_file)

FIXTURES = "inventory/isa/cdna4/o3_fixtures.json"
MANIFEST = "inventory/isa/cdna4/o3_manifest.json"
RECORDINGS = "oracle/kernel/recordings"
RECORDER_SRC = "oracle/kernel/src"
COMPARATOR = "oracle/kernel/comparator.json"
LAUNCHES = "oracle/baseline/gfx950_launches.json"
DOC = "docs/o3.md"
TOOL = "tools/kernel/o3.py"
SCHEMA_FIXTURES = "lean-rj-isa/o3-fixtures/v1"
SCHEMA_MANIFEST = "lean-rj-isa/o3-manifest/v1"
SCHEMA_RECORDING = "lean-rj-isa/o3-recording/v1"
CONFIG = "configs/gfx950_mi350x.json"
TARGET = {"arch": "gfx950", "rocjitsu_arch": "cdna4", "wave": 64}

# Mnemonics whose result depends on the clock or on placement; a fixture that executes one needs
# a clock/placement trace in its recording (none of the recorded fixtures does).
NONDET_MNEMONICS = ("s_memtime", "s_memrealtime", "s_getreg_b32", "s_getreg_b64", "s_get_waveid",
                    "s_sethalt", "s_trap", "s_sleep")


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_file(path):
    return bh.sha256_file(path)


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def die(msg):
    print(f"o3.py: {msg}", file=sys.stderr)
    sys.exit(1)


def rj_dir():
    return os.environ.get("RJ", os.path.expanduser("~/rj-arith-upstream/rocm-systems/emulation/rocjitsu"))


def rjb_dir():
    return os.environ.get("RJB", os.path.expanduser("~/rj-arith-upstream/build-rocjitsu-e74d2436"))


def build_dir():
    return os.environ.get("KERNELREC_BUILD", os.path.expanduser("~/rjisa-builds/kernelrec"))


def write_json(path, obj):
    with open(path, "w") as f:
        json.dump(obj, f, indent=1, sort_keys=True)
        f.write("\n")


def gzip_bytes(data):
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, compresslevel=6, mtime=0) as g:
        g.write(data)
    return buf.getvalue()


def file_name(fid):
    """Recording file of a fixture id: '@' and '+' kept, '/' mapped to '_'."""
    return fid.replace("/", "_") + ".json"


# ---- the O3 table ------------------------------------------------------------------------
#
# One entry per eligible launch of oracle/baseline/gfx950_launches.json. A launch with several
# runs (CpuDispatchThreadsPreserveOutputBytes) has one O3 fixture per run (`id+run`). A launch
# whose upstream schedule is nondeterministic gets a relational oracle against a deterministic
# fixture with the same launch inputs; when no upstream launch is that fixture, a `+serial`
# fixture (role "serialization") is recorded for it.

VA = "$RJ/tests/vector_add_test.cpp"
MM = "$RJ/tests/matmul_test.cpp"
XF = "$RJ/tests/xcd_fanout_kfd_test.cpp"

VA_IN = {"A": "(i % 97) * 0.1f", "B": "(i % 61) * 0.2f", "C": "0.0f", "N": 18432,
         "addresses": {"code": "0x10000", "A": "0x100000", "B": "0x200000", "C": "0x300000",
                       "kernarg": "0x400000"},
         "kernarg": "{u64 A, u64 B, u64 C, u32 N}: 28 bytes + 4 padding bytes (32 copied; the "
                    "recorder writes the padding as 0, upstream leaves it unspecified)"}
MM_IN = {"A": "(i % 17) * 0.1f", "B": "(i % 13) * 0.1f", "C": "0.0f",
         "addresses": VA_IN["addresses"], "kernarg": VA_IN["kernarg"]}

DETERMINISTIC = {"kind": "deterministic",
                 "schedule": "one engine thread and one CPU dispatch thread: the recording's "
                             "per-wave placement (xcd, se, cu, slot, register bases) and "
                             "dispatch/end sequence numbers are the schedule a replay follows; "
                             "no clock or placement-dependent instruction executes"}


def relational(ref, why):
    return {"kind": "relational", "reference": ref, "why": why,
            "oracle": "outcome, every wave's live-outs and placement (keyed by dispatch, "
                      "workgroup, wave) and the declared memory equal the reference "
                      "fixture's; the end order is not compared"}


MT_WHY = "8 engine threads, one simdojo partition per XCD: cross-XCD interleaving is host-scheduled"


def va_rec(**kw):
    r = {"driver": "per-xcd", "artifact": "kernels/vector_add.o", "kernel": "vector_add",
         "load": "segments", "inputs": "vector_add", "n": 18432, "total_wgs": 288, "block": 64,
         "engine_threads": 1, "trace": True}
    r.update(kw)
    return r


def fo_rec(**kw):
    r = va_rec(driver="fanout", grid=18432)
    del r["total_wgs"]
    r.update(kw)
    return r


def mm_rec(kernel, n, **kw):
    r = {"driver": "per-xcd", "artifact": f"kernels/{kernel}.o", "kernel": kernel,
         "load": "segments", "inputs": "matmul", "n": n, "total_wgs": 288, "block": 64,
         "engine_threads": 1, "trace": True}
    r.update(kw)
    return r


def expect(waves, golden, wgs_per_xcd, signal_after=None, extra=None):
    e = {"engine": "completed", "waves_dispatched": waves, "waves_halted": waves,
         "waves_cancelled": 0, "waves_resident": 0, "traps": 0, "exec_errors": 0,
         "any_cu_active_after": False, "wgs_per_xcd": wgs_per_xcd, "golden": golden}
    if signal_after is not None:
        e["signal_after"] = signal_after
    if extra:
        e.update(extra)
    return e


E288 = [36] * 8
MT = {"engine_threads": 8, "partition_by_xcd": True, "trace": False}

TABLE = {
    "vector_add@VectorAddStressTest.AllCUsGoldenReference": {
        "anchors": [f"{VA}:79-155", f"{VA}:197-201"],
        "dispatch": "8 AQL queues (one per XCD CP, workgroup id offset 36*xcd), grid 2304 / "
                    "workgroup 64 each, no fences, no signal; code: .rodata and .text at "
                    "0x10000 + vaddr (not load_to_memory)",
        "inputs": VA_IN,
        "runs": {None: {"recorder": va_rec(load="sections", dispatch_threads=1),
                        "determinism": DETERMINISTIC,
                        "expected": expect(288, "vector_add", E288)}},
    },
    "vector_add@VectorAddStressTest.CpuDispatchThreadsPreserveOutputBytes": {
        "anchors": [f"{VA}:203-212", f"{VA}:79-155"],
        "dispatch": "the AllCUsGoldenReference launch twice: CPU dispatch threads 1, then 8",
        "inputs": VA_IN,
        "runs": {
            "dt1": {"recorder": va_rec(load="sections", dispatch_threads=1),
                    "determinism": DETERMINISTIC,
                    "expected": expect(288, "vector_add", E288)},
            "dt8": {"recorder": va_rec(load="sections", dispatch_threads=8, trace=False),
                    "determinism": relational(
                        "vector_add@VectorAddStressTest.CpuDispatchThreadsPreserveOutputBytes+dt1",
                        "SoC::set_dispatch_threads(8): an 8-worker CPU dispatch pool"),
                    "expected": expect(288, "vector_add", E288)},
        },
    },
    "vector_add@VectorAddStressTest.AllCUsGoldenReference_MultiThreaded": {
        "anchors": [f"{VA}:217-280"],
        "dispatch": "as AllCUsGoldenReference, with load_to_memory and 8 engine threads "
                    "partitioned by XCD (partition_topology_by_xcds)",
        "inputs": VA_IN,
        "runs": {
            None: {"recorder": va_rec(**MT),
                   "determinism": relational(
                       "vector_add@VectorAddStressTest.AllCUsGoldenReference_MultiThreaded+serial",
                       MT_WHY),
                   "expected": expect(288, "vector_add", E288)},
            "serial": {"role": "serialization",
                       "recorder": va_rec(),
                       "determinism": DETERMINISTIC,
                       "expected": expect(288, "vector_add", E288),
                       "note": "not an upstream launch: the same launch with one engine thread, "
                               "the deterministic schedule the multithreaded launch is compared to"},
        },
    },
    "vector_add@VectorAddStressTest.FanoutAgentAcquireReachesEveryXcdsCaches": {
        "anchors": [f"{VA}:385-490", f"{VA}:495-504"],
        "dispatch": "stale -1.0f A and B pulled through every XCD L2, real inputs written behind "
                    "the caches; one fan-out queue (assign_queue_owner_cp(0)), grid 18432 / "
                    "workgroup 64, acquire AGENT, no release fence, no signal",
        "inputs": VA_IN,
        "runs": {None: {"recorder": fo_rec(driver="fanout-primed", acquire="agent"),
                        "determinism": DETERMINISTIC,
                        "expected": expect(288, "vector_add", E288)}},
        "model_note": "the agent-scope acquire invalidates every XCD's stale lines, so a machine "
                      "with coherent memory (no cache model) must reproduce the golden C",
    },
    "vector_add@VectorAddStressTest.FanoutWithoutAcquireKeepsStalePeerCaches": {
        "anchors": [f"{VA}:385-490", f"{VA}:506-512"],
        "dispatch": "as FanoutAgentAcquire with acquire NONE",
        "inputs": VA_IN,
        "requires": ["l2-stale-lines"],
        "runs": {None: {"recorder": fo_rec(driver="fanout-primed", acquire="none"),
                        "determinism": DETERMINISTIC,
                        "expected": expect(288, "vector_add_stale", E288)}},
        "model_note": "negative control: C is computed from stale cached inputs, so only a "
                      "machine that models per-XCD L2 contents can reproduce it",
    },
    "vector_add@VectorAddStressTest.FanoutHoldsTheSignalUntilTheWholeGridRetires": {
        "anchors": [f"{VA}:580-688", f"{VA}:690-692"],
        "dispatch": "one fan-out queue, grid 18432 / workgroup 64, acquire AGENT, completion "
                    "signal at 0x500000 (value 5, kind left 0); upstream installs "
                    "SignalOrderPlugin, the recorder installs its own observer instead",
        "inputs": VA_IN,
        "runs": {None: {"recorder": fo_rec(acquire="agent", signal=5),
                        "determinism": DETERMINISTIC,
                        "expected": expect(288, "vector_add", E288, signal_after=4)}},
    },
    "vector_add@VectorAddStressTest.FanoutHoldsTheSignalUntilTheWholeGridRetires_MultiThreaded": {
        "anchors": [f"{VA}:580-688", f"{VA}:694-696"],
        "dispatch": "as FanoutHoldsTheSignal with 8 engine threads partitioned by XCD",
        "inputs": VA_IN,
        "runs": {None: {"recorder": fo_rec(acquire="agent", signal=5, **MT),
                        "determinism": relational(
                            "vector_add@VectorAddStressTest.FanoutHoldsTheSignalUntilTheWholeGridRetires",
                            MT_WHY),
                        "expected": expect(288, "vector_add", E288, signal_after=4)}},
    },
    "vector_add@VectorAddStressTest.FanoutSingleQueueGoldenReference": {
        "anchors": [f"{VA}:305-372", f"{VA}:698-700"],
        "dispatch": "one fan-out queue (assign_queue_owner_cp(0)), grid 18432 / workgroup 64, "
                    "no fences, no signal",
        "inputs": VA_IN,
        "runs": {None: {"recorder": fo_rec(),
                        "determinism": DETERMINISTIC,
                        "expected": expect(288, "vector_add", E288)}},
    },
    "vector_add@VectorAddStressTest.FanoutSingleQueueGoldenReference_MultiThreaded": {
        "anchors": [f"{VA}:305-372", f"{VA}:706-708"],
        "dispatch": "as FanoutSingleQueueGoldenReference with 8 engine threads partitioned by XCD",
        "inputs": VA_IN,
        "runs": {None: {"recorder": fo_rec(**MT),
                        "determinism": relational(
                            "vector_add@VectorAddStressTest.FanoutSingleQueueGoldenReference",
                            MT_WHY),
                        "expected": expect(288, "vector_add", E288)}},
    },
    "matmul_tiled@MatmulStressTest.TiledAllCUs": {
        "anchors": [f"{MM}:110-190", f"{MM}:300-356"],
        "dispatch": "8 per-XCD AQL queues, grid 2304 / workgroup 64 each (288 workgroups; the "
                    "last 32 leave through the bounds check), no fences, no signal",
        "inputs": dict(MM_IN, N=128),
        "runs": {None: {"recorder": mm_rec("matmul_tiled", 128),
                        "determinism": DETERMINISTIC,
                        "expected": expect(288, "matmul", E288)}},
    },
    "matmul_tiled@MatmulStressTest.TiledAllCUs_MultiThreaded": {
        "anchors": [f"{MM}:110-190", f"{MM}:365-367"],
        "dispatch": "as TiledAllCUs with 8 engine threads partitioned by XCD",
        "inputs": dict(MM_IN, N=128),
        "runs": {None: {"recorder": mm_rec("matmul_tiled", 128, **MT),
                        "determinism": relational("matmul_tiled@MatmulStressTest.TiledAllCUs",
                                                  MT_WHY),
                        "expected": expect(288, "matmul", E288)}},
    },
    "matmul_mfma@MatmulStressTest.MfmaAllCUs": {
        "anchors": [f"{MM}:110-190", f"{MM}:358-360"],
        "dispatch": "8 per-XCD AQL queues, grid 2304 / workgroup 64 each (256 useful 4x4 tiles, "
                    "32 bounded exits), no fences, no signal",
        "inputs": dict(MM_IN, N=64),
        "runs": {None: {"recorder": mm_rec("matmul_mfma", 64),
                        "determinism": DETERMINISTIC,
                        "expected": expect(288, "matmul", E288)}},
    },
    "matmul_mfma@MatmulStressTest.MfmaAllCUs_MultiThreaded": {
        "anchors": [f"{MM}:110-190", f"{MM}:369-371"],
        "dispatch": "as MfmaAllCUs with 8 engine threads partitioned by XCD",
        "inputs": dict(MM_IN, N=64),
        "runs": {None: {"recorder": mm_rec("matmul_mfma", 64, **MT),
                        "determinism": relational("matmul_mfma@MatmulStressTest.MfmaAllCUs",
                                                  MT_WHY),
                        "expected": expect(288, "matmul", E288)}},
    },
    "scratch_spill_probe@XcdFanoutKfdTest.FanoutRunsAPrivateMemoryKernelAcrossEveryXcd": {
        "anchors": [f"{XF}:59-200", f"{XF}:222-396"],
        "dispatch": "SimulatedKfd process with USERPTR arenas, SET_SCRATCH_BACKING_VA and an AQL "
                    "queue created by CREATE_QUEUE (fanned out to 8 XCDs); grid 512 / workgroup "
                    "64 (one workgroup per XCD), private_segment_size from the descriptor, "
                    "acquire and release AGENT, signal 1; the engine runs on its own thread",
        "inputs": {"kernarg": "{u64 out, u32 n = 512, u32 workgroup_size = 64}",
                   "out": "512 u32, zero", "scratch": "8 MiB queue-owned pool, "
                   "compute_tmpring_size = 4 | (wave_stride / 1024) << 12",
                   "addresses": "host arenas at fixed addresses 0x5a0000000000 (image, out, "
                                "kernarg, ring, queue descriptor, signal) and 0x5a0100000000 "
                                "(scratch); upstream uses static arrays at ASLR-chosen addresses"},
        "runs": {None: {"recorder": {"driver": "kfd-scratch",
                                     "artifact": "kernels/scratch_spill_probe.o",
                                     "kernel": "scratch_spill_probe", "load": "segments",
                                     "grid": 512, "block": 64, "acquire": "agent",
                                     "release": "agent", "signal": 1, "trace": True},
                        "determinism": dict(DETERMINISTIC, schedule=(
                            "one engine thread on its own host thread, started before the "
                            "doorbell; the dispatch starts when the doorbell poll sees it, which "
                            "does not change the order of work inside the dispatch: the recorded "
                            "placement and sequence numbers are the schedule")),
                        "expected": expect(8, "scratch_probe", [1] * 8, signal_after=0)}},
    },
    "matmul_tiled@lean-rj-isa/native_baseline": {
        "anchors": ["oracle/baseline/harness/native_launch.cpp", "oracle/baseline/manifest.json"],
        "dispatch": "one AQL packet on XCD 0: grid 256 / workgroup 64 (workgroup 2 partial, 3 out "
                    "of bounds), system-scope acquire and release, completion signal 1 (kind 1); "
                    "load_config with 1 host thread; CPU level 0 on every CU",
        "inputs": dict(MM_IN, N=12, C="0xa5a5a5a5 for C and 64 guard words"),
        "runs": {None: {"recorder": {"driver": "single", "artifact": "kernels/matmul_tiled.o",
                                     "kernel": "matmul_tiled", "load": "segments",
                                     "inputs": "matmul-guard", "n": 12, "grid": 256, "block": 64,
                                     "engine_threads": 1, "dispatch_threads": 1,
                                     "host_threads": "1", "acquire": "system",
                                     "release": "system", "signal": 1, "signal_kind": 1,
                                     "cpu_limit": "baseline", "trace": True},
                        "determinism": DETERMINISTIC,
                        "expected": expect(4, "matmul_guard", [4, 0, 0, 0, 0, 0, 0, 0],
                                           signal_after=0)}},
    },
    "virtual_lds_smoke@lean-rj-isa/barrier_lds": {
        "anchors": ["$RJ/tests/kernels/virtual_lds_smoke.hip",
                    "$RJ/tests/dbt/cdna4_to_cdna3_dispatch_test.cpp:1078-1146"],
        "dispatch": "one AQL packet on XCD 0: grid 10240 / workgroup 256 (40 workgroups of 4 "
                    "waves, 108288 bytes of static LDS each, so one workgroup per CU at a time: "
                    "the last 4 are placed after earlier ones retire), no fences, no signal; the "
                    "kernel writes LDS, waits at s_barrier and reads entries other waves of its "
                    "workgroup wrote",
        "inputs": {"input": "input[i] = 0x13572468 ^ (i * 0x045d9f3b), 10240 u32",
                   "output": "4 u32 per work item, preset to 0xdeadbeef",
                   "addresses": {"code": "0x10000", "input": "0x100000", "output": "0x300000",
                                 "kernarg": "0x400000"},
                   "kernarg": "{u64 input, u64 output, u32 workgroup_size = 256}: 20 bytes + 4 "
                              "zero padding bytes"},
        "runs": {None: {"recorder": {"driver": "single", "artifact": "kernels/virtual_lds_smoke.o",
                                     "kernel": "virtual_lds_smoke", "load": "segments",
                                     "inputs": "virtual_lds", "grid": 10240, "block": 256,
                                     "engine_threads": 1, "dispatch_threads": 1, "trace": True},
                        "determinism": DETERMINISTIC,
                        "expected": expect(160, "virtual_lds", [40, 0, 0, 0, 0, 0, 0, 0])}},
        "model_note": "the multiwave workgroup fixture: s_barrier release, LDS shared by the "
                      "waves of a workgroup, workgroups placed into slots freed by retired ones",
    },
}

# Launches this repository defines for the machine, on a launch-manifest fixture's code object
# (not upstream tests, so not in the launch manifest): the recorder drives them like the others.
PROJECT = {
    "virtual_lds_smoke@lean-rj-isa/barrier_lds": {
        "fixture": "virtual_lds_smoke", "kernel": "virtual_lds_smoke", "class": "native",
        "anchor": "oracle/kernel/src/harness.cpp", "config": "configs/gfx950_mi350x.json",
        "expected": "every output word as virtual_lds_smoke.hip computes it from the input "
                    "(the upstream test's check on the translated run)"},
}

DEFERRED_DBI = ("launched by the rocjitsu CLI through the interposer and ROCr on "
                "gfx950_mi350x_kmd.json (rj_run_filtered_gtest.cmake): the code that runs is "
                "the DBI-patched image the Instrumentor produces in SetUp, ROCr chooses the "
                "buffer, queue and code addresses, and the engine and dispatch thread counts come "
                "from the host core count; the in-process recorder does not drive ROCr or the "
                "Instrumentor, so these launches are not recorded")

DEFERRED = {
    "vector_add@HsaDbiNopAsmCdna4Sim.PatchedKernelDispatchMatchesOriginal": DEFERRED_DBI,
    "vector_add@HsaDbiNopAsmCdna4Sim.TrampolineIsActuallyExecutedByGpu": DEFERRED_DBI,
    "vector_add_probe_gfx950@HsaDbiNopProbeCdna4Sim.PatchedKernelDispatchMatchesOriginal": DEFERRED_DBI,
    "vector_add_probe_gfx950@HsaDbiNopProbeCdna4Sim.ProbeBodyIsActuallyCalledByGpu": DEFERRED_DBI,
}

OBSERVATIONS = {
    "outcome": "engine exit reason and code, waves dispatched/halted/cancelled/still resident, "
               "trap entries, waves with an instruction execution error, workgroups per XCD, "
               "any CU still active after the run, the completion signal's value after the run",
    "waves": "every wave in onAmdgpuWavefrontHalted (or onAmdgpuWavefrontCancelled), fired "
             "before the wave's registers are freed (wavefront.cpp:379-394), keyed by "
             "(dispatch ordinal, workgroup id, wave in group): PC, EXEC, VCC, FLAT_SCRATCH, M0, "
             "STATUS, MODE, TRAPSTS, TTMP0-15, SGPRs below num_sgprs, num_vgprs VGPRs (v0.., then "
             "the AccVGPRs a0.. when ACCUM_OFFSET splits the allocation), execution error, trap "
             "entries; placement and sequence numbers as the schedule",
    "memory": "the declared regions after engine->run() and soc->flush_all() (KFD: after the "
              "signal dropped and the engine exited): outputs in full, inputs as unchanged or "
              "in full",
}


def observation_points(rec, expected):
    """What the recording of a fixture observes (OBSERVATIONS describes each point)."""
    return {
        "outcome": True,
        "waves": {"count": expected["waves_halted"] + expected["waves_cancelled"],
                  "key": ["dispatch", "wg", "wave"],
                  "dispatch_ordinal": "xcd" if rec["driver"] == "per-xcd" else "0"},
        "memory": (["out"] if rec["driver"] == "kfd-scratch"
                   else ["input", "output"] if rec.get("inputs") == "virtual_lds"
                   else ["A", "B", "C"]),
        "signal": rec.get("signal", -1) >= 0,
        "trace": bool(rec.get("trace")),
    }


def fixture_entries(launch_manifest, rjb):
    lm = {l["id"]: l for l in launch_manifest["launches"]}
    fx = {f["fixture"]: f for f in launch_manifest["fixtures"]}
    eligible = [l["id"] for l in launch_manifest["launches"] if l.get("eligible")]
    missing = [i for i in eligible + list(PROJECT) if i not in TABLE and i not in DEFERRED]
    extra = [i for i in list(TABLE) + list(DEFERRED) if i not in eligible and i not in PROJECT]
    clash = [i for i in PROJECT if i in lm]
    if missing or extra or clash:
        die(f"O3 table out of step with {LAUNCHES}: missing {missing}, not eligible {extra}, "
            f"project launches in the launch manifest {clash}")
    out = []
    for lid in eligible + list(PROJECT):
        l = dict(PROJECT[lid], id=lid, ctest=None) if lid in PROJECT else lm[lid]
        f = fx[l["fixture"]]
        art = f["artifact"].replace("$RJB", rjb)
        code = {"fixture": l["fixture"], "artifact": f["artifact"],
                "artifact_sha256": sha256_file(art), "device_elf_sha256": f["device_elf_sha256"],
                "target": f["target"], "kernel": l.get("kernel")}
        if code["artifact_sha256"] != f["artifact_sha256"]:
            die(f"{f['artifact']} changed since {LAUNCHES}")
        base = {"launch": lid, "ctest": l.get("ctest"), "anchor": l.get("anchor"),
                "launch_class": l["class"], "config": l.get("config"), "code_object": code}
        if lid in DEFERRED:
            out.append(dict(base, id=lid, status="deferred", reason=DEFERRED[lid],
                            upstream={"dispatch": l.get("dispatch"), "inputs": l.get("inputs"),
                                      "expected": l.get("expected")}))
            continue
        t = TABLE[lid]
        for run, r in t["runs"].items():
            fid = lid if run is None else f"{lid}+{run}"
            rec = dict(r["recorder"])
            e = dict(base, id=fid, status="recorded", role=r.get("role", "launch"),
                     file=file_name(fid) + ".gz",
                     anchors=t["anchors"], launch_inputs={"dispatch": t["dispatch"],
                                                          "inputs": t["inputs"]},
                     recorder=rec, determinism=r["determinism"], expected=r["expected"],
                     requires=t.get("requires", []),
                     upstream_expected=l.get("expected"),
                     observation_points=observation_points(rec, r["expected"]))
            if "note" in r:
                e["note"] = r["note"]
            if "model_note" in t:
                e["model_note"] = t["model_note"]
            out.append(e)
    ids = [e["id"] for e in out]
    for e in out:
        ref = e.get("determinism", {}).get("reference")
        if ref and ref not in ids:
            die(f"{e['id']}: relational reference {ref} is not a fixture")
    return out


def kernels_dir_entries(rj):
    return sorted(os.listdir(os.path.join(rj, "tests", "kernels")))


def build_fixture_list(root):
    rj, rjb = rj_dir(), rjb_dir()
    lpath = os.path.join(root, LAUNCHES)
    lman = json.load(open(lpath))
    entries = fixture_entries(lman, rjb)
    directory = kernels_dir_entries(rj)
    listed = sorted(d["entry"] for d in lman["directory"])
    if directory != listed:
        die(f"$RJ/tests/kernels has {len(directory)} entries, {LAUNCHES} lists {len(listed)}: "
            "regenerate the launch manifest")
    summary = lman["summary"]
    not_eligible = [{"launch": l["id"], "class": l["class"],
                     "reason": summary["not_eligible"].get(l["id"], "")}
                    for l in lman["launches"] if not l.get("eligible")]
    recorded = [e for e in entries if e["status"] == "recorded"]
    deferred = [e for e in entries if e["status"] == "deferred"]
    launches_recorded = sorted({e["launch"] for e in recorded if e["launch"] not in PROJECT})
    denominator = {
        "kernels_dir_entries": len(directory),
        "gfx950_fixtures": summary["gfx950_fixtures"],
        "gfx950_fixtures_built": summary["gfx950_fixtures_built"],
        "fixtures_by_status": summary["fixtures_by_status"],
        "launch_sites": summary["launches"],
        "launches_by_class": summary["launches_by_class"],
        "eligible_launches": summary["eligible_launches"],
        "eligible_launches_recorded": len(launches_recorded),
        "eligible_launches_deferred": len(deferred),
        "not_eligible_launches": len(not_eligible),
        "project_launches": len(PROJECT),
        "o3_fixtures": len(entries),
        "o3_fixtures_recorded": len(recorded),
        "o3_fixtures_by_determinism": {
            k: sum(1 for e in recorded if e["determinism"]["kind"] == k)
            for k in ("deterministic", "relational")},
        "o3_fixtures_requiring_a_model_feature": sorted(e["id"] for e in recorded if e["requires"]),
    }
    return {
        "schema": SCHEMA_FIXTURES,
        "generator": TOOL,
        "target": TARGET,
        "pins": lman["pins"],
        "sources": {
            "launch_manifest": {"path": LAUNCHES, "sha256": sha256_file(lpath)},
            "kernels_cmake_sha256": lman["inputs"]["kernels_cmake_sha256"],
            "build_gates": lman["build_gates"],
            "config": {"path": "$RJ/" + CONFIG,
                       "sha256": sha256_file(os.path.join(rj, CONFIG))},
        },
        "observations": OBSERVATIONS,
        "denominator": denominator,
        "directory": lman["directory"],
        "gfx950_fixtures": [
            dict(r, o3_fixtures=sorted(e["id"] for e in recorded
                                       if e["code_object"]["fixture"] == r["fixture"]))
            for r in lman["fixture_rollup"]],
        "fixtures": entries,
        "not_eligible": not_eligible,
        "other_uses": lman["other_uses"],
    }


def doc_section(fl):
    d = fl["denominator"]
    lines = [
        f"Generated by `{TOOL} fixtures` from `{LAUNCHES}`; do not edit.",
        "",
        f"- `$RJ/tests/kernels`: {d['kernels_dir_entries']} entries; "
        f"{d['gfx950_fixtures']} gfx950 fixtures, {d['gfx950_fixtures_built']} built.",
        f"- Launch sites: {d['launch_sites']} "
        f"({', '.join(f'{k} {v}' for k, v in sorted(d['launches_by_class'].items()))}).",
        f"- Eligible launches: {d['eligible_launches']}; recorded {d['eligible_launches_recorded']}, "
        f"deferred {d['eligible_launches_deferred']}. Not eligible: {d['not_eligible_launches']} "
        "(listed in `o3_fixtures.json`, `not_eligible`).",
        f"- Project launches (this repository's, on launch-manifest code objects; `PROJECT` in "
        f"`{TOOL}`): {d['project_launches']}.",
        f"- O3 fixtures: {d['o3_fixtures']} ({d['o3_fixtures_recorded']} recorded: "
        f"{d['o3_fixtures_by_determinism']['deterministic']} deterministic, "
        f"{d['o3_fixtures_by_determinism']['relational']} relational).",
        "",
        "| O3 fixture | status | determinism | expected | requires |",
        "|---|---|---|---|---|",
    ]
    for e in fl["fixtures"]:
        if e["status"] == "deferred":
            lines.append(f"| `{e['id']}` | deferred | | | |")
            continue
        det = e["determinism"]["kind"]
        if det == "relational":
            det += f" to `{e['determinism']['reference']}`"
        exp = e["expected"]
        ex = f"{exp['waves_halted']} waves halted, `{exp['golden']}`"
        if "signal_after" in exp:
            ex += f", signal {exp['signal_after']}"
        req = ", ".join(e["requires"])
        role = " (serialization)" if e["role"] == "serialization" else ""
        lines.append(f"| `{e['id']}`{role} | recorded | {det} | {ex} | {req} |")
    lines.append("")
    lines.append("Deferred: " + DEFERRED_DBI + ".")
    lines += ["", "Every gfx950 fixture of `$RJ/tests/kernels` (all built in the pinned tree), with "
              "its status in the launch manifest:", "",
              "| gfx950 fixture | status | eligible launches | other launches | O3 fixtures recorded |",
              "|---|---|---|---|---|"]
    for r in fl["gfx950_fixtures"]:
        lines.append(f"| `{r['fixture']}` | {r['status']} | {r['eligible_launches']} | "
                     f"{r['other_launches']} | {len(r['o3_fixtures'])} |")
    kinds = {}
    for dent in fl["directory"]:
        k = dent["disposition"].split(":")[0].split(" (")[0]
        kinds[k] = kinds.get(k, 0) + 1
    lines += ["", f"The {d['kernels_dir_entries']} directory entries: "
              + ", ".join(f"{k} {v}" for k, v in sorted(kinds.items())) + "."]
    return "\n".join(lines)


def replace_section(text, name, body):
    b, e = f"<!-- {name}:begin -->", f"<!-- {name}:end -->"
    i, j = text.find(b), text.find(e)
    if i < 0 or j < 0:
        die(f"{DOC} has no {name} section markers")
    return text[: i + len(b)] + "\n" + body + "\n" + text[j:]


def cmd_fixtures(root, check):
    fl = build_fixture_list(root)
    text = json.dumps(fl, indent=1, sort_keys=True) + "\n"
    path = os.path.join(root, FIXTURES)
    doc_path = os.path.join(root, DOC)
    doc = replace_section(open(doc_path).read(), "fixtures", doc_section(fl))
    if check:
        bad = []
        if not os.path.exists(path) or open(path).read() != text:
            bad.append(f"{FIXTURES} does not regenerate identically")
        if open(doc_path).read() != doc:
            bad.append(f"{DOC} fixture section does not regenerate identically")
        for b in bad:
            print(f"o3.py: {b}", file=sys.stderr)
        return 1 if bad else 0
    with open(path, "w") as f:
        f.write(text)
    with open(doc_path, "w") as f:
        f.write(doc)
    d = fl["denominator"]
    print(f"wrote {FIXTURES}: {d['o3_fixtures']} O3 fixtures ({d['o3_fixtures_recorded']} recorded) "
          f"from {d['eligible_launches']} eligible of {d['launch_sites']} launch sites")
    return 0


# ---- identity -----------------------------------------------------------------------------

def recorder_sources_digest(root):
    src = os.path.join(root, RECORDER_SRC)
    names = sorted(n for n in os.listdir(src) if n.endswith((".cpp", ".h")))
    lines = "".join(f"{n} {sha256_file(os.path.join(src, n))}\n" for n in names)
    return sha256_bytes(lines.encode())


def rocjitsu_build_id(rjb):
    """Same digest as build_recorder.py: the linked rocjitsu inputs (no gtest/gmock)."""
    _rule, objects, variables = bh.link_statement(rjb)
    libs = bh.shlex.split(variables.get("LINK_LIBRARIES", ""))
    inputs = sorted((x, sha256_file(os.path.join(rjb, x)))
                    for x in objects + [l for l in libs if not l.startswith("-")]
                    if not os.path.basename(x).startswith(("libgtest", "libgmock")))
    return sha256_bytes("".join(f"{p} {h}\n" for p, h in inputs).encode())


def compiler_version(rjb):
    compiler, _flags = bh.compile_flags(rjb)
    return subprocess.run([compiler, "--version"], capture_output=True, text=True,
                          check=True).stdout.splitlines()[0]


def load_build(root, required):
    path = os.path.join(build_dir(), "bin", "build.json")
    if not os.path.exists(path):
        if required:
            die(f"no recorder build at {build_dir()}: run oracle/kernel/build.sh")
        return None
    b = json.load(open(path))
    if b["recorder_sources_sha256"] != recorder_sources_digest(root):
        if required:
            die(f"stale recorder build at {build_dir()} (sources changed): run oracle/kernel/build.sh")
        return None
    if required and sha256_file(os.path.join(build_dir(), "bin", "kernelrec")) != b["recorder_binary_sha256"]:
        die(f"recorder binary at {build_dir()} does not match its build.json: rebuild")
    return b


def corpus_identity(root, build=None):
    rjb, rj = rjb_dir(), rj_dir()
    src = recorder_sources_digest(root)
    build_id = build["rocjitsu_build_id"] if build else rocjitsu_build_id(rjb)
    keeper = os.path.join(rjb, "tools", "rocjitsu-memory")
    ident = {
        "schema": SCHEMA_MANIFEST,
        "fixtures_sha256": sha256_file(os.path.join(root, FIXTURES)),
        "tool_sha256": sha256_file(os.path.join(root, TOOL)),
        "recorder_sources_sha256": src,
        "rocjitsu_build_id": build_id,
        "memory_keeper_sha256": sha256_file(keeper),
        "config_sha256": sha256_file(os.path.join(rj, CONFIG)),
        "toolchain": {"compiler": build["compiler_version"] if build else compiler_version(rjb)},
        "target": TARGET,
    }
    return ident, sha256_bytes(canonical(ident).encode())[:32]


def comparator_digest(root):
    return sha256_file(os.path.join(root, COMPARATOR))


def results_identity(corpus_id, comparator_sha, recordings):
    return sha256_bytes(canonical({"corpus": corpus_id, "comparator": comparator_sha,
                                   "recordings": [[r["path"], r["sha256"]] for r in recordings]})
                        .encode())[:32]


# ---- recording ----------------------------------------------------------------------------

FLAG = {"driver": "--driver", "kernel": "--kernel", "load": "--load", "inputs": "--inputs",
        "n": "--n", "grid": "--grid", "block": "--block", "total_wgs": "--total-wgs",
        "engine_threads": "--engine-threads", "dispatch_threads": "--dispatch-threads",
        "host_threads": "--host-threads", "acquire": "--acquire", "release": "--release",
        "signal": "--signal", "signal_kind": "--signal-kind", "cpu_limit": "--cpu-limit"}


def recorder_argv(exe, e, corpus_id, out, trace):
    rec = e["recorder"]
    rj, rjb = rj_dir(), rjb_dir()
    argv = [exe, "--fixture", e["id"], "--corpus", corpus_id,
            "--artifact", os.path.join(rjb, rec["artifact"]), "--artifact-label",
            "$RJB/" + rec["artifact"], "--config", os.path.join(rj, CONFIG), "--config-label",
            "$RJ/" + CONFIG, "--out", out]
    for k, flag in FLAG.items():
        if k in rec:
            argv += [flag, str(rec[k])]
    if rec.get("partition_by_xcd"):
        argv.append("--partition-by-xcd")
    if trace and rec.get("trace"):
        argv.append("--trace")
    return argv


def run_recorder(root, fixtures, out_dir, corpus_id, trace, jobs):
    exe = os.path.join(build_dir(), "bin", "kernelrec")

    def one(e):
        out = os.path.join(out_dir, file_name(e["id"]))
        argv = recorder_argv(exe, e, corpus_id, out, trace)
        p = subprocess.run(argv, capture_output=True, text=True, cwd=out_dir)
        return e["id"], p.returncode, p.stderr[-2000:]

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(one, fixtures))
    bad = [(i, rc, err) for i, rc, err in results if rc != 0]
    for i, rc, err in bad:
        print(f"o3.py: recorder failed for {i} (exit {rc}):\n{err}", file=sys.stderr)
    return not bad


def recorded_fixtures(root, only=None):
    fl = json.load(open(os.path.join(root, FIXTURES)))
    fs = [e for e in fl["fixtures"] if e["status"] == "recorded"]
    if only:
        fs = [e for e in fs if e["id"] in only]
    return fl, fs


def summary_of(rec):
    o = rec["outcome"]
    return {"waves": len(rec["waves"]), "engine": o["engine"], "waves_halted": o["waves_halted"],
            "signal_after": o["signal_after"]}


def cmd_record(root, out, only, trace, jobs):
    build = load_build(root, True)
    _fl, fs = recorded_fixtures(root, only)
    ident, corpus_id = corpus_identity(root, build)
    commit = out is None
    work = tempfile.mkdtemp(prefix="o3-rec-") if commit else os.path.abspath(out)
    os.makedirs(work, exist_ok=True)
    try:
        if not run_recorder(root, fs, work, corpus_id, trace, jobs):
            return 1
        if not commit:
            print(f"recorded {len(fs)} fixtures into {work}")
            return 0
        rdir = os.path.join(root, RECORDINGS)
        os.makedirs(rdir, exist_ok=True)
        for n in os.listdir(rdir):
            if n.endswith(".json.gz"):
                os.remove(os.path.join(rdir, n))
        recs = []
        for e in fs:
            data = open(os.path.join(work, file_name(e["id"])), "rb").read()
            gz = gzip_bytes(data)
            with open(os.path.join(rdir, e["file"]), "wb") as f:
                f.write(gz)
            rec = json.loads(data)
            recs.append({"fixture": e["id"], "path": e["file"], "sha256": sha256_bytes(gz),
                         "json_sha256": sha256_bytes(data), "bytes": len(data),
                         "summary": summary_of(rec)})
        comp = comparator_digest(root)
        man = {"schema": SCHEMA_MANIFEST, "identity": ident, "corpus_identity": corpus_id,
               "comparator": {"path": COMPARATOR, "sha256": comp},
               "results_identity": results_identity(corpus_id, comp, recs),
               "recordings": recs,
               "build": {k: build[k] for k in ("rocjitsu_build_id", "compiler_version",
                                               "recorder_sources_sha256")}}
        write_json(os.path.join(root, MANIFEST), man)
        print(f"wrote {len(recs)} recordings to {RECORDINGS} and {MANIFEST} "
              f"(corpus {corpus_id})")
        return 0
    finally:
        if commit:
            shutil.rmtree(work, ignore_errors=True)


# ---- checks -------------------------------------------------------------------------------

def f32(b, i):
    return struct.unpack_from("<f", b, 4 * i)[0]


def u32(b, i):
    return struct.unpack_from("<I", b, 4 * i)[0]


def region(rec, name, final):
    init = next(m for m in rec["launch"]["memory"] if m["name"] == name)
    if not final:
        return bytes.fromhex(init["bytes"])
    m = next((m for m in rec["memory"] if m["name"] == name), None)
    if m is None:
        return None
    return bytes.fromhex(init["bytes"]) if m.get("unchanged") else bytes.fromhex(m["bytes"])


def golden(kind, rec, fixture):
    """The upstream check of the launch, on the recorded memory. Returns a list of problems."""
    r = fixture["recorder"]
    if kind in ("vector_add", "vector_add_stale"):
        n = r["n"]
        a, b, c = region(rec, "A", False), region(rec, "B", False), region(rec, "C", True)
        bad = 0
        for i in range(n):
            exp = struct.unpack("<f", struct.pack("<f", f32(a, i) + f32(b, i)))[0]
            if not abs(f32(c, i) - exp) <= 1e-6:
                bad += 1
        if kind == "vector_add":
            return [f"{bad} of {n} C elements differ from A + B"] if bad else []
        return [] if bad > 0 else ["no C element differs from A + B (stale inputs expected)"]
    if kind in ("matmul", "matmul_guard"):
        n = r["n"]
        a, b, c = region(rec, "A", False), region(rec, "B", False), region(rec, "C", True)
        A = [f32(a, i) for i in range(n * n)]
        B = [f32(b, i) for i in range(n * n)]
        bad = 0
        for i in range(n):
            for j in range(n):
                ref = math.fsum(A[i * n + k] * B[k * n + j] for k in range(n))
                got = f32(c, i * n + j)
                if not abs(got - ref) <= 1e-3 * abs(ref) + 1e-6:
                    bad += 1
        probs = [f"{bad} of {n * n} C elements outside the matmul tolerance"] if bad else []
        if kind == "matmul_guard":
            guard = [u32(c, n * n + g) for g in range(64)]
            if any(g != 0xA5A5A5A5 for g in guard):
                probs.append("C guard words overwritten")
        return probs
    if kind == "virtual_lds":
        # virtual_lds_smoke.hip: each work item stores a low and a high uint4 in LDS, then reads
        # the low one of work item (tid + 1) & 255 and the high one of (tid + 17) & 255 of its
        # workgroup.
        m = 0xFFFFFFFF
        block = r["block"]
        inp, out = region(rec, "input", False), region(rec, "output", True)

        def low(g, t):
            s = u32(inp, g)
            return (s ^ 0x10203040, (s + 0x31415927) & m, s ^ ((t * 0x01010101) & m), (s + g) & m)

        def high(g, t):
            s = u32(inp, g)
            return (s ^ 0xA5A50000, (s + 0x27182818) & m, s ^ ((g * 0x00010001) & m), s ^ m)

        bad = 0
        for g in range(r["grid"]):
            wg, t = divmod(g, block)
            tl, th = (t + 1) & (block - 1), (t + 17) & (block - 1)
            lo, hi = low(wg * block + tl, tl), high(wg * block + th, th)
            exp = (lo[0] ^ hi[3], (lo[1] + hi[2]) & m, lo[2] ^ hi[1], (lo[3] + hi[0]) & m)
            if tuple(u32(out, 4 * g + k) for k in range(4)) != exp:
                bad += 1
        return [f"{bad} of {r['grid']} work items wrote the wrong words"] if bad else []
    if kind == "scratch_probe":
        c = region(rec, "out", True)
        bad = sum(1 for g in range(r["grid"]) if u32(c, g) != 4096 * g + 2016)
        return [f"{bad} of {r['grid']} work items read back the wrong private data"] if bad else []
    return [f"unknown golden check {kind}"]


def check_recording(rec, e, corpus_id):
    bad = []
    if rec.get("schema") != SCHEMA_RECORDING or rec.get("v") != 1:
        bad.append("not an o3 recording v1")
    if rec.get("fixture") != e["id"]:
        bad.append(f"fixture {rec.get('fixture')} != {e['id']}")
    if corpus_id is not None and rec.get("corpus") != corpus_id:
        bad.append(f"corpus identity {rec.get('corpus')} != {corpus_id}")
    exp = e["expected"]
    o = rec["outcome"]
    for k, v in exp.items():
        if k == "golden":
            continue
        if o.get(k) != v:
            bad.append(f"outcome {k} = {o.get(k)}, expected {v}")
    if len(rec["waves"]) != exp["waves_halted"] + exp["waves_cancelled"]:
        bad.append(f"{len(rec['waves'])} wave records")
    obs = e["observation_points"]
    if [m["name"] for m in rec["memory"]] != obs["memory"]:
        bad.append(f"observed regions {[m['name'] for m in rec['memory']]} != {obs['memory']}")
    if (rec["launch"]["signal"] is not None) != obs["signal"]:
        bad.append("completion signal presence differs from the fixture")
    keys = [(w["key"]["dispatch"], w["key"]["wg"], w["key"]["wave"]) for w in rec["waves"]]
    if len(set(keys)) != len(keys):
        bad.append("duplicate wave keys")
    if rec.get("trace"):
        hit = sorted(m for m in rec["trace"]["mnemonics"] if m.startswith(NONDET_MNEMONICS))
        if hit:
            bad.append(f"clock or placement-dependent instructions executed without a trace: {hit}")
        if sum(w["insts"] for w in rec["waves"]) != rec["trace"]["instructions"]:
            bad.append("per-wave instruction counts do not add up to the trace total")
    elif e["recorder"].get("trace"):
        bad.append("recorded without the instruction trace the fixture asks for")
    bad += golden(exp["golden"], rec, e)
    return bad


def load_recording(path):
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rb") as f:
        data = f.read()
    return data, json.loads(data)


def cmd_check(root, records, manifest_only):
    bad = []
    mpath = os.path.join(root, MANIFEST)
    if not os.path.exists(mpath):
        die(f"missing {MANIFEST}")
    m = json.load(open(mpath))
    ident, corpus_id = corpus_identity(root, load_build(root, False))
    old = m.get("identity", {})
    for key in sorted(set(ident) | set(old)):
        if canonical(ident.get(key)) != canonical(old.get(key)):
            bad.append(f"identity changed: {key}")
    if m.get("corpus_identity") != corpus_id and not bad:
        bad.append("corpus_identity does not match its identity fields")
    comp = comparator_digest(root)
    if m.get("comparator", {}).get("sha256") != comp:
        bad.append("comparator options changed since the manifest (results identity is stale)")
    if m.get("results_identity") != results_identity(m.get("corpus_identity"), comp,
                                                     m.get("recordings", [])):
        bad.append("results_identity does not match the comparator and recording list")
    _fl, fs = recorded_fixtures(root)
    if [r["fixture"] for r in m["recordings"]] != [e["id"] for e in fs]:
        bad.append("the manifest's recordings are not the recorded fixtures of the fixture list")
    if not manifest_only:
        rdir = records or os.path.join(root, RECORDINGS)
        listed = {r["path"] for r in m["recordings"]}
        present = {n for n in os.listdir(rdir) if n.endswith(".json.gz")}
        for n in sorted(present - listed):
            bad.append(f"recording not in the manifest: {n}")
        byid = {e["id"]: e for e in fs}
        loaded = {}
        for r in m["recordings"]:
            p = os.path.join(rdir, r["path"])
            if not os.path.exists(p):
                bad.append(f"missing recording {r['path']}")
                continue
            if sha256_file(p) != r["sha256"]:
                bad.append(f"{r['path']}: sha256 differs from the manifest")
            data, rec = load_recording(p)
            if sha256_bytes(data) != r["json_sha256"]:
                bad.append(f"{r['path']}: content digest differs from the manifest")
            e = byid.get(r["fixture"])
            if e is None:
                continue
            loaded[e["id"]] = rec
            for b in check_recording(rec, e, m["corpus_identity"]):
                bad.append(f"{r['fixture']}: {b}")
            if summary_of(rec) != r["summary"]:
                bad.append(f"{r['fixture']}: summary differs from the manifest")
        bad += relational_problems(root, fs, loaded)
    for b in bad:
        print(f"o3.py: {b}", file=sys.stderr)
    if not bad:
        print(f"o3.py check: manifest identity current; "
              f"{0 if manifest_only else len(m['recordings'])} recordings match and pass their "
              "expected outcomes; relational fixtures equal their references")
    return 1 if bad else 0


LAUNCH_INPUTS = ("target", "driver", "code", "memory", "dispatches", "signal", "scratch", "prime")


def final_bytes(rec, region):
    if region.get("unchanged"):
        return next(m["bytes"] for m in rec["launch"]["memory"] if m["name"] == region["name"])
    return region["bytes"]


def compare_rules(rules, want, got):
    """Mismatches of `got` against `want` under one rule set of the comparator (the same rules
    as RjIsaTest/O3/Compare.lean: outcome members, waves by key and member, observed memory)."""
    bad = []
    for k in rules["outcome"]:
        if canonical(want["outcome"].get(k)) != canonical(got["outcome"].get(k)):
            bad.append(f"outcome {k}: {want['outcome'].get(k)} vs {got['outcome'].get(k)}")
    key = lambda w: (w["key"]["dispatch"], w["key"]["wg"], w["key"]["wave"])  # noqa: E731
    gw = {key(w): w for w in got["waves"]}
    ww = {key(w): w for w in want["waves"]}
    for k in sorted(set(ww) ^ set(gw)):
        bad.append(f"wave {k}: {'missing' if k in ww else 'unexpected'}")
    for k in sorted(set(ww) & set(gw)):
        for mbr in rules["wave"]:
            if canonical(ww[k].get(mbr)) != canonical(gw[k].get(mbr)):
                bad.append(f"wave {k}: {mbr} differs")
    gm = {r["name"]: r for r in got["memory"]}
    for r in want["memory"]:
        g = gm.get(r["name"])
        if g is None or final_bytes(want, r) != final_bytes(got, g):
            bad.append(f"memory {r['name']} differs")
    return bad


def relational_problems(root, fs, loaded):
    comp = json.load(open(os.path.join(root, COMPARATOR)))
    bad = []
    for e in fs:
        d = e["determinism"]
        if d["kind"] != "relational":
            continue
        rec, ref = loaded.get(e["id"]), loaded.get(d["reference"])
        if rec is None or ref is None:
            bad.append(f"{e['id']}: relational pair with {d['reference']} not loaded")
            continue
        for k in LAUNCH_INPUTS:
            if canonical(rec["launch"][k]) != canonical(ref["launch"][k]):
                bad.append(f"{e['id']}: launch {k} differs from {d['reference']}")
        for b in compare_rules(comp["relational"], ref, rec)[:10]:
            bad.append(f"{e['id']} vs {d['reference']}: {b}")
    return bad


def cmd_outcomes(root, records):
    """Every fixture recorded in DIR (a fresh run) passes its expected outcome, with the current
    corpus identity."""
    _fl, fs = recorded_fixtures(root)
    _ident, corpus_id = corpus_identity(root, load_build(root, False))
    bad = []
    for e in fs:
        p = os.path.join(records, file_name(e["id"]))
        p = p if os.path.exists(p) else p + ".gz"
        if not os.path.exists(p):
            bad.append(f"{e['id']}: not recorded in {records}")
            continue
        bad += [f"{e['id']}: {b}" for b in check_recording(load_recording(p)[1], e, corpus_id)]
    for b in bad:
        print(f"o3.py: {b}", file=sys.stderr)
    if not bad:
        print(f"o3.py outcomes: {len(fs)} recordings in {records} pass their expected outcomes")
    return 1 if bad else 0


def cmd_relational(root, records):
    _fl, fs = recorded_fixtures(root)
    loaded = {}
    for e in fs:
        p = os.path.join(records, file_name(e["id"]))
        p = p if os.path.exists(p) else p + ".gz"
        if os.path.exists(p):
            loaded[e["id"]] = load_recording(p)[1]
    bad = relational_problems(root, fs, loaded)
    for b in bad:
        print(f"o3.py: {b}", file=sys.stderr)
    if not bad:
        n = sum(1 for e in fs if e["determinism"]["kind"] == "relational")
        print(f"o3.py relational: {n} relational fixtures equal their references")
    return 1 if bad else 0


def strip_trace(rec):
    rec = dict(rec)
    rec["trace"] = None
    rec["waves"] = [dict(w, insts=0) for w in rec["waves"]]
    return rec


def cmd_same(root, a, b, ignore_trace):
    _fl, fs = recorded_fixtures(root)
    bad = []
    n = 0
    for e in fs:
        if e["determinism"]["kind"] != "deterministic":
            continue
        pa, pb = (os.path.join(d, file_name(e["id"])) for d in (a, b))
        pa = pa if os.path.exists(pa) else pa + ".gz"
        pb = pb if os.path.exists(pb) else pb + ".gz"
        if not (os.path.exists(pa) and os.path.exists(pb)):
            bad.append(f"{e['id']}: missing in one of the sets")
            continue
        _da, ra = load_recording(pa)
        _db, rb = load_recording(pb)
        if ignore_trace:
            ra, rb = strip_trace(ra), strip_trace(rb)
        n += 1
        if canonical(ra) != canonical(rb):
            diff = [k for k in sorted(set(ra) | set(rb)) if canonical(ra.get(k)) != canonical(rb.get(k))]
            bad.append(f"{e['id']}: recordings differ in {diff}")
    for x in bad:
        print(f"o3.py: {x}", file=sys.stderr)
    if not bad:
        print(f"o3.py same: {n} deterministic fixtures identical"
              + (" (trace ignored)" if ignore_trace else ""))
    return 1 if bad else 0


def cmd_check_results(root, path):
    m = json.load(open(os.path.join(root, MANIFEST)))
    r = json.load(open(path))
    current = results_identity(m.get("corpus_identity"), comparator_digest(root),
                               m.get("recordings", []))
    bad = []
    if m.get("results_identity") != current:
        bad.append("manifest results identity is stale (comparator options or recordings changed)")
    if r.get("results_identity") != current:
        bad.append(f"results identity {r.get('results_identity')} != current {current}")
    for b in bad:
        print(f"o3.py: {b}", file=sys.stderr)
    return 1 if bad else 0


def cmd_baseline_crosscheck(root):
    """The native_baseline O3 recording against oracle/baseline's frozen artifacts: every wave's
    live-outs and the C output bytes."""
    fid = "matmul_tiled@lean-rj-isa/native_baseline"
    _fl, fs = recorded_fixtures(root, [fid])
    _data, rec = load_recording(os.path.join(root, RECORDINGS, fs[0]["file"]))
    base = os.path.join(root, "oracle/baseline/gfx950/matmul_tiled")
    frozen = json.load(open(os.path.join(base, "waves_final.json")))
    if isinstance(frozen, dict):
        frozen = frozen.get("final_waves", frozen.get("waves"))
    bad = []
    load_base = int(rec["launch"]["code"]["load_base"], 16)
    byk = {(w["key"]["wg"], w["key"]["wave"]): w for w in rec["waves"]}
    if len(frozen) != len(byk):
        bad.append(f"{len(frozen)} frozen waves, {len(byk)} recorded")
    for fw in frozen:
        w = byk.get((fw["wg_id"], fw["wave_in_group"]))
        if w is None:
            bad.append(f"wave {fw['wg_id']}/{fw['wave_in_group']} not recorded")
            continue
        pairs = [("pc", int(fw["pc_offset"], 16), int(w["pc"], 16) - load_base)]
        for k in ("exec", "vcc", "m0", "status", "mode", "trapsts"):
            pairs.append((k, int(fw[k], 16), int(w[k], 16)))
        pairs.append(("sgpr", fw["sgprs"], w["sgpr"]))
        pairs.append(("ttmp", fw["ttmps"], w["ttmp"]))
        pairs.append(("vgpr", fw["vgprs"], w["vgpr"]))
        for k, x, y in pairs:
            if x != y:
                bad.append(f"wave {fw['wg_id']}/{fw['wave_in_group']}: {k} differs")
    out = open(os.path.join(base, "output_C.bin"), "rb").read()
    c = region(rec, "C", True)
    if c[: len(out)] != out:
        bad.append("C differs from output_C.bin")
    for b in bad:
        print(f"o3.py: {b}", file=sys.stderr)
    if not bad:
        print(f"o3.py baseline-crosscheck: {len(frozen)} waves and C equal oracle/baseline's frozen run")
    return 1 if bad else 0


def cmd_isatest_args(root, records):
    rdir = records or os.path.join(root, RECORDINGS)
    _fl, fs = recorded_fixtures(root)
    print(" ".join(os.path.join(rdir, e["file"][: -len(".gz")]) for e in fs))
    return 0


def root_of(a):
    return os.path.abspath(a.root)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", default=".")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("fixtures")
    p.add_argument("--check", action="store_true")
    p = sub.add_parser("record")
    p.add_argument("--out")
    p.add_argument("--only", nargs="*")
    p.add_argument("--no-trace", action="store_true")
    p.add_argument("--jobs", type=int, default=4)
    p = sub.add_parser("check")
    p.add_argument("--records")
    p.add_argument("--manifest-only", action="store_true")
    p = sub.add_parser("same")
    p.add_argument("a")
    p.add_argument("b")
    p.add_argument("--ignore-trace", action="store_true")
    p = sub.add_parser("relational")
    p.add_argument("records")
    p = sub.add_parser("check-results")
    p.add_argument("results")
    sub.add_parser("baseline-crosscheck")
    p = sub.add_parser("isatest-args")
    p.add_argument("--records")
    p = sub.add_parser("outcomes")
    p.add_argument("records")
    a = ap.parse_args()
    if a.cmd == "relational":
        return cmd_relational(root_of(a), os.path.abspath(a.records))
    if a.cmd == "outcomes":
        return cmd_outcomes(root_of(a), os.path.abspath(a.records))
    root = os.path.abspath(a.root)
    if a.cmd == "fixtures":
        return cmd_fixtures(root, a.check)
    if a.cmd == "record":
        return cmd_record(root, a.out, a.only, not a.no_trace, a.jobs)
    if a.cmd == "check":
        return cmd_check(root, a.records, a.manifest_only)
    if a.cmd == "same":
        return cmd_same(root, a.a, a.b, a.ignore_trace)
    if a.cmd == "check-results":
        return cmd_check_results(root, a.results)
    if a.cmd == "baseline-crosscheck":
        return cmd_baseline_crosscheck(root)
    if a.cmd == "isatest-args":
        return cmd_isatest_args(root, a.records)
    return 2


if __name__ == "__main__":
    sys.exit(main())
