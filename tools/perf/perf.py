#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Performance harness of the Lean execution backend (plan Phase 6, §5): tools/perf/README.md.

  perf.py profile --out DIR [--fixture ID ...]   native-only and lean-mode adapter profiles, and
                                                 request captures, of every fixture
  perf.py e2e --out DIR [--reps N]               end-to-end wall time, native vs lean mode,
                                                 alternating order, no tracing
  perf.py bench --out DIR                        Lean replay (rjisa_bench replay), the C ABI replay
                                                 (ffi_replay) and the v_add_f32_w64 microbenchmark
  perf.py report --out DIR                       write inventory/isa/cdna4/perf.json and
                                                 reports/perf.md from DIR
  perf.py check                                  reports/perf.md is the rendering of perf.json

Run on nod with RJ, RJB set (docs/units.md "Environment"). The patched rocjitsu build is
RJISA_FFI_BUILD (default ~/rjisa-builds/ffi-p6-perf), the library the worktree's
`lake build RjIsaFfi:shared` output.
"""
import argparse
import hashlib
import json
import os
import platform
import shutil
import statistics
import subprocess
import sys
import time

ROOT = os.path.realpath(os.path.join(os.path.dirname(__file__), "..", ".."))
PERF_JSON = "inventory/isa/cdna4/perf.json"
PERF_MD = "reports/perf.md"
SCHEMA = "lean-rj-isa/perf/v1"
WAVE = 64
TOP = 100
COLD = 100

# gfx950 kernel fixtures: the eligible tests/kernels launches of rocjitsu_tests
# (oracle/baseline/gfx950_launches.json, one engine thread each) and the project's FFI kernels.
FIXTURES = [
    {"id": "baseline_matmul_tiled", "kind": "harness", "kernel": "matmul_tiled",
     "object": "$RJB/kernels/matmul_tiled.o", "n": 12, "grid": 256, "block": 64,
     "source": "oracle/baseline (matmul_tiled n=12, 4 waves)"},
    {"id": "pilot_alu", "kind": "harness", "kernel": "pilot_alu",
     "object": "oracle/pilot/gfx950/pilot_alu/code_object.gfx950.elf", "n": 80, "grid": 192,
     "block": 64, "source": "oracle/pilot"},
    {"id": "mem_pair", "kind": "mem_pair", "source": "ffi/test/mem_pair.s"},
    {"id": "vector_add", "kind": "gtest", "filter": "VectorAddStressTest.AllCUsGoldenReference",
     "source": "$RJ/tests/kernels/vector_add.hip"},
    {"id": "matmul_tiled", "kind": "gtest", "filter": "MatmulStressTest.TiledAllCUs",
     "source": "$RJ/tests/kernels/matmul_tiled.hip"},
    {"id": "matmul_mfma", "kind": "gtest", "filter": "MatmulStressTest.MfmaAllCUs",
     "source": "$RJ/tests/kernels/matmul_mfma.hip"},
    {"id": "scratch_spill_probe", "kind": "gtest",
     "filter": "XcdFanoutKfdTest.FanoutRunsAPrivateMemoryKernelAcrossEveryXcd",
     "source": "$RJ/tests/kernels/scratch_spill_probe.hip"},
]
BY_ID = {f["id"]: f for f in FIXTURES}


def env_paths():
    rj = os.environ.get("RJ")
    rjb = os.environ.get("RJB")
    if not rj or not rjb:
        sys.exit("perf.py: set RJ and RJB (docs/units.md)")
    build = os.environ.get("RJISA_FFI_BUILD", os.path.expanduser("~/rjisa-builds/ffi-p6-perf"))
    lib = os.path.realpath(os.path.join(ROOT, ".lake/build/lib/liblean_x2drj_x2disa_RjIsaFfi.so"))
    libdir = subprocess.run(["lean", "--print-libdir"], capture_output=True, text=True,
                            check=True).stdout.strip()
    return {"rj": rj, "rjb": rjb, "build": build, "lib": lib,
            "leanshared": os.path.join(libdir, "libleanshared.so"),
            "cpu": os.environ.get("RJISA_PERF_CPU", "6")}


def expand(p, e):
    return p.replace("$RJB", e["rjb"]).replace("$RJ", e["rj"])


def harness_dir(out):
    return os.path.join(out, "harness")


def wire_versions():
    """The wire versions of ffi/include/rjisa_ffi.h (`RJISA_*_WIRE_VERSION`)."""
    vs = []
    with open(os.path.join(ROOT, "ffi/include/rjisa_ffi.h")) as f:
        for line in f:
            parts = line.split()
            if len(parts) >= 3 and parts[0] == "#define" and parts[1].endswith("_WIRE_VERSION"):
                vs.append(f"{parts[1]}={parts[2]}")
    return vs


def harness_key(src, e):
    """What a cached harness was built from: the wire versions, the patched build directory, and
    the hash of the harness source, the backend headers and runtime, and the build scripts. A
    harness whose key differs is rebuilt."""
    h = hashlib.sha256()
    for v in wire_versions() + [os.path.realpath(e["build"])]:
        h.update(v.encode() + b"\0")
    files = [src, "tools/ffi/build_ffi_harness.py", "tools/baseline/build_harness.py",
             "tools/ffi/mem_pair.py"]
    for d in ("ffi/include", "ffi/runtime"):
        files += sorted(os.path.join(d, n) for n in os.listdir(os.path.join(ROOT, d)))
    for p in files:
        h.update(p.encode() + b"\0")
        with open(os.path.join(ROOT, p), "rb") as f:
            h.update(hashlib.sha256(f.read()).digest())
    return h.hexdigest()


def cached(path, key):
    """`path` exists and was built under `key` (recorded in `path`.key)."""
    try:
        with open(path + ".key") as f:
            return os.path.exists(path) and f.read().strip() == key
    except OSError:
        return False


def build_harnesses(out, e):
    """The launch harnesses linked against the patched build (tools/ffi/build_ffi_harness.py),
    rebuilt when their key (`harness_key`) changed."""
    hd = harness_dir(out)
    for name, src in (("levelb", "oracle/baseline/harness/native_launch.cpp"),
                      ("mempair", "ffi/test/mem_pair_launch.cpp")):
        exe = os.path.join(hd, name, "native_launch")
        key = harness_key(src, e)
        if cached(exe, key):
            continue
        if os.path.exists(exe + ".key"):
            os.remove(exe + ".key")
        with open(os.path.join(out, f"{name}.build.log"), "w") as log:
            subprocess.run([sys.executable, "-I", "tools/ffi/build_ffi_harness.py", "--rjb",
                            e["build"], "--rj", e["rj"], "--source", src, "--out",
                            os.path.join(hd, name)], cwd=ROOT, check=True, stdout=log,
                           stderr=subprocess.STDOUT)
        with open(exe + ".key", "w") as f:
            f.write(key + "\n")
    co = os.path.join(hd, "mem_pair.co")
    key = harness_key("ffi/test/mem_pair.s", e)
    if not cached(co, key):
        sys.path.insert(0, os.path.join(ROOT, "tools", "ffi"))
        import mem_pair  # noqa: E402
        os.makedirs(hd, exist_ok=True)
        mem_pair.build_kernel(hd)
        with open(co + ".key", "w") as f:
            f.write(key + "\n")


def command(fx, out, e, rundir):
    """The command line of one fixture run (run directory `rundir`)."""
    hd = harness_dir(out)
    if fx["kind"] == "harness":
        return [os.path.join(hd, "levelb", "native_launch"), "--kernel-object",
                os.path.join(ROOT, expand(fx["object"], e)), "--kernel", fx["kernel"],
                "--config", os.path.join(e["rj"], "configs/gfx950_mi350x.json"), "--n",
                str(fx["n"]), "--grid", str(fx["grid"]), "--block", str(fx["block"]),
                "--cpu-limit", "baseline", "--observers", "off", "--out", rundir]
    if fx["kind"] == "mem_pair":
        return [os.path.join(hd, "mempair", "native_launch"), os.path.join(hd, "mem_pair.co"),
                os.path.join(e["rj"], "configs/gfx950_mi350x.json"), rundir]
    return [os.path.join(e["build"], "tests", "rocjitsu_tests"), "--gtest_filter=" + fx["filter"]]


def output_digest(fx, rundir, log):
    """A digest of the fixture's output: the harness output files, or the gtest verdict."""
    if fx["kind"] == "gtest":
        ok = "[  PASSED  ] 1 test." in log
        return "gtest:PASSED" if ok else "gtest:FAILED"
    if fx["kind"] == "mem_pair":
        pages = load(os.path.join(rundir, "mem_pair.json"))["pages"]
        return "pages:" + hashlib.sha256(json.dumps(pages, sort_keys=True).encode()).hexdigest()[:16]
    # The final memory image with the completion signal's timestamps masked
    # (tools/baseline/native_baseline.py, as check_ffi_launch.py compares it).
    sys.path.insert(0, os.path.join(ROOT, "tools", "baseline"))
    import native_baseline as nb  # noqa: E402
    sig = int(load(os.path.join(rundir, "launch.json"))["launch"]["signal"]["address"], 16)
    final, _ = nb.mask_timing(nb.read_image(os.path.join(rundir, "memory_final.bin")), sig)
    return "memory:" + hashlib.sha256(nb.serialize_image(final)).hexdigest()[:16]


def run(fx, out, e, label, env, timeout=7200):
    """Run one fixture pinned to one CPU; returns (seconds, digest, log path)."""
    rundir = os.path.join(out, "runs", fx["id"], label)
    shutil.rmtree(rundir, ignore_errors=True)
    os.makedirs(rundir)
    full = dict(os.environ)
    for k in ("RJ_EXECUTION_BACKEND", "RJISA_FFI_PROFILE", "RJISA_FFI_NATIVE_ONLY",
              "RJISA_FFI_CAPTURE", "RJISA_FFI_REPORT", "RJISA_SHADOW_LOG"):
        full.pop(k, None)
    full.update({"RJ_LEAN_BACKEND_LIB": e["lib"], "RJ_LEAN_SHARED_LIB": e["leanshared"]})
    full.update(env)
    cmd = ["taskset", "-c", e["cpu"]] + command(fx, out, e, rundir)
    logp = os.path.join(rundir, "log.txt")
    t0 = time.monotonic()
    with open(logp, "w") as log:
        r = subprocess.run(cmd, env=full, stdout=log, stderr=subprocess.STDOUT, timeout=timeout)
    dt = time.monotonic() - t0
    text = open(logp, errors="replace").read()
    if r.returncode != 0:
        sys.exit(f"perf.py: {fx['id']} {label} failed ({r.returncode}), see {logp}")
    return dt, output_digest(fx, rundir, text), logp


def cmd_profile(a):
    e = env_paths()
    os.makedirs(a.out, exist_ok=True)
    build_harnesses(a.out, e)
    capdir = os.path.join(a.out, "capture")
    os.makedirs(capdir, exist_ok=True)
    summary = {}
    for fid in a.fixture or [f["id"] for f in FIXTURES]:
        fx = BY_ID[fid]
        pdir = os.path.join(a.out, "profile", fid)
        os.makedirs(pdir, exist_ok=True)
        cap = os.path.join(capdir, fid + ".bin")
        if os.path.exists(cap):
            os.remove(cap)
        rows = {}
        for mode, env in (
                ("native", {"RJ_EXECUTION_BACKEND": "lean", "RJISA_FFI_NATIVE_ONLY": "1",
                            "RJISA_FFI_CAPTURE": cap,
                            "RJISA_FFI_CAPTURE_MAX": str(a.capture_max)}),
                ("lean", {"RJ_EXECUTION_BACKEND": "lean"})):
            env = dict(env)
            env["RJISA_FFI_PROFILE"] = os.path.join(pdir, mode + ".profile.json")
            env["RJISA_FFI_REPORT"] = os.path.join(pdir, mode + ".report.json")
            dt, dig, _ = run(fx, a.out, e, "profile-" + mode, env)
            rows[mode] = {"seconds": dt, "digest": dig}
            print(f"profile {fid} {mode}: {dt:.2f} s {dig}", flush=True)
        summary[fid] = rows
    with open(os.path.join(a.out, "profile", "runs.json"), "w") as f:
        json.dump(summary, f, indent=1)


def cmd_e2e(a):
    e = env_paths()
    os.makedirs(a.out, exist_ok=True)
    build_harnesses(a.out, e)
    res = {}
    for fid in a.fixture or [f["id"] for f in FIXTURES]:
        fx = BY_ID[fid]
        # Warm-up: one run of each mode (page cache, library load).
        run(fx, a.out, e, "warm-native", {"RJ_EXECUTION_BACKEND": "native"})
        run(fx, a.out, e, "warm-lean", {"RJ_EXECUTION_BACKEND": "lean"})
        times = {"native": [], "lean": []}
        digests = {"native": set(), "lean": set()}
        for i in range(a.reps):
            order = ("native", "lean") if i % 2 == 0 else ("lean", "native")
            for mode in order:
                env = {"RJ_EXECUTION_BACKEND": mode}
                if mode == "lean" and i == 0:
                    env["RJISA_FFI_REPORT"] = os.path.join(a.out, "runs", fid, "e2e-lean.report.json")
                dt, dig, _ = run(fx, a.out, e, f"e2e-{mode}-{i}", env)
                times[mode].append(dt)
                digests[mode].add(dig)
        res[fid] = {"reps": a.reps, "native_s": times["native"], "lean_s": times["lean"],
                    "native_digests": sorted(digests["native"]),
                    "lean_digests": sorted(digests["lean"])}
        rep = os.path.join(a.out, "runs", fid, "e2e-lean.report.json")
        if os.path.exists(rep):
            res[fid]["lean_report_totals"] = json.load(open(rep))["totals"]
        nm, lm = statistics.median(times["native"]), statistics.median(times["lean"])
        print(f"e2e {fid}: native {nm:.3f} s lean {lm:.3f} s ratio {lm / nm:.1f}x", flush=True)
    with open(os.path.join(a.out, "e2e.json"), "w") as f:
        json.dump(res, f, indent=1)


def cmd_bench(a):
    e = env_paths()
    capdir = os.path.join(a.out, "capture")
    merged = os.path.join(a.out, "capture.bin")
    with open(merged, "wb") as m:
        for f in FIXTURES:
            p = os.path.join(capdir, f["id"] + ".bin")
            if os.path.exists(p):
                m.write(open(p, "rb").read())
    bench = os.path.join(ROOT, ".lake/build/bin/rjisa_bench")
    pin = ["taskset", "-c", e["cpu"]]
    subprocess.run(pin + [bench, "replay", merged, os.path.join(a.out, "bench_replay.json"),
                          "--reps", str(a.reps), "--max-records", str(a.max_records)], check=True)
    subprocess.run(pin + [bench, "vadd", os.path.join(a.out, "bench_vadd.json"), "--reps",
                          str(a.vadd_reps)], check=True)
    exe = os.path.join(a.out, "ffi_replay")
    subprocess.run([os.environ.get("CXX", "g++-13"), "-std=c++20", "-O2",
                    "-I", os.path.join(ROOT, "ffi/include"), "-I", os.path.join(ROOT, "ffi/runtime"),
                    os.path.join(ROOT, "tools/perf/ffi_replay.cpp"),
                    os.path.join(ROOT, "ffi/runtime/rjisa_runtime.cpp"), "-ldl", "-pthread", "-o",
                    exe], check=True)
    env = dict(os.environ, RJ_LEAN_SHARED_LIB=e["leanshared"])
    subprocess.run(pin + [exe, e["lib"], merged, os.path.join(a.out, "bench_ffi.json"),
                          str(a.reps), str(a.max_records)], check=True, env=env)


# ---------------------------------------------------------------------------------------------
# Report

def load(p):
    with open(p) as f:
        return json.load(f)


def med(xs):
    return statistics.median(xs) if xs else None


def host_info():
    model = ""
    try:
        for line in open("/proc/cpuinfo"):
            if line.startswith("model name"):
                model = line.split(":", 1)[1].strip()
                break
    except OSError:
        pass
    return {"cpu_model": model, "kernel": platform.release(), "python": platform.python_version()}


def git_head():
    r = subprocess.run(["git", "-C", ROOT, "rev-parse", "--short", "HEAD"], capture_output=True,
                       text=True)
    return r.stdout.strip()


def cmd_report(a):
    out = a.out
    prof = {}
    for f in FIXTURES:
        pdir = os.path.join(out, "profile", f["id"])
        if not os.path.exists(os.path.join(pdir, "native.profile.json")):
            continue
        prof[f["id"]] = {m: load(os.path.join(pdir, m + ".profile.json")) for m in ("native", "lean")}
        prof[f["id"]]["lean_report"] = load(os.path.join(pdir, "lean.report.json"))
    runs = load(os.path.join(out, "profile", "runs.json"))
    replay = load(os.path.join(out, "bench_replay.json"))
    ffib = load(os.path.join(out, "bench_ffi.json"))
    vadd = load(os.path.join(out, "bench_vadd.json"))
    e2e = load(os.path.join(out, "e2e.json")) if os.path.exists(os.path.join(out, "e2e.json")) else {}

    # Per-class aggregation over fixtures.
    cls = {}

    def row(cid, name):
        return cls.setdefault(cid, {"class_id": cid, "class": name, "dynamic": 0,
                                    "native_calls": 0, "native_ns": 0, "lean_calls": 0,
                                    "gather_ns": 0, "call_ns": 0, "reply_ns": 0, "total_ns": 0,
                                    "fallback": 0, "fixtures": [], "covered": False})

    timer = {}
    for fid, p in prof.items():
        timer[fid] = p["native"]["timer_overhead_ns"]
        for r in p["native"]["per_class"]:
            x = row(r["class_id"], r["class"])
            x["dynamic"] += r["native_calls"]
            x["native_calls"] += r["native_calls"]
            x["native_ns"] += max(0, r["native_ns"] - r["native_calls"] * timer[fid])
            x["covered"] = x["covered"] or r["covered"]
            x["fixtures"].append(fid)
        for r in p["lean"]["per_class"]:
            x = row(r["class_id"], r["class"])
            for k in ("lean_calls", "gather_ns", "call_ns", "reply_ns", "total_ns"):
                x[k] += r[k]
        for r in p["lean_report"]["per_class"]:
            x = row(r["class_id"], r["class"])
            x["fallback"] += r["calls"] - r["served"]
    rp = {r["class_id"]: r for r in replay["per_class"]}
    fb = {r["class_id"]: r for r in ffib["per_class"]}
    forms = []
    for cid, x in sorted(cls.items()):
        n = x["native_calls"]
        native = x["native_ns"] / n if n else None
        lc = x["lean_calls"]
        lean = x["total_ns"] / lc if lc else None
        r = rp.get(cid, {})
        c = fb.get(cid, {})
        crossing = (c["call_ns"] - r["full_ns"]) if c and r else None
        forms.append({
            "class_id": cid, "class": x["class"], "covered": x["covered"],
            "dynamic": x["dynamic"], "fixtures": sorted(set(x["fixtures"])),
            "native_ns": round(native, 1) if native is not None else None,
            "lean_ns": round(lean, 1) if lean is not None else None,
            "ratio": round(lean / native, 1) if lean and native else None,
            "lean_ns_per_lane": round(lean / WAVE, 1) if lean else None,
            "native_ns_per_lane": round(native / WAVE, 2) if native else None,
            "gather_ns": round(x["gather_ns"] / lc, 1) if lc else None,
            "call_ns": round(x["call_ns"] / lc, 1) if lc else None,
            "reply_ns": round(x["reply_ns"] / lc, 1) if lc else None,
            "fallback_calls": x["fallback"],
            "replay": {k: r.get(k) for k in ("records", "full_ns", "full_ns_min", "full_ns_max",
                                              "parse_ns", "decode_ns", "execute_ns", "encode_ns",
                                              "lanes", "status", "reply_digest")} if r else None,
            "ffi_call_ns": c.get("call_ns") if c else None,
            "crossing_ns": crossing,
        })
    ranked = sorted(forms, key=lambda f: (-f["dynamic"], f["class_id"]))
    top = [f["class_id"] for f in ranked if f["dynamic"] > 0][:TOP]
    gate = []
    for f in ranked:
        if f["class_id"] not in top:
            continue
        if f["lean_ns"] is None or f["fallback_calls"] > 0:
            status = "fallback"
        else:
            status = "met" if f["ratio"] is not None and f["ratio"] <= 20 else "not met"
        gate.append({"class_id": f["class_id"], "class": f["class"], "status": status})
    # FFI crossing + gather/scatter per served call: the in-situ gather and reply times weighted by
    # dynamic count, plus the bare C ABI round trip. (`crossing_ns` per form, the C ABI replay
    # minus the Lean replay, is a difference of two separately measured medians and only
    # meaningful for the cheap classes.)
    bare = ffib.get("bare_call_ns")
    wg = wr = wtot = 0.0
    for f in forms:
        if f["gather_ns"] is None:
            continue
        wg += f["gather_ns"] * f["dynamic"]
        wr += f["reply_ns"] * f["dynamic"]
        wtot += f["dynamic"]
    gather_w = round(wg / wtot, 1) if wtot else None
    reply_w = round(wr / wtot, 1) if wtot else None
    marshal = round(gather_w + reply_w + bare, 1) if wtot and bare is not None else None
    cold = [g["class"] for g in gate if g["status"] == "met"
            and next(f for f in forms if f["class_id"] == g["class_id"])["dynamic"] < COLD]
    strict = next((r for r in vadd["rows"] if r["semantics"] == "strict"), None)
    fixtures = []
    for fx in FIXTURES:
        fid = fx["id"]
        ent = {"id": fid, "kind": fx["kind"], "source": fx["source"]}
        if fx["kind"] == "gtest":
            ent["gtest"] = fx["filter"]
        if fid in runs:
            ent["profile_runs"] = runs[fid]
        if fid in prof:
            t = prof[fid]["lean_report"]["totals"]
            ent["lean_mode_counts"] = {k: t[k] for k in ("calls", "served", "not_covered",
                                                         "model_gap", "effect_unsupported",
                                                         "guard")}
            ent["fallback"] = t["calls"] - t["served"]
            nfb = {}
            for r in prof[fid]["lean_report"]["per_class"]:
                if r["calls"] != r["served"]:
                    nfb[r["class"]] = r["calls"] - r["served"]
            ent["fallback_by_class"] = dict(sorted(nfb.items(), key=lambda kv: -kv[1]))
        if fid in e2e:
            x = e2e[fid]
            nm, lm = med(x["native_s"]), med(x["lean_s"])
            ent["e2e"] = {"reps": x["reps"], "native_s": x["native_s"], "lean_s": x["lean_s"],
                          "native_median_s": nm, "lean_median_s": lm,
                          "native_spread_s": [min(x["native_s"]), max(x["native_s"])],
                          "lean_spread_s": [min(x["lean_s"]), max(x["lean_s"])],
                          "ratio": round(lm / nm, 2),
                          "native_digests": x["native_digests"], "lean_digests": x["lean_digests"]}
        fixtures.append(ent)
    tot_n = sum(f["e2e"]["native_median_s"] for f in fixtures if "e2e" in f)
    tot_l = sum(f["e2e"]["lean_median_s"] for f in fixtures if "e2e" in f)
    e = {"cpu": os.environ.get("RJISA_PERF_CPU", "6")}
    doc = {
        "schema": SCHEMA,
        "generated_by": "tools/perf/perf.py report",
        "commit": git_head(),
        "methodology": {
            "target": "gfx950 (cdna4), wave64",
            "build": "rocjitsu e74d2436 Release (gcc-13, -O2 via CMAKE_BUILD_TYPE=Release) with "
                     "ffi/patches, libRjIsaFfi.so from `lake build RjIsaFfi:shared` (Lean 4.36.0)",
            "cpu_tier": "harness fixtures --cpu-limit baseline; rocjitsu_tests fixtures at the "
                        "detected tier (no CPU-limit hook in the gtests)",
            "threads": "1 engine thread; whole process pinned with taskset -c " + e["cpu"],
            "warmup": "e2e: one native and one lean run per fixture before timing; replay: every "
                      "record once",
            "order": "e2e runs alternate native/lean order per repetition",
            "native_timing": "adapter in lean mode with RJISA_FFI_NATIVE_ONLY=1 (every call "
                             "native), steady_clock around each native callback minus the "
                             "median timer pair overhead",
            "lean_timing": "adapter RJISA_FFI_PROFILE in lean mode: whole callback of served "
                           "calls (gather, C ABI call, reply parse/check/apply)",
            "replay": "requests captured in situ (the first N per class per fixture) replayed by "
                      "rjisa_bench (Lean stages) and ffi_replay (C ABI) on the pinned CPU: per "
                      "record the median of `reps` timed calls, per class the median over its "
                      "records",
            "e2e": "wall time process start to exit, no profiling or capture; every measured "
                   "time lies on a 50 ms grid (0.014 s + k x 0.05 s), so the sub-second "
                   "fixtures' ratios are coarse",
            "cold": f"a form with fewer than {COLD} dynamic calls has its native mean dominated "
                    "by first-call (cold cache) cost, so its ratio is not meaningful",
            "host": host_info(),
        },
        "targets": {
            "vadd_microbench_ns": {"value": strict["mirror_ns"] if strict else None,
                                   "typed_ns": strict["typed_ns"] if strict else None,
                                   "limit": 1500,
                                   "met": bool(strict and strict["mirror_ns"] <= 1500)},
            "ffi_crossing_gather_scatter_ns": {"value": marshal, "gather_ns": gather_w,
                                               "reply_ns": reply_w, "bare_crossing_ns": bare,
                                               "limit": 500,
                                               "met": marshal is not None and marshal <= 500},
            "top100_le_20x": {"forms": len(gate),
                              "met": sum(1 for g in gate if g["status"] == "met"),
                              "met_cold": cold,
                              "not_met": sum(1 for g in gate if g["status"] == "not met"),
                              "fallback": sum(1 for g in gate if g["status"] == "fallback")},
            "e2e_le_10x": {"native_total_s": tot_n, "lean_total_s": tot_l,
                           "ratio": round(tot_l / tot_n, 2) if tot_n else None,
                           "gate_applicable": all(f.get("fallback", 1) == 0 for f in fixtures),
                           "met": False},
        },
        "vadd": vadd,
        "distinct_dynamic_forms": sum(1 for f in forms if f["dynamic"] > 0),
        "top100": [g for g in gate],
        "fixtures": fixtures,
        "forms": forms,
    }
    t = doc["targets"]["e2e_le_10x"]
    t["met"] = bool(t["gate_applicable"] and t["ratio"] is not None and t["ratio"] <= 10)
    with open(os.path.join(ROOT, PERF_JSON), "w") as f:
        json.dump(doc, f, indent=1)
        f.write("\n")
    with open(os.path.join(ROOT, PERF_MD), "w") as f:
        f.write(render(doc))
    print(f"wrote {PERF_JSON} and {PERF_MD}")


def fmt(v, nd=1):
    if v is None:
        return "-"
    if isinstance(v, float):
        return f"{v:,.{nd}f}"
    return f"{v:,}"


def render(d):
    m = d["methodology"]
    t = d["targets"]
    L = []
    L.append("# Lean backend performance (gfx950)")
    L.append("")
    L.append(f"Generated by `tools/perf/perf.py report` from `{PERF_JSON}` (commit "
             f"`{d['commit']}`); do not edit. Plan §5 and Phase 6; method in "
             "`tools/perf/README.md`.")
    L.append("")
    L.append("## Targets")
    L.append("")
    L.append("| Target | Measured | Limit | Status |")
    L.append("|---|---|---|---|")
    v = t["vadd_microbench_ns"]
    L.append(f"| `v_add_f32_w64` microbenchmark (strict, mirror call) | {fmt(v['value'])} ns "
             f"(typed kernel {fmt(v['typed_ns'])} ns) | 1,500 ns | "
             f"{'met' if v['met'] else 'not met'} |")
    v = t["ffi_crossing_gather_scatter_ns"]
    L.append(f"| FFI crossing + slice gather/scatter, per served call (dynamic-weighted) | "
             f"{fmt(v['value'])} ns (gather {fmt(v['gather_ns'])} + reply {fmt(v['reply_ns'])} "
             f"+ bare C ABI round trip {fmt(v['bare_crossing_ns'])}) | 500 ns | "
             f"{'met' if v['met'] else 'not met'} |")
    v = t["top100_le_20x"]
    cold = f" ({len(v['met_cold'])} of them cold, under {COLD} calls)" if v["met_cold"] else ""
    L.append(f"| top-{TOP} dynamic forms ≤ 20× native ({v['forms']} distinct forms) | "
             f"{v['met']} met{cold}, {v['not_met']} not met, {v['fallback']} fall back | 20× | "
             f"{'met' if v['not_met'] == 0 and v['fallback'] == 0 and v['forms'] else 'not met'} |")
    v = t["e2e_le_10x"]
    gate = "met" if v["met"] else ("not met" if v["gate_applicable"] else
                                   "not claimed (fallback > 0)")
    L.append(f"| fixtures end to end, lean vs native | {fmt(v['ratio'], 2)}× "
             f"({fmt(v['lean_total_s'], 2)} s vs {fmt(v['native_total_s'], 2)} s) | 10× | {gate} |")
    L.append("")
    fb = [g for g in d["top100"] if g["status"] == "fallback"]
    if fb:
        L.append(f"Top forms not served in lean mode (native fallback, outside the 20× gate): "
                 + ", ".join(f"`{g['class']}`" for g in fb) + ".")
        L.append("")
    L.append("## Methodology")
    L.append("")
    for k in ("target", "build", "cpu_tier", "threads", "warmup", "order", "native_timing",
              "lean_timing", "replay", "e2e", "cold"):
        L.append(f"- **{k}**: {m[k]}")
    h = m["host"]
    L.append(f"- **host**: {h['cpu_model']}, Linux {h['kernel']}")
    L.append("")
    L.append("## Fixtures (end to end)")
    L.append("")
    L.append("| Fixture | Kind | Native median (spread) s | Lean median (spread) s | Ratio | "
             "Reps | Lean calls | Served | Fallback | Digest |")
    L.append("|---|---|---|---|---|---|---|---|---|---|")
    for f in d["fixtures"]:
        e = f.get("e2e")
        c = f.get("lean_mode_counts", {})
        if e:
            dig = "equal" if e["native_digests"] == e["lean_digests"] and \
                len(e["native_digests"]) == 1 else "DIFFER"
            L.append(f"| {f['id']} | {f['kind']} | {fmt(e['native_median_s'], 3)} "
                     f"({fmt(e['native_spread_s'][0], 3)}-{fmt(e['native_spread_s'][1], 3)}) | "
                     f"{fmt(e['lean_median_s'], 3)} ({fmt(e['lean_spread_s'][0], 3)}-"
                     f"{fmt(e['lean_spread_s'][1], 3)}) | {fmt(e['ratio'], 1)}× | {e['reps']} | "
                     f"{fmt(c.get('calls'))} | {fmt(c.get('served'))} | {fmt(f.get('fallback'))} | "
                     f"{dig}: `{e['lean_digests'][0] if e['lean_digests'] else '-'}` |")
        else:
            L.append(f"| {f['id']} | {f['kind']} | - | - | - | - | {fmt(c.get('calls'))} | "
                     f"{fmt(c.get('served'))} | {fmt(f.get('fallback'))} | - |")
    L.append("")
    L.append("Fallback calls per fixture (lean mode), by class:")
    L.append("")
    for f in d["fixtures"]:
        fb = f.get("fallback_by_class")
        if fb is None:
            continue
        txt = ", ".join(f"`{k}` {v:,}" for k, v in list(fb.items())[:12]) or "none"
        more = f" (+{len(fb) - 12} classes)" if len(fb) > 12 else ""
        L.append(f"- {f['id']}: {txt}{more}")
    L.append("")
    L.append(f"## Top-{TOP} dynamic forms")
    L.append("")
    L.append(f"{d['distinct_dynamic_forms']} distinct forms execute in the fixtures"
             + (f" (fewer than {TOP}: all are listed)." if d['distinct_dynamic_forms'] < TOP
                else "."))
    L.append("Times are per call; per lane is per call / 64. `gather`, `call` and `reply` split "
             "the in-situ Lean callback; the replay columns are the Lean stages on captured "
             "requests.")
    L.append("")
    L.append("| # | Class | Id | Dynamic | Native ns | Lean ns | Lean/native | Lean ns/lane | "
             "Gather | Call | Reply | Replay parse/decode/execute/encode | Status |")
    L.append("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    byid = {f["class_id"]: f for f in d["forms"]}
    for i, g in enumerate(d["top100"]):
        f = byid[g["class_id"]]
        r = f["replay"] or {}
        rs = "/".join(fmt(r.get(k)) for k in ("parse_ns", "decode_ns", "execute_ns", "encode_ns")) \
            if r else "-"
        L.append(f"| {i + 1} | `{f['class']}` | {f['class_id']} | {fmt(f['dynamic'])} | "
                 f"{fmt(f['native_ns'])} | {fmt(f['lean_ns'])} | "
                 f"{fmt(f['ratio'])}{'×' if f['ratio'] is not None else ''} | "
                 f"{fmt(f['lean_ns_per_lane'])} | {fmt(f['gather_ns'])} | {fmt(f['call_ns'])} | "
                 f"{fmt(f['reply_ns'])} | {rs} | {g['status']} |")
    L.append("")
    L.append("## v_add_f32_w64 microbenchmark")
    L.append("")
    L.append("| Semantics | Mirror call ns | Typed kernel ns | Reps |")
    L.append("|---|---|---|---|")
    for r in d["vadd"]["rows"]:
        L.append(f"| {r['semantics']} | {fmt(r['mirror_ns'])} | {fmt(r['typed_ns'])} | "
                 f"{fmt(r['reps'])} |")
    L.append("")
    return "\n".join(L) + "\n"


def cmd_check(a):
    p = os.path.join(ROOT, PERF_JSON)
    if not os.path.exists(p):
        print("perf: no perf.json, nothing to check")
        return
    d = load(p)
    want = render(d)
    have = open(os.path.join(ROOT, PERF_MD)).read()
    if want != have:
        sys.exit(f"perf: {PERF_MD} is not the rendering of {PERF_JSON} (run perf.py report)")
    if d.get("schema") != SCHEMA:
        sys.exit(f"perf: {PERF_JSON} schema {d.get('schema')}, expected {SCHEMA}")
    print(f"perf: {PERF_MD} matches {PERF_JSON} ({len(d['forms'])} forms, "
          f"{len(d['top100'])} top forms)")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("profile")
    p.add_argument("--out", required=True)
    p.add_argument("--fixture", action="append")
    p.add_argument("--capture-max", type=int, default=32)
    p = sub.add_parser("e2e")
    p.add_argument("--out", required=True)
    p.add_argument("--fixture", action="append")
    p.add_argument("--reps", type=int, default=3)
    p = sub.add_parser("bench")
    p.add_argument("--out", required=True)
    p.add_argument("--reps", type=int, default=20)
    p.add_argument("--max-records", type=int, default=32)
    p.add_argument("--vadd-reps", type=int, default=2000)
    p = sub.add_parser("report")
    p.add_argument("--out", required=True)
    sub.add_parser("check")
    a = ap.parse_args()
    {"profile": cmd_profile, "e2e": cmd_e2e, "bench": cmd_bench, "report": cmd_report,
     "check": cmd_check}[a.cmd](a)


if __name__ == "__main__":
    main()
