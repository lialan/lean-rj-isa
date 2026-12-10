#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""The cdna5 (gfx1250) shadow campaign (docs/campaign5.md): rocjitsu's gfx1250 suites in the native,
shadow and lean execution backends of the cdna5 adapter (ffi/rocjitsu/cdna5, wire version 5).

  campaign5.py prepare SUITE            plan the suite's units (OUT/SUITE/units.json)
  campaign5.py run SUITE --mode M       run them (shadow: every unit; native, lean: the units whose
                                        shadow run made a cdna5 callback); --shard I/N splits a
                                        mode's units, --only UNIT reruns some
  campaign5.py verdicts SUITE           per unit and mode: outcome, equality with native, counts
  campaign5.py summary [--gate]         inventory/isa/cdna5/campaign5.json from every suite's
                                        verdicts: counts, every unserved path classified by
                                        tools/ffi/campaign5_approved.json (class kinds from
                                        OUT/kinds.txt, tools/ffi/cdna5_kinds.lean), "done when"
  campaign5.py build-semantics          build the semantics suite's programs
  campaign5.py v6                       inventory/isa/cdna5/v6_shadow.json: the per-class shadow
                                        counters of the campaign's shadow reports (the schema of
                                        inventory/isa/cdna4/v6_shadow.json)

Suites: `gtest` (every gtest case of $RJ/tests/cdna5_*_test.cpp and gfx1251_*_test.cpp),
`simd` (every gtest case of $RJ/tests/simd_correctness), `fuzz` (rj_execution_fuzz
--emit-seeds --target gfx1250 replays), `semantics` (the gfx1250 semantic corpus programs of
rocjitsu-test-corpus through the rocjitsu CLI). Only the cdna5 decoders change backend
(RJ_EXECUTION_BACKEND_CDNA5); every other decoder of a process stays native.

Environment: RJ (pinned rocjitsu source), RJISA_CAMPAIGN5_OUT (default
~/rjisa-builds/p8-ffi5-campaign), RJISA_CAMPAIGN5_BUILD (patched build, default
~/rjisa-builds/p8-ffi5-rocjitsu), RJISA_CAMPAIGN5_LIB (libRjIsaFfi.so, default the checkout's),
RJISA_CAMPAIGN5_SEMANTICS (built semantic corpus, default ~/rjisa-builds/p8-ffi5-semantics),
RJISA_CAMPAIGN5_ROCM (the ROCm SDK the semantic corpus is built with and runs on, default the
TheRock rocm-sdk-devel 7.13 of ~/venv-torch7: the system ROCm 7.2.3 ROCr has no gfx1250 agent).
"""

import argparse
import glob
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HOME = os.path.expanduser("~")
RJ = os.environ.get("RJ", os.path.join(HOME, "rj-arith-upstream/rocm-systems/emulation/rocjitsu"))
OUT = os.environ.get("RJISA_CAMPAIGN5_OUT", os.path.join(HOME, "rjisa-builds/p8-ffi5-campaign"))
BUILD = os.environ.get("RJISA_CAMPAIGN5_BUILD", os.path.join(HOME, "rjisa-builds/p8-ffi5-rocjitsu"))
LIB = os.environ.get("RJISA_CAMPAIGN5_LIB",
                     os.path.join(ROOT, ".lake/build/lib/liblean_x2drj_x2disa_RjIsaFfi.so"))
SEMANTICS = os.environ.get("RJISA_CAMPAIGN5_SEMANTICS",
                           os.path.join(HOME, "rjisa-builds/p8-ffi5-semantics"))
CORPUS = os.path.join(HOME, "rj-arith-upstream/rocjitsu-test-corpus")
ROCM = os.environ.get("RJISA_CAMPAIGN5_ROCM", os.path.join(
    HOME, "venv-torch7/lib/python3.12/site-packages/_rocm_sdk_devel"))
SUMMARY = os.path.join(ROOT, "inventory/isa/cdna5/campaign5.json")
V6 = os.path.join(ROOT, "inventory/isa/cdna5/v6_shadow.json")
APPROVED = os.path.join(ROOT, "tools/ffi/campaign5_approved.json")
TABLE = os.path.join(ROOT, "ffi/rocjitsu/cdna5/cdna5_adapter_table.inc")
MODES = ("native", "shadow", "lean")
# Variables the campaign sets itself; inherited values would change what a run means.
OWN_PREFIXES = ("RJ_EXECUTION_BACKEND", "RJ_LEAN_", "RJISA_", "RJ_FORCE_SCALAR")
COUNTERS = ("calls", "guard", "not_covered", "model_gap", "batch_miss", "served",
            "effect_unsupported", "effect_memory", "served_allowance", "served_memory",
            "served_events", "served_dpp", "served_sdwa", "shadow_compared", "shadow_mismatched",
            "shadow_allowed", "shadow_allowed_words", "shadow_clock_allowed",
            "shadow_events_uncompared", "ub_lean", "shadow_ub_native", "shadow_ub_differ")


# ---------------------------------------------------------------------------------------------
# Runs

def safe(uid):
    return re.sub(r"[^A-Za-z0-9_.+@=-]", "_", uid.replace("/", "__"))


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def write_json(path, obj):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(obj, f, indent=1, sort_keys=True)
        f.write("\n")
    os.replace(tmp, path)


def read_json(path, default=None):
    try:
        with open(path) as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


def leanshared():
    libdir = subprocess.run([os.path.join(HOME, ".elan/bin/lean"), "--print-libdir"],
                            capture_output=True, text=True, check=True).stdout.strip()
    return os.path.join(libdir, "libleanshared.so")


def base_env():
    """The caller's environment without the campaign's own variables, at the baseline CPU tier
    (RJ_FORCE_SCALAR=1, as the cdna4 campaign: docs/campaign.md "CPU tier")."""
    env = {k: v for k, v in os.environ.items() if not k.startswith(OWN_PREFIXES)}
    env["RJ_FORCE_SCALAR"] = "1"
    return env


def mode_env(mode, run_dir, lib, shared):
    if mode == "native":
        return {"RJ_EXECUTION_BACKEND_CDNA5": "native"}
    return {"RJ_EXECUTION_BACKEND_CDNA5": mode, "RJ_LEAN_BACKEND_LIB": lib,
            "RJ_LEAN_SHARED_LIB": shared,
            "RJISA_FFI_REPORT_CDNA5": os.path.join(run_dir, "report.json"),
            "RJISA_SHADOW_LOG_CDNA5": os.path.join(run_dir, "shadow.log"),
            "RJISA_SHADOW_LOG_MAX": "16"}


def run_one(unit, mode, mode_dir, lib, shared):
    d = os.path.join(mode_dir, safe(unit["id"]))
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    env = base_env()
    env.update({k: v.replace("{out}", d) for k, v in unit.get("env", {}).items()})
    env.update(mode_env(mode, d, lib, shared))
    argv = [a.replace("{out}", d) for a in unit["argv"]]
    t0 = time.monotonic()
    timed_out = False
    with open(os.path.join(d, "log"), "wb") as log:
        p = subprocess.Popen(argv, cwd=unit.get("cwd") or d, env=env, stdout=log,
                             stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                             start_new_session=True)
        try:
            rc = p.wait(timeout=unit["timeout"])
        except subprocess.TimeoutExpired:
            timed_out = True
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            rc = p.wait()
    res = {"unit": unit["id"], "mode": mode, "dir": os.path.basename(d), "argv": argv, "exit": rc,
           "seconds": round(time.monotonic() - t0, 3), "timed_out": timed_out,
           "timeout": unit["timeout"],
           "env": {k: env[k] for k in sorted(env) if k.startswith(("RJ_", "RJISA_"))}}
    write_json(os.path.join(d, "result.json"), res)
    return res


def log_text(run_dir):
    try:
        with open(os.path.join(run_dir, "log"), errors="replace") as f:
            return f.read()
    except OSError:
        return ""


def report_of(run_dir):
    return read_json(os.path.join(run_dir, "report.json"))


# ---------------------------------------------------------------------------------------------
# Suites

TEST_RE = re.compile(r"\b(?:TEST|TEST_F|TEST_P|TYPED_TEST|TYPED_TEST_P)\(\s*(\w+)\s*,\s*(\w+)\s*\)")


def gtest_list(exe):
    out = subprocess.run([exe, "--gtest_list_tests"], capture_output=True, text=True,
                         env=base_env(), check=True).stdout
    cases, suite = [], None
    for line in out.splitlines():
        if not line.strip() or line.startswith("Running main() from "):
            continue
        if not line.startswith(" "):
            suite = line.split("#")[0].strip().rstrip(".")
            continue
        cases.append((suite, line.split("#")[0].strip()))
    return cases


def gtest_units(files, timeout):
    """The gtest cases of rocjitsu_tests defined in `files`: (suite, test) pairs of their TEST
    macros against the binary's list (a parameterized suite `Inst/Suite`, a typed one `Suite/0`,
    a parameterized test `Test/N`)."""
    pairs = {}
    for path in files:
        with open(path, errors="replace") as f:
            for m in TEST_RE.finditer(f.read()):
                pairs.setdefault((m.group(1), m.group(2)), os.path.basename(path))
    exe = os.path.join(BUILD, "tests/rocjitsu_tests")
    units, seen = [], set()
    for suite, name in gtest_list(exe):
        parts = suite.split("/")
        base = name.split("/")[0]
        key = next(((s, base) for s in (parts[-1], parts[0]) if (s, base) in pairs), None)
        if key is None:
            continue
        seen.add(key)
        full = f"{suite}.{name}"
        units.append({"id": full, "argv": [exe, f"--gtest_filter={full}", "--gtest_color=no"],
                      "timeout": timeout, "meta": {"file": pairs[key]}})
    not_built = sorted(f"{s}.{n} ({f})" for (s, n), f in pairs.items() if (s, n) not in seen)
    return units, {"source_tests": len(pairs), "not_built": not_built, "binary": exe,
                   "binary_sha256": sha256_file(exe)}


def gtest_verdict(unit, run_dir):
    text = log_text(run_dir)
    res = read_json(os.path.join(run_dir, "result.json"), {})
    if res.get("timed_out"):
        return "timeout", {}
    if "[  SKIPPED ]" in text and "[  PASSED  ] 0 tests" in text:
        return "skipped", {}
    if res.get("exit") == 0 and "[  PASSED  ] 1 test" in text:
        return "pass", {}
    return "fail", {}


class Suite:
    name = ""
    timeout = 600

    @property
    def dir(self):
        return os.path.join(OUT, self.name)

    def units(self):
        j = read_json(os.path.join(self.dir, "units.json"))
        if j is None:
            sys.exit(f"campaign5: {self.name}: run `prepare {self.name}` first")
        return j["units"]

    def save(self, units, info):
        write_json(os.path.join(self.dir, "units.json"), {"suite": self.name, "units": units,
                                                           "info": info})
        print(f"campaign5: {self.name}: {len(units)} units")

    def verdict(self, unit, mode, run_dir, native_dir):
        return gtest_verdict(unit, run_dir)

    def equal_to_native(self, unit, run_dir, native_dir):
        return True, ""


class Gtest(Suite):
    name = "gtest"
    selection = ("every gtest case of rocjitsu_tests defined in $RJ/tests/cdna5_*_test.cpp and "
                 "$RJ/tests/gfx1251_*_test.cpp; a unit is a cdna5 unit when its shadow run makes "
                 "a cdna5 adapter callback (the native and lean modes run those)")

    def prepare(self):
        files = sorted(glob.glob(os.path.join(RJ, "tests/cdna5_*_test.cpp")) +
                       glob.glob(os.path.join(RJ, "tests/gfx1251_*_test.cpp")))
        units, info = gtest_units(files, self.timeout)
        info["files"] = [os.path.basename(f) for f in files]
        self.save(units, info)


class Simd(Suite):
    name = "simd"
    selection = ("every gtest case of rocjitsu_tests defined in $RJ/tests/simd_correctness/*.cpp "
                 "(each runs its gfx1250 shapes next to other targets'; only the cdna5 decoders "
                 "use the adapter); a unit is a cdna5 unit when its shadow run makes a cdna5 "
                 "adapter callback")
    EXCLUDED = {
        "SimdCoverage.DISABLED_InstructionTimings": (
            "upstream opt-in host-timing benchmark (simd_coverage_test.cpp:362-364): no "
            "correctness assertion; its decoded cases run in "
            "SimdCoverage.DecodedTargetPathsMatchScalar"),
    }

    def prepare(self):
        files = sorted(glob.glob(os.path.join(RJ, "tests/simd_correctness/*.cpp")))
        units, info = gtest_units(files, self.timeout)
        excluded = [{"test": u["id"], "reason": self.EXCLUDED[u["id"]]} for u in units
                    if u["id"] in self.EXCLUDED]
        units = [u for u in units if u["id"] not in self.EXCLUDED]
        info["excluded"] = excluded
        self.save(units, info)


class Fuzz(Suite):
    name = "fuzz"
    timeout = 300
    BASES = tuple(range(0, 16000, 1000))
    SUMMARY_KEYS = ("target", "executed", "waves_halted", "rounds", "budget_exhausted", "inputs",
                    "inputs_executed", "inputs_halted", "inputs_stopped", "arithmetic_semantics",
                    "arithmetic_cpu", "force_scalar")
    selection = ("the seed corpora of rj_execution_fuzz --emit-seeds --target gfx1250 (128 inputs "
                 "per base seed) for the base seeds 0, 1000, ..., 15000, each replayed with "
                 "--input --target gfx1250; the CPU selector of byte 1 (bits 7:6) rewritten to 1 "
                 "(RJ_CPU_BASELINE), as the cdna4 campaign")

    def exe(self):
        return os.path.join(BUILD, "fuzz/execution/rj_execution_fuzz")

    def prepare(self):
        bases = self.BASES
        if os.environ.get("RJISA_CAMPAIGN5_FUZZ_BASES"):
            bases = tuple(int(x) for x in os.environ["RJISA_CAMPAIGN5_FUZZ_BASES"].split(","))
        corpus, raw = os.path.join(self.dir, "corpus"), os.path.join(self.dir, "corpus-emitted")
        for d in (corpus, raw):
            shutil.rmtree(d, ignore_errors=True)
        os.makedirs(corpus)
        units = []
        for base in bases:
            d = os.path.join(raw, f"base{base}")
            subprocess.run([self.exe(), "--emit-seeds", d, "--seed", str(base), "--target",
                            "gfx1250"], check=True, env=base_env(), stdout=subprocess.DEVNULL)
            for n in sorted(os.listdir(d)):
                data = bytearray(open(os.path.join(d, n), "rb").read())
                if len(data) >= 2:
                    data[1] = (data[1] & 0x3F) | (1 << 6)
                uid = f"base{base}-{n[:-4]}"
                path = os.path.join(corpus, uid + ".bin")
                with open(path, "wb") as f:
                    f.write(bytes(data))
                units.append({"id": uid, "argv": [self.exe(), "--input", path, "--target",
                                                  "gfx1250"],
                              "timeout": self.timeout,
                              "meta": {"bytes": len(data), "sha256": sha256_file(path)}})
        self.save(units, {"binary": self.exe(), "binary_sha256": sha256_file(self.exe()),
                          "bases": list(bases)})

    @staticmethod
    def summary(run_dir):
        for line in reversed(log_text(run_dir).splitlines()):
            if line.startswith('{"target"'):
                try:
                    return json.loads(line)
                except ValueError:
                    return None
        return None

    def verdict(self, unit, mode, run_dir, native_dir):
        res = read_json(os.path.join(run_dir, "result.json"), {})
        if res.get("timed_out"):
            return "timeout", {}
        s = self.summary(run_dir)
        if res.get("exit") != 0 or s is None:
            return "fail", {}
        return "pass", {"issue_attempts": s.get("executed", 0)}

    def equal_to_native(self, unit, run_dir, native_dir):
        s, n = self.summary(run_dir), self.summary(native_dir)
        if s is None or n is None:
            return False, "no replay summary"
        diff = [k for k in self.SUMMARY_KEYS if s.get(k) != n.get(k)]
        return not diff, ", ".join(f"{k} {s.get(k)} vs {n.get(k)}" for k in diff)


class Semantics(Suite):
    name = "semantics"
    timeout = 1800
    selection = ("the programs of rocjitsu-test-corpus corpus/semantics/gfx1250 (its CMakeLists "
                 "SEMANTIC_TESTS) built for gfx1250 as its CMakeLists does, with the hipcc of the "
                 "TheRock ROCm SDK 7.13 (campaign5.py build-semantics), each run through the "
                 "rocjitsu CLI with $RJ/configs/gfx1250_mi455x.json on that SDK's HIP runtime and "
                 "ROCr (LD_LIBRARY_PATH; the system ROCm 7.2.3 ROCr enumerates no gfx1250 agent); "
                 "the program's own oracle decides (exit 0) and its CORPUS_RESULT records must "
                 "equal native")

    @property
    def hipcc(self):
        return os.path.join(ROCM, "bin/hipcc")

    def build(self, jobs):
        src = os.path.join(CORPUS, "corpus/semantics/gfx1250")
        with open(os.path.join(src, "CMakeLists.txt")) as f:
            m = re.search(r"set\(SEMANTIC_TESTS\s+(.*?)\)", f.read(), re.S)
        tests = m.group(1).split()
        bindir, logdir = os.path.join(SEMANTICS, "bin"), os.path.join(SEMANTICS, "logs")
        shutil.rmtree(SEMANTICS, ignore_errors=True)
        os.makedirs(bindir)
        os.makedirs(logdir)

        def one(t):
            argv = [self.hipcc, "-std=c++20", "-O2", "--offload-arch=gfx1250",
                    "-I" + os.path.join(src, "include"), os.path.join(src, "test_cases", t + ".hip"),
                    "-o", os.path.join(bindir, t)]
            with open(os.path.join(logdir, t + ".log"), "wb") as log:
                rc = subprocess.run(argv, stdout=log, stderr=subprocess.STDOUT).returncode
            return {"test": t, "exit": rc}

        with ThreadPoolExecutor(max_workers=max(1, min(jobs, 6))) as pool:
            rows = list(pool.map(one, tests))
        version = subprocess.run([self.hipcc, "--version"], capture_output=True,
                                 text=True).stdout.splitlines()
        out = {"corpus": subprocess.run(["git", "-C", CORPUS, "rev-parse", "HEAD"],
                                        capture_output=True, text=True).stdout.strip(),
               "hipcc": self.hipcc.replace(HOME, "~"), "hipcc_version": version[:2],
               "flags": ["-std=c++20", "-O2", "--offload-arch=gfx1250"],
               "built": [r["test"] for r in rows if r["exit"] == 0],
               "failed": [r["test"] for r in rows if r["exit"] != 0]}
        write_json(os.path.join(SEMANTICS, "build.json"), out)
        print(f"campaign5: semantics: built {len(out['built'])}, failed {out['failed']}")

    def prepare(self):
        cli = os.path.join(BUILD, "tools/rocjitsu/rocjitsu")
        config = os.path.join(RJ, "configs/gfx1250_mi455x.json")
        bindir = os.path.join(SEMANTICS, "bin")
        built = read_json(os.path.join(SEMANTICS, "build.json"), {})
        units = []
        for exe in sorted(glob.glob(os.path.join(bindir, "*_test"))):
            name = os.path.basename(exe)
            units.append({"id": name, "argv": [cli, "--config", config, "--", exe],
                          "timeout": self.timeout,
                          "env": {"ROCJITSU_RUNTIME_DIR": "{out}",
                                  "LD_LIBRARY_PATH": os.path.join(ROCM, "lib")},
                          "meta": {"sha256": sha256_file(exe)}})
        self.save(units, {"cli": cli, "config": config, "rocm": ROCM.replace(HOME, "~"),
                          "build": built,
                          "not_built": built.get("failed", [])})

    def verdict(self, unit, mode, run_dir, native_dir):
        res = read_json(os.path.join(run_dir, "result.json"), {})
        if res.get("timed_out"):
            return "timeout", {}
        return ("pass" if res.get("exit") == 0 else "fail"), {}

    @staticmethod
    def results(run_dir):
        return [l for l in log_text(run_dir).splitlines() if "CORPUS_RESULT" in l]

    def equal_to_native(self, unit, run_dir, native_dir):
        a, b = self.results(run_dir), self.results(native_dir)
        return a == b, "" if a == b else f"{len(a)} CORPUS_RESULT lines vs {len(b)} native, differing"


SUITES = {s.name: s for s in (Gtest(), Simd(), Fuzz(), Semantics())}


# ---------------------------------------------------------------------------------------------
# Commands

def selected(suite, mode):
    units = suite.units()
    if mode == "shadow":
        return units
    shadow = read_json(os.path.join(suite.dir, "shadow", "runs.json"))
    if shadow is None:
        sys.exit(f"campaign5: {suite.name}: run the shadow mode first")
    keep = set()
    for r in shadow["runs"]:
        rep = report_of(os.path.join(suite.dir, "shadow", r["dir"]))
        if rep and rep["totals"]["calls"] > 0:
            keep.add(r["unit"])
    return [u for u in units if u["id"] in keep]


def cmd_run(args):
    suite = SUITES[args.suite]
    units = selected(suite, args.mode)
    if args.only:
        only = set(args.only)
        units = [u for u in units if u["id"] in only]
    if args.shard:
        i, n = (int(x) for x in args.shard.split("/"))
        units = units[i::n]
    lib = os.path.realpath(LIB)
    if args.mode != "native" and not os.path.exists(lib):
        sys.exit(f"campaign5: no library {lib}")
    shared = leanshared()
    mode_dir = os.path.join(suite.dir, args.mode)
    merge = bool(args.only or args.shard)
    if not merge:
        shutil.rmtree(mode_dir, ignore_errors=True)
    os.makedirs(mode_dir, exist_ok=True)
    done = [0]
    t0 = time.monotonic()

    def one(u):
        r = run_one(u, args.mode, mode_dir, lib, shared)
        done[0] += 1
        if done[0] % 100 == 0 or done[0] == len(units):
            print(f"campaign5: {suite.name}/{args.mode} {done[0]}/{len(units)} "
                  f"({time.monotonic() - t0:.0f} s)", flush=True)
        return r

    with ThreadPoolExecutor(max_workers=max(1, min(args.jobs, 6))) as pool:
        results = list(pool.map(one, units))
    # runs.json: every run directory of the mode (a shard or rerun merges into it).
    rows = {}
    for d in sorted(os.listdir(mode_dir)):
        r = read_json(os.path.join(mode_dir, d, "result.json"))
        if r:
            rows[r["unit"]] = r
    write_json(os.path.join(mode_dir, "runs.json"),
               {"mode": args.mode, "lib": lib, "lib_sha256": sha256_file(lib) if
                args.mode != "native" else None, "runs": list(rows.values())})
    bad = sum(1 for r in results if r["exit"] != 0)
    print(f"campaign5: {suite.name}/{args.mode}: {len(results)} runs, {bad} nonzero exits")


def add_counts(into, rep):
    for k in COUNTERS:
        into[k] = into.get(k, 0) + rep["totals"].get(k, 0)


def cmd_verdicts(args):
    suite = SUITES[args.suite]
    units = {u["id"]: u for u in suite.units()}
    runs = {m: {r["unit"]: r for r in (read_json(os.path.join(suite.dir, m, "runs.json"))
                                         or {"runs": []})["runs"]} for m in MODES}
    rows = []
    totals = {m: {} for m in ("shadow", "lean")}
    classes = {m: {} for m in ("shadow", "lean")}
    details = {}
    for uid, u in units.items():
        row = {"unit": uid}
        for m in MODES:
            r = runs[m].get(uid)
            if r is None:
                continue
            d = os.path.join(suite.dir, m, r["dir"])
            nd = os.path.join(suite.dir, "native", runs["native"][uid]["dir"]) \
                if uid in runs["native"] else None
            v, facts = suite.verdict(u, m, d, nd)
            row[m] = v
            row.update({f"{m}_{k}": x for k, x in facts.items()})
            if m != "native":
                rep = report_of(d)
                row[f"{m}_report"] = rep is not None
                if rep:
                    add_counts(totals[m], rep)
                    row[f"{m}_calls"] = rep["totals"]["calls"]
                    for c in rep["per_class"]:
                        t = classes[m].setdefault(c["class"], {k: 0 for k in COUNTERS})
                        for k in COUNTERS:
                            t[k] += c.get(k, 0)
                        for fd in c.get("fallback_details", []):
                            key = (m, c["class"], fd["kind"], fd["detail"])
                            details[key] = details.get(key, 0) + fd["calls"]
                    if m == "shadow" and rep["totals"]["shadow_mismatched"]:
                        row["shadow_log"] = os.path.relpath(os.path.join(d, "shadow.log"), OUT)
                if nd and m != "native" and row.get("native") == "pass" and v == "pass":
                    eq, why = suite.equal_to_native(u, d, nd)
                    if not eq:
                        row[f"{m}_differs"] = why
        rows.append(row)
    sel = [r for r in rows if r.get("shadow_calls", 0) > 0]
    agree = lambda m: sum(1 for r in sel if r.get(m) == r.get("native") and f"{m}_differs" not in r)
    out = {"suite": suite.name, "selection": suite.selection, "units": len(rows),
           "cdna5_units": len(sel),
           "outcomes": {m: {v: sum(1 for r in sel if r.get(m) == v)
                            for v in ("pass", "fail", "skipped", "timeout")} for m in MODES},
           "agree_with_native": {m: agree(m) for m in ("shadow", "lean")},
           "totals": totals, "classes": classes,
           "fallback_details": [{"mode": m, "class": c, "kind": k, "detail": dt, "calls": n}
                                for (m, c, k, dt), n in sorted(details.items())],
           "rows": rows}
    write_json(os.path.join(suite.dir, "verdicts.json"), out)
    lean = totals["lean"]
    share = lean.get("served", 0) / lean["calls"] if lean.get("calls") else 0
    print(f"campaign5: {suite.name}: {len(sel)} cdna5 units of {len(rows)}; shadow compared "
          f"{totals['shadow'].get('shadow_compared', 0)}, mismatched "
          f"{totals['shadow'].get('shadow_mismatched', 0)}; lean served "
          f"{lean.get('served', 0)}/{lean.get('calls', 0)} ({100 * share:.2f}%); outcomes "
          f"{out['outcomes']}; agree {out['agree_with_native']}")


def class_ids():
    ids = {}
    with open(TABLE) as f:
        for m in re.finditer(r"^RJISA_CDNA5_CLASS\((\d+), (\w+),", f.read(), re.M):
            ids[m.group(2)] = int(m.group(1))
    return ids


def git(*a):
    return subprocess.run(["git", "-C", ROOT, *a], capture_output=True, text=True).stdout.strip()


def class_kinds():
    """class name -> kind (tools/ffi/cdna5_kinds.lean, written to OUT/kinds.txt)."""
    path = os.path.join(OUT, "kinds.txt")
    if not os.path.exists(path):
        sys.exit(f"campaign5: no {path}: run `lake env lean tools/ffi/cdna5_kinds.lean > {path}`")
    kinds = {}
    with open(path) as f:
        for line in f:
            parts = line.split()
            if len(parts) == 3 and parts[0].isdigit():
                kinds[parts[1]] = parts[2]
    return kinds


def unserved_paths(classes, details):
    """The unserved paths of one suite and mode: (class, reason, detail) -> calls. Model gaps and
    unsupported effects split by the adapter's detail histogram; the calls beyond it (more than 16
    details of a class) form a path with detail ""."""
    paths = {}
    for cls, t in classes.items():
        for reason in ("not_covered", "guard"):
            if t.get(reason):
                paths[(cls, reason, "")] = t[reason]
        known = {"model_gap": 0, "effect_unsupported": 0}
        for (c, kind, detail), n in details.items():
            if c == cls:
                paths[(cls, kind, detail)] = paths.get((cls, kind, detail), 0) + n
                known["effect_unsupported" if kind == "effect_unsupported" else "model_gap"] += n
        for reason, n in known.items():
            if t.get(reason, 0) > n:
                paths[(cls, reason, "")] = t[reason] - n
    return paths


def classify(entries, kinds, cls, reason, detail):
    """The first entry of tools/ffi/campaign5_approved.json matching the path, else None."""
    for e in entries:
        named = "classes" in e or "kinds" in e
        if named and cls not in e.get("classes", ()) and kinds.get(cls) not in e.get("kinds", ()):
            continue
        if e["reason"] not in ("*", reason) and not (e["reason"] == "model_gap" and
                                                     reason == "batch_miss"):
            continue
        if "detail_regex" in e and not re.fullmatch(e["detail_regex"], detail):
            continue
        return e
    return None


def unclean_runs(suite, rows, native_failures):
    """The cdna5 units of a suite whose runs are not clean: a mode that does not pass, or a lean or
    shadow result that differs from native. A listed native failure is clean when all three modes
    fail and agree with native."""
    bad = []
    for r in rows:
        if r.get("shadow_calls", 0) == 0:
            continue
        verdicts = [r.get(m) for m in MODES]
        differs = "shadow_differs" in r or "lean_differs" in r
        if all(x == "pass" for x in verdicts) and not differs:
            continue
        if (suite, r["unit"]) in native_failures and all(x == "fail" for x in verdicts) \
                and not differs:
            continue
        bad.append({"suite": suite, "unit": r["unit"], "verdicts": dict(zip(MODES, verdicts)),
                    "differs": r.get("shadow_differs") or r.get("lean_differs")})
    return bad


def cmd_summary(args):
    approved = read_json(APPROVED, {"entries": []})
    entries = approved["entries"]
    native_failures = {(e["suite"], e["unit"]): e["why"]
                       for e in approved.get("native_failures", [])}
    kinds = class_kinds()
    suites, paths_out, unclean = {}, [], []
    for name, s in SUITES.items():
        v = read_json(os.path.join(s.dir, "verdicts.json"))
        if v is None:
            continue
        unclean += unclean_runs(name, v["rows"], native_failures)
        lean, shadow = v["totals"]["lean"], v["totals"]["shadow"]
        by_status = {}
        for mode in ("lean", "shadow"):
            details = {(d["class"], d["kind"], d["detail"]): d["calls"]
                       for d in v["fallback_details"] if d["mode"] == mode}
            for (cls, reason, detail), n in sorted(
                    unserved_paths(v["classes"][mode], details).items()):
                e = classify(entries, kinds, cls, reason, detail)
                status = e["status"] if e else "unclassified"
                by_status.setdefault(mode, {}).setdefault(status, 0)
                by_status[mode][status] += n
                paths_out.append({"suite": name, "mode": mode, "class": cls,
                                  "kind": kinds.get(cls), "reason": reason, "detail": detail,
                                  "calls": n, "status": status, "why": e["why"] if e else None})
        suites[name] = {
            "selection": v["selection"], "units": v["units"], "cdna5_units": v["cdna5_units"],
            "outcomes": v["outcomes"], "agree_with_native": v["agree_with_native"],
            "shadow": {"calls": shadow.get("calls", 0), "compared": shadow.get("shadow_compared", 0),
                       "mismatched": shadow.get("shadow_mismatched", 0),
                       "allowed": shadow.get("shadow_allowed", 0),
                       "allowed_words": shadow.get("shadow_allowed_words", 0),
                       "clock_allowed": shadow.get("shadow_clock_allowed", 0),
                       "ub_differ": shadow.get("shadow_ub_differ", 0)},
            "lean": {"calls": lean.get("calls", 0), "served": lean.get("served", 0),
                     "share": round(lean["served"] / lean["calls"], 6) if lean.get("calls") else None,
                     "served_allowance": lean.get("served_allowance", 0),
                     "served_events": lean.get("served_events", 0),
                     "served_dpp": lean.get("served_dpp", 0),
                     "fallbacks": {k: lean.get(k, 0) for k in ("not_covered", "model_gap",
                                                               "batch_miss", "effect_unsupported",
                                                               "guard")}},
            "unserved_calls_by_status": by_status,
            "mismatch_logs": sorted(r["shadow_log"] for r in v["rows"] if "shadow_log" in r),
            "differs": sorted(r["unit"] for r in v["rows"]
                              if "shadow_differs" in r or "lean_differs" in r),
            "native_failures": [
                {"unit": r["unit"], "why": native_failures[(name, r["unit"])]}
                for r in sorted(v["rows"], key=lambda r: r["unit"])
                if r.get("shadow_calls", 0) > 0 and r.get("native") == "fail"
                and (name, r["unit"]) in native_failures],
        }
    calls = sum(s["lean"]["calls"] for s in suites.values())
    served = sum(s["lean"]["served"] for s in suites.values())
    mism = sum(s["shadow"]["mismatched"] for s in suites.values())
    share = served / calls if calls else 0
    unclassified = [p for p in paths_out if p["status"] == "unclassified"]
    lib = os.path.realpath(LIB)
    out = {"schema": 2, "generated_by": "tools/ffi/campaign5.py summary",
           "identity": {"lean_rj_isa": git("rev-parse", "HEAD"), "build": BUILD.replace(HOME, "~"),
                        "library_sha256": sha256_file(lib) if os.path.exists(lib) else None,
                        "rocjitsu_test_corpus": subprocess.run(
                            ["git", "-C", CORPUS, "rev-parse", "--short", "HEAD"],
                            capture_output=True, text=True).stdout.strip()},
           "totals": {"lean_calls": calls, "lean_served": served,
                      "lean_share": round(share, 6) if calls else None,
                      "shadow_calls": sum(s["shadow"]["calls"] for s in suites.values()),
                      "shadow_compared": sum(s["shadow"]["compared"] for s in suites.values()),
                      "shadow_mismatched": mism},
           "done_when": {"shadow_zero_mismatch": mism == 0,
                         "lean_serves_99_percent": calls > 0 and share >= 0.99,
                         "every_unserved_path_classified": not unclassified,
                         "runs_clean_and_agree_with_native": not unclean},
           "unclean_runs": unclean,
           "suites": suites,
           "unserved_paths": paths_out}
    write_json(SUMMARY, out)
    print(f"campaign5: wrote {os.path.relpath(SUMMARY, ROOT)}: {out['totals']}; done when "
          f"{out['done_when']}; {len(unclassified)} unclassified paths")
    if args.gate and not all(out["done_when"].values()):
        sys.exit("campaign5: a \"done when\" item does not hold")


def cmd_v6(args):
    """The per-class shadow counters of every shadow report of the campaign (compared calls by
    path: `modifier:dpp` the served DPP16/DPP8 calls, `execute_impl` the rest; gfx12 has no
    SDWA), in the schema of inventory/isa/cdna4/v6_shadow.json."""
    ids = class_ids()
    classes, reports = {}, []
    for name, s in SUITES.items():
        runs = read_json(os.path.join(s.dir, "shadow", "runs.json"))
        if runs is None:
            continue
        h, n = hashlib.sha256(), 0
        for r in sorted(runs["runs"], key=lambda r: r["unit"]):
            p = os.path.join(s.dir, "shadow", r["dir"], "report.json")
            if not os.path.exists(p):
                continue
            with open(p, "rb") as f:
                raw = f.read()
            rep = json.loads(raw)
            if rep.get("arch") != "cdna5" or "shadow" not in rep.get("modes", []):
                continue
            h.update(hashlib.sha256(raw).digest())
            n += 1
            for row in rep["per_class"]:
                t = classes.setdefault(str(row["class_id"]), {
                    "reports": 0, "mismatched": 0,
                    "compared": {"execute_impl": 0, "modifier:dpp": 0, "modifier:sdwa": 0}})
                comp, dpp = row.get("shadow_compared", 0), row.get("served_dpp", 0)
                t["reports"] += 1
                t["mismatched"] += row.get("shadow_mismatched", 0)
                t["compared"]["execute_impl"] += comp - dpp
                t["compared"]["modifier:dpp"] += dpp
        if n:
            reports.append({"suite": name, "reports": n, "sha256_of_report_sha256s": h.hexdigest(),
                            "schema": "lean-rj-isa/lean-backend-report/v6"})
    head = {"schema": 1, "arch": "cdna5", "generated_by": "tools/ffi/campaign5.py v6",
            "runs_roots": [OUT.replace(HOME, "~")], "production": sorted(SUITES),
            "reports": reports}
    text = json.dumps(head, indent=1, sort_keys=True)
    rows = ",\n".join(f"  {json.dumps(k)}: {json.dumps(v, sort_keys=True)}"
                      for k, v in sorted(classes.items(), key=lambda kv: int(kv[0])))
    text = text[:-2] + ',\n "classes": {\n' + rows + "\n }\n}\n"
    json.loads(text)
    assert all(int(k) < len(ids) for k in classes)
    with open(V6, "w") as f:
        f.write(text)
    print(f"campaign5: wrote {os.path.relpath(V6, ROOT)}: {sum(r['reports'] for r in reports)} "
          f"reports, {len(classes)} classes")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("prepare")
    p.add_argument("suite", choices=sorted(SUITES))
    p = sub.add_parser("run")
    p.add_argument("suite", choices=sorted(SUITES))
    p.add_argument("--mode", choices=MODES, required=True)
    p.add_argument("--jobs", type=int, default=6)
    p.add_argument("--shard")
    p.add_argument("--only", nargs="*")
    p = sub.add_parser("verdicts")
    p.add_argument("suite", choices=sorted(SUITES))
    p = sub.add_parser("summary")
    p.add_argument("--gate", action="store_true", help="exit 1 unless every done-when item holds")
    sub.add_parser("v6")
    p = sub.add_parser("build-semantics")
    p.add_argument("--jobs", type=int, default=6)
    args = ap.parse_args()
    if args.cmd == "build-semantics":
        SUITES["semantics"].build(args.jobs)
    elif args.cmd == "prepare":
        SUITES[args.suite].prepare()
    elif args.cmd == "run":
        cmd_run(args)
    elif args.cmd == "verdicts":
        cmd_verdicts(args)
    elif args.cmd == "summary":
        cmd_summary(args)
    else:
        cmd_v6(args)


if __name__ == "__main__":
    main()
