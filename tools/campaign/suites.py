# SPDX-License-Identifier: MIT
"""The campaign suites (docs/campaign.md, "Suites").

Each suite turns one corpus of rocjitsu's own into units (`prepare`), chooses the units a mode
runs (`select`) and judges each run (`verdict`): its own pass criterion, and, in the lean and
shadow modes, its output against the native run of the same unit. `verdict` also returns the
unit's issue attempts where the harness counts them (see each suite's `counting`).
"""

import glob
import json
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile

import runner

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.realpath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "tools", "kernel"))
sys.path.insert(0, os.path.join(ROOT, "tools", "baseline"))


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def log_text(run_dir):
    try:
        with open(os.path.join(run_dir, "log"), "rb") as f:
            return f.read().decode("utf-8", "replace")
    except OSError:
        return ""


class Suite:
    name = ""
    title = ""
    selection = ""
    counting = ""
    output_check = ""
    timeout = 600
    # A suite with a time box: a run that exceeds `timeout` is listed as time-boxed (not
    # completed, no counts) instead of failing. Without one a time-out fails the run.
    time_box = False

    def __init__(self, ctx):
        self.ctx = ctx
        self.dir = os.path.join(ctx["out"], self.name)

    def units_path(self):
        return os.path.join(self.dir, "units.json")

    def load_units(self):
        j = runner.read_json(self.units_path())
        if j is None:
            raise SystemExit(f"campaign: {self.name} is not prepared ({self.units_path()})")
        return [runner.Unit.from_json(u) for u in j["units"]], j

    def save_units(self, units, info):
        info = dict(info)
        info.update({"suite": self.name, "units": [u.to_json() for u in units]})
        runner.write_json(self.units_path(), info)

    def select(self, units, mode):
        return units

    def report_required(self, mode):
        """Whether a lean/shadow run must leave an adapter report (the backend writes one when a
        cdna4 decoder selected it; a missing RJ_LEAN_BACKEND_LIB or a table mismatch aborts)."""
        return mode != "native"

    def verdict(self, unit, mode, run_dir, native_dir):
        """(problems, facts): problems empty when the run passes."""
        raise NotImplementedError


# ------------------------------------------------------------------------------------------------
# tests/simd_correctness

class Simd(Suite):
    name = "simd"
    title = "tests/simd_correctness"
    selection = ("every gtest case of rocjitsu_tests defined in $RJ/tests/simd_correctness/*.cpp "
                 "(TEST, TEST_F, TEST_P instances; the one upstream-disabled case is excluded with "
                 "its reason in units.json `excluded`); a case is a gfx950 case when its shadow run "
                 "makes at least one cdna4 execution callback (a case that never creates a cdna4 "
                 "decoder leaves no adapter report); the native and lean modes run the gfx950 cases")
    counting = ("not counted: the tests call ComputeUnitCore::execute_instruction directly "
                "(compute_unit.h:1673), outside the issue loop and without an execution plugin; "
                "its pre-callback exit (discards_valu_result, compute_unit.h:1689) is not "
                "observable without an adapter counter")
    output_check = ("the gtest case passes (exit 0, one test passed, none skipped) in every mode; "
                    "the tests' own assertions are their native expectations")
    timeout = 900

    SRC = "tests/simd_correctness"
    TEST_RE = re.compile(r"\b(?:TEST|TEST_F|TEST_P|TYPED_TEST)\(\s*(\w+)\s*,\s*(\w+)\s*\)")
    # Upstream-disabled cases, each with the reason the campaign does not run it.
    EXCLUDED = {
        "SimdCoverage.DISABLED_InstructionTimings": (
            "upstream opt-in host-timing benchmark (simd_coverage_test.cpp:362-364): no "
            "correctness assertion, 5000 iterations x 24 samples of each kDecodedCases entry "
            "(over 15 min per mode in shadow); every kDecodedCases entry runs in the enabled "
            "SimdCoverage.DecodedTargetPathsMatchScalar (:302-305)"),
    }

    def exe(self):
        return os.path.join(self.ctx["build"], "tests", "rocjitsu_tests")

    def prepare(self):
        src = os.path.join(self.ctx["rj"], self.SRC)
        pairs = {}
        for path in sorted(glob.glob(os.path.join(src, "*.cpp"))):
            for m in self.TEST_RE.finditer(open(path, errors="replace").read()):
                pairs[(m.group(1), m.group(2))] = os.path.basename(path)
        out = subprocess.run([self.exe(), "--gtest_list_tests"], capture_output=True, text=True,
                             env=runner.base_env("baseline"), check=True).stdout
        tests, suite, seen = [], None, set()
        for line in out.splitlines():
            if not line.strip():
                continue
            if not line.startswith(" "):
                suite = line.split("#")[0].strip().rstrip(".")
                continue
            name = line.split("#")[0].strip()
            key = (suite.split("/")[-1], name.split("/")[0])
            if key in pairs:
                seen.add(key)
                tests.append((f"{suite}.{name}", pairs[key]))
        # Definitions the binary does not contain (sources behind a build gate, e.g.
        # mfma_simd_exact_test.cpp needs RJ_ENABLE_EXPENSIVE_CHECKS, tests/CMakeLists.txt).
        not_built = sorted(f"{s}.{n} ({f})" for (s, n), f in pairs.items() if (s, n) not in seen)
        units, excluded = [], []
        for t, f in tests:
            why = self.EXCLUDED.get(t)
            if why:
                excluded.append({"test": t, "file": f, "reason": why})
                continue
            units.append(runner.Unit(t, [self.exe(), f"--gtest_filter={t}", "--gtest_color=no",
                                         "--gtest_brief=0"], self.timeout, {"file": f}))
        unknown = sorted(t for t, _f in tests if ".DISABLED_" in t and t not in self.EXCLUDED)
        if unknown:
            raise SystemExit(f"campaign: simd: disabled cases without a declared reason: {unknown}")
        self.save_units(units, {"source_tests": len(pairs), "not_built": not_built,
                                "excluded": excluded, "binary": self.exe(),
                                "binary_sha256": runner.sha256_file(self.exe())})
        return units

    def select(self, units, mode):
        if mode == "shadow":
            return units
        keep = shadow_callers(self)
        return [u for u in units if u.id in keep]

    def report_required(self, mode):
        # The shadow mode runs every case to find the gfx950 ones; lean runs only those.
        return mode == "lean"

    def verdict(self, unit, mode, run_dir, native_dir):
        text = log_text(run_dir)
        res = runner.read_json(os.path.join(run_dir, "result.json"), {})
        bad = []
        if res.get("exit") != 0:
            bad.append(f"exit {res.get('exit')}")
        if "[  PASSED  ] 1 test" not in text:
            bad.append("gtest did not report one passed test")
        if "[  SKIPPED ]" in text:
            bad.append("skipped (a disabled fixture)")
        facts = {}
        if mode == "shadow":
            rep = runner.read_json(os.path.join(run_dir, "report.json"))
            facts["cdna4_decoder"] = rep is not None
            facts["gfx950"] = bool(rep and rep["totals"]["calls"] > 0)
        return bad, facts


# ------------------------------------------------------------------------------------------------
# tests/kernels (the O3 fixtures)

class Kernels(Suite):
    name = "kernels"
    title = "tests/kernels"
    selection = ("every recorded O3 fixture of inventory/isa/cdna4/o3_fixtures.json (the eligible "
                 "gfx950 launches of $RJ/tests/kernels, docs/o3.md, plus the project launches), "
                 "replayed by the O3 recorder (oracle/kernel) linked against the patched build")
    counting = ("an issue attempt is one onAmdgpuBeforeExecuteInstruction of the recorder's trace "
                "(compute_unit.cpp:3650-3660: after the wait checks, before the trap, s_setpc-null "
                "and execute_instruction_locked paths); trace-less fixtures are not counted")
    output_check = ("the recording's expected outcome and golden check (o3.py check_recording) in "
                    "every mode; lean and shadow recordings equal to the native one (deterministic "
                    "fixtures byte for byte, relational fixtures under comparator.json "
                    "`relational`); the native recording equal to the committed O3 recording "
                    "(the same rules) except the corpus identity and the CU arithmetic flags, "
                    "which RJ_FORCE_SCALAR=1 changes (the committed recordings ran at the "
                    "detected tier)")
    timeout = 3600

    def o3(self):
        import o3  # noqa: E402
        return o3

    def exe(self):
        return os.path.join(self.dir, "bin", "kernelrec")

    def build_recorder(self):
        b = self.ctx["build"]
        subprocess.run([sys.executable, "-I", os.path.join(ROOT, "tools", "isarec", "build_recorder.py"),
                        "--rjb", b, "--src", os.path.join(ROOT, "oracle", "kernel", "src"),
                        "--out", os.path.join(self.dir, "bin"), "--name", "kernelrec",
                        "-j", str(self.ctx["jobs"])], check=True, cwd=ROOT,
                       stdout=subprocess.DEVNULL)
        keeper = os.path.join(self.dir, "libexec", "rocjitsu")
        os.makedirs(keeper, exist_ok=True)
        link = os.path.join(keeper, "rocjitsu-memory")
        if os.path.lexists(link):
            os.remove(link)
        os.symlink(os.path.join(b, "tools", "rocjitsu-memory"), link)

    def prepare(self):
        o3 = self.o3()
        self.build_recorder()
        _fl, fs = o3.recorded_fixtures(ROOT)
        corpus = "campaign-p5"
        units = []
        for e in fs:
            argv = o3.recorder_argv(self.exe(), e, corpus, "{out}/recording.json", True)
            units.append(runner.Unit(e["id"], argv, self.timeout,
                                     {"determinism": e["determinism"]["kind"],
                                      "reference": e["determinism"].get("reference"),
                                      "file": o3.file_name(e["id"]),
                                      "project": e["id"].split("@", 1)[1].startswith("lean-rj-isa/")}))
        self.save_units(units, {"binary": self.exe(), "binary_sha256": runner.sha256_file(self.exe()),
                                "corpus": corpus})
        return units

    @staticmethod
    def unpinned(rec):
        """A recording without what the campaign changes on purpose: the corpus identity and
        the CU arithmetic flags (RJ_FORCE_SCALAR=1 drops the host CPU bits; the committed
        recordings ran at the detected tier)."""
        r = json.loads(json.dumps(rec))
        r.pop("corpus", None)
        r.get("launch", {}).get("config", {}).pop("cu_arithmetic_flags", None)
        return r

    def verdict(self, unit, mode, run_dir, native_dir):
        o3 = self.o3()
        _fl, fs = o3.recorded_fixtures(ROOT, [unit.id])
        e = fs[0]
        res = runner.read_json(os.path.join(run_dir, "result.json"), {})
        bad = [] if res.get("exit") == 0 else [f"exit {res.get('exit')}"]
        path = os.path.join(run_dir, "recording.json")
        if not os.path.exists(path):
            return bad + ["no recording"], {}
        _d, rec = o3.load_recording(path)
        bad += o3.check_recording(rec, e, "campaign-p5")
        facts = {}
        if rec.get("trace"):
            facts["issue_attempts"] = rec["trace"]["instructions"]
            facts["mnemonics"] = len(rec["trace"]["mnemonics"])
        flags = rec.get("launch", {}).get("config", {}).get("cu_arithmetic_flags")
        if flags:
            facts["cu_arithmetic_flags"] = ",".join(sorted(flags))
        if mode == "native":
            pinned = os.path.join(ROOT, o3.RECORDINGS, o3.file_name(e["id"]) + ".gz")
            if os.path.exists(pinned):
                _p, ref = o3.load_recording(pinned)
                a, b = self.unpinned(rec), self.unpinned(ref)
                if e["determinism"]["kind"] == "deterministic":
                    same = canonical(a) == canonical(b)
                    if not same:
                        diff = [k for k in sorted(set(a) | set(b)) if canonical(a.get(k)) != canonical(b.get(k))]
                        bad.append(f"native recording differs from the committed O3 recording in {diff}")
                else:
                    comp = json.load(open(os.path.join(ROOT, o3.COMPARATOR)))
                    errs = [f"launch {k}" for k in o3.LAUNCH_INPUTS
                            if canonical(a["launch"][k]) != canonical(b["launch"][k])]
                    errs += o3.compare_rules(comp["relational"], b, a)
                    same = not errs
                    bad += [f"vs the committed O3 recording: {x}" for x in errs[:10]]
                facts["native_equals_pinned_recording"] = same
            return bad, facts
        npath = os.path.join(native_dir, "recording.json")
        if not os.path.exists(npath):
            return bad + ["no native recording to compare with"], facts
        _n, nrec = o3.load_recording(npath)
        if e["determinism"]["kind"] == "deterministic":
            if canonical(nrec) != canonical(rec):
                diff = [k for k in sorted(set(rec) | set(nrec))
                        if canonical(rec.get(k)) != canonical(nrec.get(k))]
                bad.append(f"recording differs from native in {diff}")
        else:
            comp = json.load(open(os.path.join(ROOT, o3.COMPARATOR)))
            for k in o3.LAUNCH_INPUTS:
                if canonical(rec["launch"][k]) != canonical(nrec["launch"][k]):
                    bad.append(f"launch {k} differs from native")
            bad += [f"vs native: {b}" for b in o3.compare_rules(comp["relational"], nrec, rec)[:10]]
        return bad, facts


# ------------------------------------------------------------------------------------------------
# fuzz/execution corpus replays

class Fuzz(Suite):
    name = "fuzz"
    title = "fuzz/execution"
    selection = ("the seed corpora of rj_execution_fuzz --emit-seeds --target gfx950 (no corpus is "
                 "checked in; the harness generates 128 inputs per base seed: one generated "
                 "kernel and arbitrary or encoding-assembled streams of 8, 32, 256 and 1024 "
                 "bytes) for the base seeds {bases}; each input replayed with --input --target "
                 "gfx950; the CPU selector of byte 1 (bits 7:6) rewritten to 1 (RJ_CPU_BASELINE), "
                 "which the harness keeps out of the initial guest state "
                 "(execution_fuzz_core.cpp:414-419)")
    counting = ("an issue attempt is one onAmdgpuBeforeExecuteInstruction or "
                "onAmdgpuAsyncInstructionIssued of the harness's counter (`executed`, "
                "execution_fuzz_core.cpp:197-222)")
    output_check = ("exit 0 in every mode; the replay summary (executed, waves halted, budget "
                    "exhaustion, input outcome, arithmetic semantics and CPU tier) equal to native")
    timeout = 300
    BASES = tuple(range(0, 64000, 1000))
    SUMMARY_KEYS = ("target", "executed", "waves_halted", "rounds", "budget_exhausted", "inputs",
                    "inputs_executed", "inputs_halted", "inputs_stopped", "arithmetic_semantics",
                    "arithmetic_cpu", "force_scalar")

    def __init__(self, ctx):
        super().__init__(ctx)
        # RJISA_CAMPAIGN_FUZZ_BASES (comma-separated) plans a subset (scripts/ci_campaign.sh).
        env = os.environ.get("RJISA_CAMPAIGN_FUZZ_BASES")
        if env:
            self.BASES = tuple(int(x) for x in env.split(","))
        b = self.BASES
        step = b[1] - b[0] if len(b) > 1 else 0
        desc = (f"{b[0]}, {b[1]}, ..., {b[-1]} ({len(b)} bases, step {step})"
                if len(b) > 2 and all(y - x == step for x, y in zip(b, b[1:])) else ", ".join(map(str, b)))
        self.selection = self.selection.format(bases=desc)

    def exe(self):
        return os.path.join(self.ctx["build"], "fuzz", "execution", "rj_execution_fuzz")

    def prepare(self):
        corpus = os.path.join(self.dir, "corpus")
        raw = os.path.join(self.dir, "corpus-emitted")
        for d in (corpus, raw):
            shutil.rmtree(d, ignore_errors=True)
        os.makedirs(corpus)
        inputs = []
        for base in self.BASES:
            d = os.path.join(raw, f"base{base}")
            subprocess.run([self.exe(), "--emit-seeds", d, "--seed", str(base), "--target", "gfx950"],
                           check=True, env=runner.base_env("baseline"), stdout=subprocess.DEVNULL)
            for n in sorted(os.listdir(d)):
                data = bytearray(open(os.path.join(d, n), "rb").read())
                orig_cpu = (data[1] >> 6) if len(data) >= 2 else None
                if len(data) >= 2:
                    data[1] = (data[1] & 0x3F) | (1 << 6)
                uid = f"base{base}-{n[:-4]}"
                path = os.path.join(corpus, uid + ".bin")
                with open(path, "wb") as f:
                    f.write(bytes(data))
                inputs.append((uid, path, len(data), orig_cpu))
        units = [runner.Unit(uid, [self.exe(), "--input", path, "--target", "gfx950"], self.timeout,
                             {"bytes": size, "emitted_cpu_selector": cpu,
                              "sha256": runner.sha256_file(path)})
                 for uid, path, size, cpu in inputs]
        self.save_units(units, {"binary": self.exe(), "binary_sha256": runner.sha256_file(self.exe()),
                                "bases": list(self.BASES)})
        return units

    def summary(self, run_dir):
        for line in reversed(log_text(run_dir).splitlines()):
            if line.startswith('{"target"'):
                try:
                    return json.loads(line)
                except ValueError:
                    return None
        return None

    def verdict(self, unit, mode, run_dir, native_dir):
        res = runner.read_json(os.path.join(run_dir, "result.json"), {})
        bad = [] if res.get("exit") == 0 else [f"exit {res.get('exit')}"]
        s = self.summary(run_dir)
        if s is None:
            return bad + ["no replay summary"], {}
        facts = {"issue_attempts": s.get("executed", 0), "arithmetic_cpu": s.get("arithmetic_cpu"),
                 "arithmetic_semantics": s.get("arithmetic_semantics"),
                 "async_executed": s.get("async_executed", 0)}
        if mode != "native":
            n = self.summary(native_dir)
            if n is None:
                bad.append("no native replay summary")
            else:
                diff = [k for k in self.SUMMARY_KEYS if s.get(k) != n.get(k)]
                if diff:
                    bad.append("replay summary differs from native in " +
                               ", ".join(f"{k} {s.get(k)} vs {n.get(k)}" for k in diff))
        return bad, facts


# ------------------------------------------------------------------------------------------------
# rj_isa_diff fixtures, through the RegionExecutor port

LANES = 64
PC = 0x4000
EDGE32 = [
    0x00000000, 0x00000001, 0xFFFFFFFF, 0x80000000, 0x7FFFFFFF, 0x7FC00000, 0x7F800001,
    0xFFC00000, 0x7F800000, 0xFF800000, 0x00000001, 0x807FFFFF, 0x3F800000, 0xBF800000,
    0x00800000, 0x7F7FFFFF, 0x3C003C00, 0x7E007C00, 0x0001FC00, 0x80008000, 0x0000001F,
    0x00000020, 0x00000021, 0x4B000000, 0xCF000000, 0x40490FDB,
]


class Gen:
    """oracle/region/validation/gen_cases.py's input rule: the edge sweep, then values of
    random.Random(name)."""

    def __init__(self, name):
        self.rng = random.Random(name)
        self.k = 0

    def word(self):
        r = self.rng.random()
        if r < 0.4:
            f = self.rng.uniform(-100.0, 100.0) * (10.0 ** self.rng.randint(-3, 3))
            return struct.unpack("<I", struct.pack("<f", f))[0]
        if r < 0.6:
            return self.rng.randint(0, 255)
        return self.rng.getrandbits(32)

    def lanes(self):
        out = [EDGE32[(lane + self.k) % len(EDGE32)] if lane < len(EDGE32) else self.word()
               for lane in range(LANES)]
        self.k += 3
        return out


def h32(v):
    return "0x%08x" % (v & 0xFFFFFFFF)


class Isadiff(Suite):
    name = "isadiff"
    title = "rj_isa_diff fixtures"
    selection = ("the 81 gfx950 word sequences of rj_isa_diff's test fixtures "
                 "(tests/isa_diff/fixtures/fixtures.inc of the fork worktree, snapshotted in "
                 "tools/campaign/isadiff_fixtures.json), each run as a region on the RegionExecutor "
                 "port (oracle/region, rj_region_run) linked against the patched build, under two "
                 "deterministic entry states (full EXEC, alternating EXEC; inputs by "
                 "oracle/region/validation/gen_cases.py's rule)")
    counting = ("an issue attempt is one instruction the RegionExecutor executes (`outcome.executed`: "
                "ComputeUnitCore::execute_instruction for ALU instructions, step() for memory)")
    output_check = ("exit 0 in every mode; the outcome and the resulting MachineState equal to native")
    timeout = 300
    FIXTURES = "tools/campaign/isadiff_fixtures.json"
    VGPRS = 64

    def exe(self):
        return os.path.join(self.ctx["build"], "tools", "kernel_equiv", "rj_region_run")

    def cases(self):
        fx = json.load(open(os.path.join(ROOT, self.FIXTURES)))
        out = []
        for f in fx["fixtures"]:
            for tag, exec_ in (("full", 0xFFFFFFFFFFFFFFFF), ("alt", 0x5555555555555555)):
                name = f"{f['name']}.{tag}"
                g = Gen(name)
                locs = {"s%d" % i: h32(g.word() if i % 3 else EDGE32[(i * 7) % len(EDGE32)])
                        for i in range(102)}
                locs["exec_lo"], locs["exec_hi"] = h32(exec_), h32(exec_ >> 32)
                vcc = g.rng.getrandbits(64)
                locs["vcc_lo"], locs["vcc_hi"] = h32(vcc), h32(vcc >> 32)
                locs["m0"] = h32(g.word())
                locs["scc"] = h32(g.rng.getrandbits(1))
                vregs = {"v%d" % r: [h32(v) for v in g.lanes()] for r in range(self.VGPRS)}
                state = {"locations": locs, "vgprs": vregs,
                         "memory": {"seed": hex(0x1000 + len(out)), "initial": {}, "written": {}}}
                out.append((name, {"target": "gfx950", "vgpr_count": self.VGPRS, "budget": 256,
                                   "pc": hex(PC), "words": f["words"], "state": state}))
        return fx, out

    def prepare(self):
        fx, cases = self.cases()
        d = os.path.join(self.dir, "cases")
        os.makedirs(d, exist_ok=True)
        units = []
        for name, c in cases:
            path = os.path.join(d, name + ".json")
            runner.write_json(path, c)
            units.append(runner.Unit(name, [self.exe(), path, "-o", "{out}/region.json"], self.timeout,
                                     {"fixture": name.rsplit(".", 1)[0]}))
        self.save_units(units, {"binary": self.exe(), "binary_sha256": runner.sha256_file(self.exe()),
                                "source": fx["source"]})
        return units

    def verdict(self, unit, mode, run_dir, native_dir):
        res = runner.read_json(os.path.join(run_dir, "result.json"), {})
        bad = [] if res.get("exit") == 0 else [f"exit {res.get('exit')}"]
        out = runner.read_json(os.path.join(run_dir, "region.json"))
        if out is None:
            return bad + ["no region output"], {}
        executed = out["outcome"].get("executed", 0)
        facts = {"issue_attempts": executed, "status": out["outcome"].get("status")}
        # The executor runs s_endpgm and s_barrier itself (region_executor.cpp:1319-1333): issue
        # attempts without a callback. Countable for runs that execute each listed step once.
        region = out.get("region", [])
        if executed <= len(region):
            facts["pre_callback_known"] = {
                "region executor s_endpgm/s_barrier (region_executor.cpp:1319-1333)": sum(
                    1 for _pc, text in region[:executed] if text.split()[0] in ("s_endpgm", "s_barrier"))}
        if mode != "native":
            n = runner.read_json(os.path.join(native_dir, "region.json"))
            if n is None:
                bad.append("no native region output")
            elif canonical(n) != canonical(out):
                diff = [k for k in sorted(set(n) | set(out)) if canonical(n.get(k)) != canonical(out.get(k))]
                bad.append(f"region output differs from native in {diff}")
        return bad, facts


# ------------------------------------------------------------------------------------------------
# rocjitsu's gfx950 HIP/HSA tests, launched through the rocjitsu CLI

def stats_issue_attempts(run_dir):
    """(sum of rocjitsu's execution.wave_instructions.* samples, snapshot completeness) from the
    statistics JSONL under run_dir/stats, or (None, False) without a snapshot. A snapshot is
    incomplete when the program left queues or waves behind at teardown (docs/statistics.md);
    its counters still hold every observation up to then."""
    total, seen, complete = 0, False, True
    for path in glob.glob(os.path.join(run_dir, "stats", "*.jsonl")):
        ended = False
        for line in open(path, errors="replace"):
            try:
                r = json.loads(line)
            except ValueError:
                continue
            if r.get("record") == "sample" and ".wave_instructions." in r.get("metric_id", ""):
                total += int(r["value"])
                seen = True
            elif r.get("record") == "session_end":
                ended = True
                complete = complete and bool(r.get("complete"))
        complete = complete and ended
    return (total, complete) if seen else (None, False)


BACKEND_LINE = re.compile(r"^rjisa lean backend: modes \[[^\]]*\], (\{.*\})\s*$", re.M)


class CliSuite(Suite):
    """Programs run under the rocjitsu CLI (tools/rocjitsu: the KFD interposer and the simulated
    GPU in the program's process) with a copy of the configuration that enables rocjitsu's
    execution statistics."""
    counting = ("an issue attempt is one execution.wave_instructions.* observation of rocjitsu's "
                "own statistics (stats/execution_statistics.cpp: onAmdgpuBeforeExecuteInstruction "
                "and onAmdgpuAsyncInstructionIssued), summed over the run's statistics snapshot "
                "(the configuration copy adds `statistics`, docs/statistics.md)")
    output_check = ("the program passes in every mode (exit 0; for gtest programs a PASSED line, "
                    "no FAILED, no SKIPPED); the tests check device results against host "
                    "references")

    def launcher(self):
        return os.path.join(self.ctx["build"], "tools", "rocjitsu", "rocjitsu")

    def stats_config(self, path):
        """A copy of the configuration with `statistics` added; file names it gives relative to
        its directory (a DBT guest's simulator_config) become absolute."""
        name = os.path.basename(path)[:-len(".json")]
        out = os.path.join(self.dir, "configs", name + ".stats.json")
        base = os.path.dirname(os.path.abspath(path))

        def fix(v):
            if isinstance(v, dict):
                return {k: fix(x) for k, x in v.items()}
            if isinstance(v, list):
                return [fix(x) for x in v]
            if (isinstance(v, str) and v.endswith(".json") and not os.path.isabs(v) and
                    os.path.exists(os.path.join(base, v))):
                return os.path.join(base, v)
            return v

        cfg = fix(json.load(open(path)))
        cfg["statistics"] = {"enabled": True, "include": ["execution.*"], "scopes": ["component"],
                             "output": {"format": "jsonl", "directory": "stats"}}
        runner.write_json(out, cfg)
        return out

    def select(self, units, mode):
        if mode == "shadow":
            return units
        keep = shadow_callers(self)
        return [u for u in units if u.id in keep]

    def report_required(self, mode):
        # The shadow mode runs every unit to find the gfx950 ones; lean runs only those.
        return mode == "lean"

    def verdict(self, unit, mode, run_dir, native_dir):
        text = log_text(run_dir)
        res = runner.read_json(os.path.join(run_dir, "result.json"), {})
        rep = runner.read_json(os.path.join(run_dir, "report.json"))
        bad = []
        if res.get("exit") != 0:
            bad.append(f"exit {res.get('exit')}")
        gfx950 = bool(rep and rep["totals"]["calls"] > 0)
        skipped = "[  SKIPPED ]" in text
        # A case the program skips without a cdna4 callback (an op gfx950 does not have, a
        # host-only build branch) is not a gfx950 case: shadow mode lists it, the other modes
        # do not run it. A gfx950 case that skips is a disabled fixture and fails.
        own_skip = skipped and mode == "shadow" and not gfx950
        if unit.meta.get("gtest", True):
            m = re.search(r"\[  PASSED  \] (\d+) test", text)
            if (not m or int(m.group(1)) == 0) and not own_skip:
                bad.append("gtest reported no passed test")
            if "[  FAILED  ]" in text:
                bad.append("gtest reported a failed test")
        else:
            # Programs with their own summary line (hip_cvt_narrow_test: "N passed, M failed").
            m = re.search(r"^(\d+) passed, (\d+) failed", text, re.M)
            if m and (int(m.group(2)) or not int(m.group(1))):
                bad.append(f"the program reported {m.group(0)}")
        # Each process that selected the backend prints its totals at exit and writes the report
        # (the last writer wins): the report is the run's count only when at most one process
        # made callbacks and the report holds that process's totals.
        procs = [json.loads(x) for x in BACKEND_LINE.findall(text)]
        callers = [p for p in procs if p.get("calls")]
        facts = {"backend_processes": len(procs), "backend_processes_with_callbacks": len(callers)}
        if len(callers) > 1:
            bad.append(f"{len(callers)} processes made callbacks; the report keeps one process's counts")
        elif callers and rep and rep["totals"]["calls"] != callers[0]["calls"]:
            bad.append("the report does not hold the calling process's counts")
        att, complete = stats_issue_attempts(run_dir)
        if att is not None:
            facts["issue_attempts"] = att
            facts["stats_complete"] = complete
        if skipped:
            # gtest prints "<file>:<line>: Skipped" and the GTEST_SKIP message.
            why = re.search(r"^(\S+):(\d+): Skipped\n(.*)$", text, re.M)
            facts["skipped"] = (f"{os.path.basename(why.group(1))}:{why.group(2)}"
                                f"{': ' + why.group(3).strip() if why.group(3).strip() else ''}"
                                if why else "skipped")
            if not own_skip:
                bad.append("skipped (a disabled fixture)")
        if mode == "shadow":
            facts["gfx950"] = gfx950
        if gfx950 and att is None:
            bad.append("no rocjitsu statistics snapshot (issue attempts)")
        if gfx950 and att is not None and att < rep["totals"]["calls"]:
            bad.append(f"statistics count {att} issue attempts for {rep['totals']['calls']} callbacks")
        return bad, facts


def gtest_cases(argv, timeout=300):
    """The `Suite.Name` filters of a gtest program (`argv --gtest_list_tests`; argv may start
    with the rocjitsu CLI, which a HIP program needs to start), or None when it does not list
    gtest cases."""
    with tempfile.TemporaryDirectory() as tmp:
        env = runner.base_env("baseline")
        env["ROCJITSU_RUNTIME_DIR"] = tmp
        try:
            p = subprocess.run(list(argv) + ["--gtest_list_tests"], capture_output=True, text=True,
                               env=env, cwd=tmp, timeout=timeout)
        except subprocess.TimeoutExpired:
            return None
    if p.returncode != 0:
        return None
    cases, suite = [], None
    for line in p.stdout.splitlines():
        # gtest_main prints "Running main() from .../gtest_main.cc" before the list.
        if not line.strip() or line.startswith("Running main() from "):
            continue
        if not line.startswith(" "):
            suite = line.split("#")[0].strip()
            if not suite.endswith("."):
                return None
            continue
        if suite is None:
            return None
        cases.append(suite + line.split("#")[0].strip())
    return cases or None


class Hip(CliSuite):
    name = "hip"
    title = "gfx950 HIP/HSA tests (rocjitsu CLI)"
    selection = ("every ctest entry of the patched build that runs a gtest through the rocjitsu "
                 "CLI (directly or through cmake/rj_run_filtered_gtest.cmake) with a gfx950 "
                 "configuration (gfx950_mi350x*, guest_gfx950_on_*): the HIP tests (vector add, "
                 "cvt narrow, BFE, DS transpose, hw id, shader RTC, instruction failure, "
                 "memcpy), the HSA DBI nop probes and the CDNA4-to-CDNA3 DBT guest dispatches "
                 "(the KFD/DRM interposer tests and hsa_init_test do not build on the host, "
                 "units.json `excluded`); each runs with ctest's command and environment "
                 "(ROCJITSU_RUNTIME_DIR and the working directory are the run directory) and the "
                 "configuration's statistics copy; a case is a gfx950 case when its shadow run "
                 "makes cdna4 callbacks (the native and lean modes run those). Not selected: CLI "
                 "option checks, install-layout and python CLI tests (no gtest dispatch)")
    timeout = 900
    CONFIG_RE = re.compile(r"configs/([\w.-]+)\.json$")
    # Test binaries the host cannot build (the upstream build $RJB lacks them too).
    NOT_BUILDABLE = {
        "interposer_dup_test": ("not built: interposer_dup_test.cpp does not compile with g++-13 -O3 "
                                "(-Werror=stringop-overflow in bits/stl_algobase.h:437; "
                                "scripts/campaign_build.sh skips it; $RJB has no interposer_dup_test "
                                "either); the KFD/DRM interposer tests check descriptor, GEM, syncobj "
                                "and fork handling"),
        "hsa_init_test": ("not built: hsa_init_test links the host's /opt/rocm/lib/libhsa-runtime64.so, "
                          "which lacks hsa_amd_queue_create and hsa_amd_memory_async_batch_copy "
                          "(scripts/campaign_build.sh skips it; $RJB has no hsa_init_test either)"),
    }

    def ctest(self):
        out = subprocess.run(["ctest", "--show-only=json-v1"], cwd=self.ctx["build"],
                             capture_output=True, text=True, check=True).stdout
        return json.loads(out)["tests"]

    def parse(self, t):
        """(config path, executable, argv) of a CLI gtest entry, or None."""
        cmd = t.get("command") or []
        launcher = self.launcher()
        if cmd and cmd[0] == launcher and "--" in cmd:
            i = cmd.index("--")
            pre = cmd[1:i]
            if "--config" not in pre or i + 1 >= len(cmd):
                return None
            return pre[pre.index("--config") + 1], cmd[i + 1], list(cmd)
        defs = dict(a[2:].split("=", 1) for a in cmd if a.startswith("-D") and "=" in a)
        if (defs.get("TEST_LAUNCHER") == launcher and defs.get("TEST_EXECUTABLE") and
                defs.get("TEST_FILTER") and defs.get("TEST_CONFIG") and
                any(a.endswith("rj_run_filtered_gtest.cmake") for a in cmd)):
            return (defs["TEST_CONFIG"], defs["TEST_EXECUTABLE"],
                    [launcher, "--config", defs["TEST_CONFIG"], "--", defs["TEST_EXECUTABLE"],
                     "--gtest_filter=" + defs["TEST_FILTER"]])
        return None

    def prepare(self):
        units, excluded, configs = [], [], {}
        for t in self.ctest():
            text = " ".join(t.get("command") or [])
            if self.launcher() not in text or "gfx950" not in text:
                continue
            p = self.parse(t)
            m = self.CONFIG_RE.search(p[0]) if p else None
            if not p or not m or "gfx950" not in m.group(1):
                excluded.append({"test": t["name"], "reason": "not a gtest run through the rocjitsu "
                                 "CLI with a gfx950 configuration (CLI option, install-layout or "
                                 "python CLI check)"})
                continue
            cfg, exe, argv = p
            if not os.path.exists(exe):
                why = self.NOT_BUILDABLE.get(os.path.basename(exe))
                if why is None:
                    raise SystemExit(f"campaign: hip: {t['name']} needs {exe} (scripts/campaign_build.sh)")
                excluded.append({"test": t["name"], "reason": why})
                continue
            if cfg not in configs:
                configs[cfg] = self.stats_config(cfg)
            argv[argv.index(cfg)] = configs[cfg]
            props = {p["name"]: p["value"] for p in t.get("properties", [])}
            env = {}
            for kv in props.get("ENVIRONMENT", []):
                k, _, v = kv.partition("=")
                env[k] = "{out}" if k == "ROCJITSU_RUNTIME_DIR" else v
            env.setdefault("ROCJITSU_RUNTIME_DIR", "{out}")
            gtest = any(a.startswith("--gtest_filter=") for a in argv)
            units.append(runner.Unit(t["name"], argv, self.timeout,
                                     {"executable": os.path.basename(exe), "config": m.group(1),
                                      "gtest": gtest}, env))
        self.save_units(units, {"excluded": excluded, "configs": {os.path.basename(k): v for k, v in configs.items()},
                                "binary": self.launcher(), "binary_sha256": runner.sha256_file(self.launcher())})
        return units


class Cts(CliSuite):
    name = "cts"
    title = "rocjitsu-test-corpus CTS for gfx950 (rocjitsu CLI)"
    selection = ("every gtest case of the gfx950 build of the rocjitsu test corpus's corpus/cts "
                 "(~/rj-arith-upstream/rocjitsu-test-corpus, read-only; configured out of tree "
                 "with CMAKE_HIP_ARCHITECTURES=gfx950 and ROCm 7.2.3 by "
                 "scripts/campaign_build.sh): the cdna4 fpsan programs (dense, scaled and sparse "
                 "MFMA, DS read transpose, CVT and the scalef32 CVT families, xlane) and the "
                 "general fpsan HIP programs; each case runs through the rocjitsu CLI with "
                 "gfx950_mi350x_kmd's statistics copy; a case is a gfx950 case when its shadow "
                 "run makes cdna4 callbacks (the native and lean modes run those). Not selected: "
                 "the compile-failure checks (WILL_FAIL `cmake --build`) and the program that "
                 "does not build (units.json `excluded`). Time box: 600 s per case and mode; a "
                 "case over it is listed as time-boxed (the native mode also runs the cases "
                 "time-boxed in shadow mode, the lean mode does not)")
    timeout = 600
    time_box = True
    CONFIG = "gfx950_mi350x_kmd"
    NOT_BUILT = {
        "fpsan_wave_test": ("not built: general/fpsan/wave_test.cpp:107-110 uses "
                            "fpsan::amdgcn_wave_reduce_f{add,sub,min,max}_f32, which the corpus's "
                            "fpsan header does not declare for this compiler (ROCm 7.2.3)"),
    }

    def prepare(self):
        b = self.ctx["cts"]
        tests = json.loads(subprocess.run(["ctest", "--show-only=json-v1"], cwd=b, capture_output=True,
                                          text=True, check=True).stdout)["tests"]
        cfg = self.stats_config(os.path.join(self.ctx["rj"], "configs", self.CONFIG + ".json"))
        units, excluded = [], []
        env = {"ROCJITSU_RUNTIME_DIR": "{out}"}
        for t in tests:
            cmd = t.get("command") or []
            props = {p["name"]: p["value"] for p in t.get("properties", [])}
            if not cmd:
                why = self.NOT_BUILT.get(t["name"])
                if why is None:
                    raise SystemExit(f"campaign: cts: {t['name']} is not built (scripts/campaign_build.sh)")
                excluded.append({"test": t["name"], "reason": why})
                continue
            if props.get("WILL_FAIL") or len(cmd) != 1 or not cmd[0].startswith(b + os.sep):
                excluded.append({"test": t["name"], "reason": "a compile-failure check (WILL_FAIL "
                                 "`cmake --build`); no device code runs"})
                continue
            exe = cmd[0]
            cases = gtest_cases([self.launcher(), "--config", cfg, "--", exe])
            meta = {"program": t["name"], "config": self.CONFIG}
            if cases is None:
                units.append(runner.Unit(t["name"], [self.launcher(), "--config", cfg, "--", exe],
                                         self.timeout, dict(meta, gtest=False), env))
                continue
            for c in cases:
                units.append(runner.Unit(f"{t['name']}.{c}", [self.launcher(), "--config", cfg, "--",
                                                             exe, f"--gtest_filter={c}"],
                                         self.timeout, meta, env))
        # Written by scripts/campaign_build.sh: the corpus commit and the ROCm root.
        src = runner.read_json(os.path.join(b, "campaign-source.json"), {})
        self.save_units(units, {"excluded": excluded, "configs": {self.CONFIG: cfg}, "build": b,
                                "source": src, "binary": self.launcher(),
                                "binary_sha256": runner.sha256_file(self.launcher())})
        return units

    def select(self, units, mode):
        if mode == "shadow":
            return units
        keep = shadow_callers(self)
        if mode == "native":
            keep |= shadow_time_boxed(self)
        return [u for u in units if u.id in keep]


def shadow_time_boxed(suite):
    """Ids of the suite's units whose shadow run exceeded the time box."""
    runs = runner.read_json(os.path.join(suite.dir, "shadow", "runs.json"), {"runs": []})
    return {r["unit"] for r in runs["runs"] if r["timed_out"]}


def shadow_callers(suite):
    """Ids of the suite's units whose shadow run made cdna4 callbacks."""
    out = set()
    mode_dir = os.path.join(suite.dir, "shadow")
    runs = runner.read_json(os.path.join(mode_dir, "runs.json"))
    if runs is None:
        raise SystemExit(f"campaign: {suite.name}: run the shadow mode first (it selects the gfx950 cases)")
    for r in runs["runs"]:
        rep = runner.read_json(os.path.join(mode_dir, r["dir"], "report.json"))
        if rep and rep["totals"]["calls"] > 0:
            out.add(r["unit"])
    return out


SUITES = {s.name: s for s in (Simd, Kernels, Fuzz, Isadiff, Hip, Cts)}
