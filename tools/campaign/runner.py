# SPDX-License-Identifier: MIT
"""Process runner of the rocjitsu campaign (docs/campaign.md, "Running").

A unit is one process of a suite (a gtest case, a kernel launch, a fuzz input, a region case),
run once per execution backend. Each run gets its own directory
`OUT/<suite>/<mode>/<unit>/` with `log` (stdout and stderr), `result.json` (exit status, wall
time, time-out) and, in the lean and shadow modes, the adapter's `report.json`
(RJISA_FFI_REPORT) and `shadow.log` (RJISA_SHADOW_LOG). Every run is time-boxed: a run that
exceeds its unit's limit is killed with its process group and recorded as timed out.
"""

import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor

MODES = ("native", "shadow", "lean")

# Variables the campaign sets itself; inherited values would change what a run means.
OWN_PREFIXES = ("RJ_EXECUTION_BACKEND", "RJ_LEAN_", "RJISA_", "RJ_FORCE_SCALAR")


def safe(uid):
    """A unit id as a directory name."""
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


class Unit:
    """One process of a suite. `argv` and `env` values may name `{out}`, the run directory;
    `cwd` defaults to it."""

    def __init__(self, uid, argv, timeout, meta=None, env=None, cwd=None):
        self.id = uid
        self.argv = argv
        self.timeout = timeout
        self.meta = meta or {}
        self.env = env or {}
        self.cwd = cwd

    def to_json(self):
        j = {"id": self.id, "argv": self.argv, "timeout": self.timeout, "meta": self.meta,
             "env": self.env}
        if self.cwd:
            j["cwd"] = self.cwd
        return j

    @staticmethod
    def from_json(j):
        return Unit(j["id"], j["argv"], j["timeout"], j.get("meta"), j.get("env"), j.get("cwd"))


def base_env(cpu):
    """The environment of every run: the caller's, minus the campaign's own variables, plus the
    CPU tier. `cpu` is "baseline" (RJ_FORCE_SCALAR=1: ArithmeticExecution::flags() drops the
    host CPU bits and force_scalar() holds, arithmetic_policy.h:45-49, the same flags and gate
    as limit_cpu_level(RJ_CPU_BASELINE), arithmetic_policy.cpp:68-71) or "detected"."""
    env = {k: v for k, v in os.environ.items() if not k.startswith(OWN_PREFIXES)}
    if cpu == "baseline":
        env["RJ_FORCE_SCALAR"] = "1"
    elif cpu != "detected":
        raise ValueError(f"cpu tier {cpu}")
    return env


def mode_env(mode, run_dir, lib, leanshared):
    if mode == "native":
        return {"RJ_EXECUTION_BACKEND": "native"}
    return {"RJ_EXECUTION_BACKEND": mode, "RJ_LEAN_BACKEND_LIB": lib,
            "RJ_LEAN_SHARED_LIB": leanshared,
            "RJISA_FFI_REPORT": os.path.join(run_dir, "report.json"),
            "RJISA_SHADOW_LOG": os.path.join(run_dir, "shadow.log"),
            "RJISA_SHADOW_LOG_MAX": "16"}


def run_one(unit, mode, mode_dir, lib, leanshared, cpu):
    d = os.path.join(mode_dir, safe(unit.id))
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    env = base_env(cpu)
    env.update({k: v.replace("{out}", d) for k, v in unit.env.items()})
    env.update(mode_env(mode, d, lib, leanshared))
    argv = [a.replace("{out}", d) for a in unit.argv]
    t0 = time.monotonic()
    timed_out = False
    with open(os.path.join(d, "log"), "wb") as log:
        p = subprocess.Popen(argv, cwd=unit.cwd or d, env=env, stdout=log, stderr=subprocess.STDOUT,
                             stdin=subprocess.DEVNULL, start_new_session=True)
        try:
            rc = p.wait(timeout=unit.timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            rc = p.wait()
    res = {"unit": unit.id, "mode": mode, "dir": os.path.basename(d), "argv": argv,
           "exit": rc, "seconds": round(time.monotonic() - t0, 3), "timed_out": timed_out,
           "timeout": unit.timeout, "cpu": cpu,
           "env": {k: env[k] for k in sorted(env) if k.startswith(("RJ_", "RJISA_"))}}
    write_json(os.path.join(d, "result.json"), res)
    return res


def run_units(units, mode, mode_dir, lib, leanshared, cpu, jobs, progress=None, merge=False):
    """Run `units`; `merge` keeps the other units' entries of an existing runs.json (a rerun of
    some units), which must have the same CPU tier."""
    if not merge:
        # A full run of the mode replaces every earlier run directory.
        shutil.rmtree(mode_dir, ignore_errors=True)
    os.makedirs(mode_dir, exist_ok=True)
    old = read_json(os.path.join(mode_dir, "runs.json")) if merge else None
    if old is not None and old["cpu"] != cpu:
        raise SystemExit(f"campaign: {mode_dir} was run with --cpu {old['cpu']}, not {cpu}")
    done = [0]

    def one(u):
        r = run_one(u, mode, mode_dir, lib, leanshared, cpu)
        done[0] += 1
        if progress and (done[0] % progress == 0 or done[0] == len(units)):
            print(f"campaign: {os.path.relpath(mode_dir, os.path.dirname(os.path.dirname(mode_dir)))}"
                  f" {done[0]}/{len(units)}", flush=True)
        return r

    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        results = list(pool.map(one, units))
    rows = results
    if old is not None:
        fresh = {r["unit"]: r for r in results}
        rows = [fresh.pop(r["unit"], r) for r in old["runs"]] + list(fresh.values())
    write_json(os.path.join(mode_dir, "runs.json"), {"mode": mode, "cpu": cpu, "runs": rows})
    return results
