#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Build the O1 recorder (oracle/isarec/src) against the pinned rocjitsu build.

Same method as tools/baseline/build_harness.py: the pinned Release build ($RJB) is read-only;
every source is compiled with the flags CMake gave tests/vector_add_test.cpp
(compile_commands.json) and linked with the library objects and archives of the
tests/rocjitsu_tests link statement, minus that target's own test objects and its
-Wl,--wrap= test seams.

Writes <out>/<name> (default isarec; oracle/kernel/build.sh builds kernelrec) and <out>/build.json (compiler, flags, linked inputs with their sha256,
rocjitsu_build_id, recorder source and binary digests). Objects are rebuilt only when their
source or a recorder header changed.

Usage: build_recorder.py --rjb DIR --src DIR --out DIR [--name EXE]
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "baseline"))
import build_harness as bh  # noqa: E402  (compile_flags, link_statement, sha256_file)


def sources_digest(src):
    """sha256 over the sorted '<name> <sha256>' lines of every recorder source file."""
    names = sorted(n for n in os.listdir(src) if n.endswith((".cpp", ".h")))
    lines = "".join(f"{n} {bh.sha256_file(os.path.join(src, n))}\n" for n in names)
    return hashlib.sha256(lines.encode()).hexdigest(), names


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rjb", required=True)
    ap.add_argument("--src", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--name", default="isarec", help="executable name (default isarec)")
    a = ap.parse_args()
    rjb = os.path.realpath(a.rjb)
    src = os.path.realpath(a.src)
    out = os.path.realpath(a.out)
    os.makedirs(out, exist_ok=True)

    compiler, cflags = bh.compile_flags(rjb)
    rule, objects, variables = bh.link_statement(rjb)
    link_flags = bh.shlex.split(variables.get("FLAGS", "")) + bh.shlex.split(variables.get("LINK_FLAGS", ""))
    dropped = [f for f in link_flags if f.startswith("-Wl,--wrap=")]
    link_flags = [f for f in link_flags if f not in dropped]
    link_libraries = bh.shlex.split(variables.get("LINK_LIBRARIES", ""))

    digest, names = sources_digest(src)
    headers = [n for n in names if n.endswith(".h")]
    header_mtime = max((os.path.getmtime(os.path.join(src, h)) for h in headers), default=0)
    cpps = [n for n in names if n.endswith(".cpp")]
    jobs = []
    objs = []
    for n in cpps:
        s = os.path.join(src, n)
        o = os.path.join(out, n[:-4] + ".o")
        objs.append(o)
        if os.path.exists(o) and os.path.getmtime(o) >= max(os.path.getmtime(s), header_mtime):
            continue
        jobs.append((n, [compiler] + cflags + ["-I", src, "-o", o, "-c", s]))
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        codes = list(pool.map(lambda j: subprocess.run(j[1], cwd=rjb).returncode, jobs))
    failed = [j[0] for j, c in zip(jobs, codes) if c != 0]
    if failed:
        sys.exit(f"build_recorder: compile failed: {failed}")
    exe = os.path.join(out, a.name)
    link_cmd = [compiler] + link_flags + objects + objs + ["-o", exe] + link_libraries
    subprocess.run(link_cmd, cwd=rjb, check=True)

    inputs = []
    for x in objects + [l for l in link_libraries if not l.startswith("-")]:
        inputs.append({"path": x, "sha256": bh.sha256_file(os.path.join(rjb, x))})
    rocjitsu_inputs = sorted((i["path"], i["sha256"]) for i in inputs
                             if not os.path.basename(i["path"]).startswith(("libgtest", "libgmock")))
    build_id = hashlib.sha256("".join(f"{p} {h}\n" for p, h in rocjitsu_inputs).encode()).hexdigest()
    version = subprocess.run([compiler, "--version"], capture_output=True, text=True).stdout.splitlines()[0]
    record = {
        "rjb": rjb,
        "compiler": compiler,
        "compiler_version": version,
        "compile_template": bh.COMPILE_TEMPLATE,
        "compile_flags": cflags,
        "link_template": bh.TEST_TARGET,
        "link_rule": rule,
        "link_flags": link_flags,
        "link_flags_dropped": dropped,
        "link_libraries": link_libraries,
        "linked_inputs": len(inputs),
        "rocjitsu_build_id": build_id,
        "recorder_sources": names,
        "recorder_sources_sha256": digest,
        "recorder_binary_sha256": bh.sha256_file(exe),
    }
    with open(os.path.join(out, "build.json"), "w") as f:
        json.dump(record, f, indent=1, sort_keys=True)
        f.write("\n")
    print(f"built {exe}  rocjitsu_build_id={build_id}  sources={digest[:16]}")


if __name__ == "__main__":
    main()
