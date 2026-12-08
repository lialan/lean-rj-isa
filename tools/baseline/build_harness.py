#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Build oracle/baseline/harness/native_launch.cpp against the pinned rocjitsu build.

The pinned Release build ($RJB) is read-only. The harness is compiled with the flags
CMake gave tests/vector_add_test.cpp (compile_commands.json) and linked with the
library objects and archives of the tests/rocjitsu_tests link statement in
build.ninja, minus that target's own test objects and its -Wl,--wrap= test seams.
Nothing in $RJB is written.

Writes <out>/native_launch and <out>/build.json. build.json records the compiler,
the flags, every linked input with its sha256, and rocjitsu_build_id: the sha256 of
the sorted "<path relative to $RJB> <sha256>" lines of the linked rocjitsu inputs.

Usage: build_harness.py --rjb DIR --rj DIR --source FILE --out DIR
"""

import argparse
import hashlib
import json
import os
import shlex
import subprocess
import sys

TEST_TARGET = "tests/rocjitsu_tests"
TEST_OBJECT_DIR = "tests/CMakeFiles/rocjitsu_tests.dir/"
COMPILE_TEMPLATE = "tests/vector_add_test.cpp"


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def compile_flags(rjb):
    with open(os.path.join(rjb, "compile_commands.json")) as f:
        entries = json.load(f)
    for e in entries:
        if e["file"].endswith(COMPILE_TEMPLATE):
            args = e["arguments"] if "arguments" in e else shlex.split(e["command"])
            break
    else:
        sys.exit(f"build_harness: no compile command for {COMPILE_TEMPLATE}")
    compiler = args[0]
    flags = []
    skip = False
    for a in args[1:]:
        if skip:
            skip = False
            continue
        if a in ("-o", "-c"):
            skip = True
            continue
        if a.startswith("-DHAS_"):
            continue
        flags.append(a)
    return compiler, flags


def link_statement(rjb):
    with open(os.path.join(rjb, "build.ninja")) as f:
        text = f.read().replace("$\n", " ")
    lines = text.split("\n")
    for i, line in enumerate(lines):
        if line.startswith("build " + TEST_TARGET + " "):
            break
    else:
        sys.exit(f"build_harness: no build statement for {TEST_TARGET}")
    rest = line.partition(": ")[2]
    rule, _, deps = rest.partition(" ")
    explicit = deps.split(" | ")[0].split(" || ")[0].split()
    variables = {}
    j = i + 1
    while j < len(lines) and lines[j].startswith("  "):
        key, _, value = lines[j].strip().partition(" = ")
        variables[key] = value
        j += 1
    objects = [x for x in explicit if not x.startswith(TEST_OBJECT_DIR)]
    return rule, objects, variables


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rjb", required=True)
    ap.add_argument("--rj", required=True)
    ap.add_argument("--source", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    rjb = os.path.realpath(a.rjb)
    os.makedirs(a.out, exist_ok=True)

    compiler, cflags = compile_flags(rjb)
    rule, objects, variables = link_statement(rjb)
    link_flags = shlex.split(variables.get("FLAGS", "")) + shlex.split(variables.get("LINK_FLAGS", ""))
    # --wrap=mkdtemp redirects to a test-object seam (__wrap_mkdtemp) that is not linked here.
    dropped = [f for f in link_flags if f.startswith("-Wl,--wrap=")]
    link_flags = [f for f in link_flags if f not in dropped]
    link_libraries = shlex.split(variables.get("LINK_LIBRARIES", ""))

    obj = os.path.join(a.out, "native_launch.o")
    exe = os.path.join(a.out, "native_launch")
    compile_cmd = [compiler] + cflags + ["-o", obj, "-c", os.path.realpath(a.source)]
    link_cmd = [compiler] + link_flags + objects + [obj, "-o", exe] + link_libraries
    subprocess.run(compile_cmd, cwd=rjb, check=True)
    subprocess.run(link_cmd, cwd=rjb, check=True)

    inputs = []
    for x in objects + [l for l in link_libraries if not l.startswith("-")]:
        path = os.path.join(rjb, x)
        inputs.append({"path": x, "sha256": sha256_file(path)})
    rocjitsu_inputs = sorted((i["path"], i["sha256"]) for i in inputs
                             if not os.path.basename(i["path"]).startswith(("libgtest", "libgmock")))
    build_id = hashlib.sha256("".join(f"{p} {h}\n" for p, h in rocjitsu_inputs).encode()).hexdigest()
    version = subprocess.run([compiler, "--version"], capture_output=True, text=True).stdout.splitlines()[0]

    record = {
        "rjb": rjb,
        "compiler": compiler,
        "compiler_version": version,
        "compile_template": COMPILE_TEMPLATE,
        "compile_flags": cflags,
        "link_template": TEST_TARGET,
        "link_rule": rule,
        "link_flags": link_flags,
        "link_flags_dropped": dropped,
        "link_libraries": link_libraries,
        "linked_inputs": len(inputs),
        "rocjitsu_build_id": build_id,
        "harness_source_sha256": sha256_file(a.source),
        "harness_binary_sha256": sha256_file(exe),
        "inputs": sorted(inputs, key=lambda i: i["path"]),
    }
    with open(os.path.join(a.out, "build.json"), "w") as f:
        json.dump(record, f, indent=1, sort_keys=True)
        f.write("\n")
    print(f"built {exe}  rocjitsu_build_id={build_id}  inputs={len(inputs)}")


if __name__ == "__main__":
    main()
