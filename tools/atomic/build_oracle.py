#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Build the direct atomic oracle (oracle/atomic/src) against the pinned rocjitsu build.

Same method as tools/isarec/build_recorder.py: the pinned Release build ($RJB) is read-only; every
source is compiled with the flags CMake gave tests/vector_add_test.cpp (compile_commands.json,
the library's -O3 -march=x86-64-v3 code generation) and linked with the library objects and
archives of the tests/rocjitsu_tests link statement, minus its test objects and -Wl,--wrap= seams.
The evaluators the harness calls are header code, so the link only pins the build identity.

Writes <out>/atomic_oracle and <out>/build.json (compiler, flags, linked inputs with their
sha256, rocjitsu_build_id, harness source and binary digests).

Usage: build_oracle.py --rjb DIR --src DIR --out DIR
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "baseline"))
import build_harness as bh  # noqa: E402


def sources_digest(src):
    names = sorted(n for n in os.listdir(src) if n.endswith((".cpp", ".h")))
    lines = "".join(f"{n} {bh.sha256_file(os.path.join(src, n))}\n" for n in names)
    return hashlib.sha256(lines.encode()).hexdigest(), names


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rjb", required=True)
    ap.add_argument("--src", required=True)
    ap.add_argument("--out", required=True)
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
    objs = []
    for n in (n for n in names if n.endswith(".cpp")):
        o = os.path.join(out, n[:-4] + ".o")
        objs.append(o)
        subprocess.run([compiler] + cflags + ["-I", src, "-o", o, "-c", os.path.join(src, n)],
                       cwd=rjb, check=True)
    exe = os.path.join(out, "atomic_oracle")
    subprocess.run([compiler] + link_flags + objects + objs + ["-o", exe] + link_libraries,
                   cwd=rjb, check=True)

    inputs = [{"path": x, "sha256": bh.sha256_file(os.path.join(rjb, x))}
              for x in objects + [l for l in link_libraries if not l.startswith("-")]]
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
        "harness_sources": names,
        "harness_sources_sha256": digest,
        "harness_binary_sha256": bh.sha256_file(exe),
    }
    with open(os.path.join(out, "build.json"), "w") as f:
        json.dump(record, f, indent=1, sort_keys=True)
        f.write("\n")
    print(f"built {exe}  rocjitsu_build_id={build_id}  sources={digest[:16]}")


if __name__ == "__main__":
    main()
