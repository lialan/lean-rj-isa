#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Build rj_region_run against the ORIGINAL RegionExecutor build (fork commit 9734ccdef79).

  build_orig_driver.py OUT_DIR [--orig WORKTREE]

The original worktree and its build stay read-only: region_run.cpp is copied into OUT_DIR (so its
quoted includes resolve to the original headers, not the port's), compiled with the flags of the
original rj_kernel_equiv_core, and linked with the original test binary's link line (its objects
and libraries, without the test object and GoogleTest). Output: OUT_DIR/rj_region_run_orig.
Rebuilds only when region_run.cpp or the original core library changed.
"""
import argparse
import json
import os
import shlex
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ORIG_COMMIT = "9734ccdef79c035396c72035abf48031f22ab79e"
TEST = "tools/kernel_equiv/rj_kernel_equiv_tests"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--orig", default=os.path.expanduser("~/workspace/rj-region-executor-20261117"))
    a = ap.parse_args()
    out = os.path.abspath(a.out)
    build = os.path.join(a.orig, "emulation/rocjitsu/build")
    head = subprocess.run(["git", "-C", a.orig, "rev-parse", "HEAD"], capture_output=True,
                          text=True, check=True).stdout.strip()
    if head != ORIG_COMMIT:
        sys.exit("original worktree is at %s, want %s" % (head, ORIG_COMMIT))
    core = os.path.join(build, "tools/kernel_equiv/librj_kernel_equiv_core.a")
    if not os.path.exists(core) or not os.path.exists(os.path.join(build, TEST)):
        sys.exit("the original build has no rj_kernel_equiv_core/rj_kernel_equiv_tests: " + build)

    os.makedirs(out, exist_ok=True)
    src = os.path.join(HERE, "..", "src", "region_run.cpp")
    copy, obj, exe = (os.path.join(out, n) for n in
                      ("region_run.cpp", "region_run.o", "rj_region_run_orig"))
    stamp = os.path.join(out, "inputs.sha")
    digest = subprocess.run(["sha256sum", src, core], capture_output=True, text=True,
                            check=True).stdout.split()
    digest = " ".join(digest[0::2])
    if os.path.exists(exe) and os.path.exists(stamp) and open(stamp).read() == digest:
        print(exe)
        return
    shutil.copyfile(src, copy)

    # Compile with the original core library's flags.
    entries = json.load(open(os.path.join(build, "compile_commands.json")))
    entry = next(e for e in entries
                 if e["file"].endswith("tools/kernel_equiv/region_executor.cpp"))
    args = entry["arguments"] if "arguments" in entry else shlex.split(entry["command"])
    cmd, skip = [], False
    for i, t in enumerate(args):
        if skip:
            skip = False
            continue
        if t in ("-o", "-c", "-MT", "-MF"):
            skip = True
            continue
        if t == "-MD":
            continue
        cmd.append(t)
    cmd += ["-c", copy, "-o", obj]
    subprocess.run(cmd, cwd=entry["directory"], check=True)

    # Link with the original test binary's objects and libraries.
    cmds = subprocess.run(["ninja", "-C", build, "-t", "commands", TEST], capture_output=True,
                          text=True, check=True).stdout.strip().splitlines()
    line = cmds[-1]
    link = line.split(" && ")[1] if line.startswith(": && ") else line
    toks, keep, skip = shlex.split(link), [], False
    for t in toks:
        if skip:
            skip = False
            continue
        if t == "-o":
            skip = True
            continue
        if (t.endswith("region_executor_test.cpp.o") or t.endswith("test_build_paths.cpp.o") or
                os.path.basename(t) in ("libgtest_main.a", "libgtest.a")):
            continue
        keep.append(t)
    keep[1:1] = [obj]
    keep += ["-o", exe]
    subprocess.run(keep, cwd=build, check=True)
    open(stamp, "w").write(digest)
    print(exe)


if __name__ == "__main__":
    main()
