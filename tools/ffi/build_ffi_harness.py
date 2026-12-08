#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Build oracle/baseline/harness/native_launch.cpp for the FFI runs (docs/ffi.md).

Same compile and link as tools/baseline/build_harness.py (the flags of tests/vector_add_test.cpp,
the library inputs of tests/rocjitsu_tests), plus:

  --levela  Level A: every rj_arith_* entry that a linked input references is wrapped
            (`-Wl,--wrap=<entry>`, one per entry, at this link, which resolves them against
            librj_arith.a) by a shim generated with tools/ffi/gen_level_a.py; the shims and
            ffi/levela + ffi/runtime are compiled with the same flags. The link writes a map
            with a cross-reference table, and the build fails unless every wrapped entry's
            `__wrap_` symbol is defined by the shims and referenced by a rocjitsu input (that is,
            the calls were redirected) and no rocjitsu input still references a wrapped entry
            directly.

  --rjb may name the patched Level B build (scripts/run_ffi_rocjitsu.sh); its link already holds
  the adapter and -ldl.

Writes <out>/native_launch and <out>/build.json (build_harness.py's record plus the Level A
summary: referenced, wrapped and unwrapped entries, map check).

Usage: build_ffi_harness.py --rjb DIR --rj DIR --source FILE --out DIR [--levela]
"""

import argparse
import hashlib
import json
import os
import re
import shlex
import subprocess
import sys

ROOT = os.path.realpath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "tools", "baseline"))
import build_harness as bh  # noqa: E402

ARITH_LIB = "lib/arith/src/librj_arith.a"
SYM = re.compile(r"\b(rj_arith_[A-Za-z0-9_]+)$")


def referenced_entries(rjb, inputs):
    """rj_arith_* symbols that the link inputs other than librj_arith.a leave undefined."""
    syms = set()
    paths = [os.path.join(rjb, x) for x in inputs if not x.startswith("-") and x != ARITH_LIB]
    out = subprocess.run(["nm", "-A", "--undefined-only"] + paths, capture_output=True,
                         text=True, check=True).stdout
    for line in out.splitlines():
        m = SYM.search(line.strip())
        if m:
            syms.add(m.group(1))
    return syms


def cref_table(path):
    """{symbol: [defining file, referencing files...]} of a GNU ld map's cross-reference table."""
    table, cur, on = {}, None, False
    for line in open(path, errors="replace"):
        if line.startswith("Cross Reference Table"):
            on = True
            continue
        if not on or not line.strip() or line.startswith("Symbol"):
            continue
        if not line[0].isspace():
            parts = line.split(None, 1)
            cur = parts[0]
            table[cur] = [parts[1].strip()] if len(parts) > 1 else []
        elif cur:
            table[cur].append(line.strip())
    return table


def check_map(map_path, wrapped, shim_obj):
    table = cref_table(map_path)
    bad, redirected = [], 0
    for e in wrapped:
        users = table.get("__wrap_" + e, [])
        if not users or not users[0].endswith(os.path.basename(shim_obj)):
            bad.append(f"__wrap_{e}: not defined by the shims ({users[:1]})")
            continue
        callers = [u for u in users[1:] if not u.endswith(os.path.basename(shim_obj))]
        redirected += bool(callers)
        direct = [u for u in table.get(e, [])[1:]
                  if "librj_arith.a" not in u and not u.endswith(os.path.basename(shim_obj))]
        if direct:
            bad.append(f"{e}: still referenced directly by {direct[0]}")
    return bad, redirected, len(table)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rjb", required=True)
    ap.add_argument("--rj", required=True)
    ap.add_argument("--source", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--levela", action="store_true")
    a = ap.parse_args()
    rjb = os.path.realpath(a.rjb)
    out = os.path.realpath(a.out)
    os.makedirs(out, exist_ok=True)

    compiler, cflags = bh.compile_flags(rjb)
    rule, objects, variables = bh.link_statement(rjb)
    link_flags = shlex.split(variables.get("FLAGS", "")) + shlex.split(variables.get("LINK_FLAGS", ""))
    dropped = [f for f in link_flags if f.startswith("-Wl,--wrap=")]
    link_flags = [f for f in link_flags if f not in dropped]
    link_libraries = shlex.split(variables.get("LINK_LIBRARIES", ""))

    def compile_one(src, obj, extra=()):
        subprocess.run([compiler] + cflags + list(extra) + ["-o", obj, "-c", src], cwd=rjb, check=True)

    obj = os.path.join(out, "native_launch.o")
    exe = os.path.join(out, "native_launch")
    compile_one(os.path.realpath(a.source), obj)
    extra_objs, extra_args, levela = [], [], None
    if a.levela:
        inc = ["-I" + os.path.join(ROOT, d) for d in ("ffi/include", "ffi/runtime", "ffi/levela")]
        syms = referenced_entries(rjb, objects + link_libraries)
        with open(os.path.join(out, "levela_symbols.txt"), "w") as f:
            f.write("".join(s + "\n" for s in sorted(syms)))
        subprocess.run([sys.executable, "-I", os.path.join(ROOT, "tools/ffi/gen_level_a.py"), "shims",
                        "--symbols", os.path.join(out, "levela_symbols.txt"), "--out", out], check=True)
        for src, o in ((os.path.join(out, "levela_shims.cpp"), "levela_shims.o"),
                       (os.path.join(ROOT, "ffi/levela/levela_runtime.cpp"), "levela_runtime.o"),
                       (os.path.join(ROOT, "ffi/runtime/rjisa_runtime.cpp"), "rjisa_runtime.o")):
            compile_one(src, os.path.join(out, o), inc)
            extra_objs.append(os.path.join(out, o))
        wrapped = [l.strip().split("=", 1)[1] for l in open(os.path.join(out, "wrap.rsp")) if l.strip()]
        extra_args = ["@" + os.path.join(out, "wrap.rsp"), "-Wl,-Map=" + os.path.join(out, "native_launch.map"),
                      "-Wl,--cref"]
        levela = {"referenced": len(syms), "wrapped": len(wrapped),
                  "unwrapped": [l.rstrip("\n") for l in open(os.path.join(out, "levela_unwrapped.txt"))]}
    link_cmd = ([compiler] + link_flags + objects + [obj] + extra_objs + ["-o", exe] + extra_args
                + link_libraries + ["-ldl", "-pthread"])
    subprocess.run(link_cmd, cwd=rjb, check=True)

    if a.levela:
        bad, redirected, nsyms = check_map(os.path.join(out, "native_launch.map"), wrapped,
                                           os.path.join(out, "levela_shims.o"))
        levela.update({"map_symbols": nsyms, "redirected": redirected, "map_problems": bad})
        if bad:
            for b in bad[:20]:
                print("MAP", b)
            sys.exit(f"build_ffi_harness: {len(bad)} wrapped entries are not redirected")
        print(f"levela: {len(wrapped)} entries wrapped of {levela['referenced']} referenced; map: "
              f"every __wrap_ defined by the shims, {redirected} referenced from rocjitsu inputs, "
              f"no direct reference left")

    inputs = []
    for x in objects + [l for l in link_libraries if not l.startswith("-")]:
        inputs.append({"path": x, "sha256": bh.sha256_file(os.path.join(rjb, x))})
    rocjitsu_inputs = sorted((i["path"], i["sha256"]) for i in inputs
                             if not os.path.basename(i["path"]).startswith(("libgtest", "libgmock")))
    build_id = hashlib.sha256("".join(f"{p} {h}\n" for p, h in rocjitsu_inputs).encode()).hexdigest()
    record = {
        "rjb": rjb,
        "compiler": compiler,
        "compile_flags": cflags,
        "link_flags": link_flags,
        "link_flags_dropped": dropped,
        "link_libraries": link_libraries,
        "linked_inputs": len(inputs),
        "rocjitsu_build_id": build_id,
        "harness_source_sha256": bh.sha256_file(a.source),
        "harness_binary_sha256": bh.sha256_file(exe),
        "levela": levela,
        "inputs": sorted(inputs, key=lambda i: i["path"]),
    }
    with open(os.path.join(out, "build.json"), "w") as f:
        json.dump(record, f, indent=1, sort_keys=True)
        f.write("\n")
    print(f"built {exe}  rocjitsu_build_id={build_id}  inputs={len(inputs)}")


if __name__ == "__main__":
    main()
