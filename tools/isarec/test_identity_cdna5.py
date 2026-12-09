#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Self-test of the cdna5 O1 corpus identity checks (tools/isarec/gen_cdna5.py) on the committed
fixtures (oracle/isarec/fixtures/cdna5).

Every case copies what gen_cdna5.py hashes into a temporary tree, applies one violation there and
requires the check to fail with the expected message; the untouched copy must pass first:

  1. an input field changes (one cdna5 forms.jsonl field)     -> check: identity changed: inputs
  2. a record is replaced, record count unchanged              -> check: shard sha256 differs
  3. a shard is removed                                        -> check: missing shard
  4. results are reused after a comparator option change       -> check-results and check fail
  5. a budget file changes                                     -> check: identity changed:
                                                                  generator.plan_sha256

Usage: test_identity_cdna5.py   (run on nod; RJB and ISAREC_CDNA5_BUILD as for gen_cdna5.py)
"""

import gzip
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.realpath(os.path.join(HERE, "..", ".."))
FIX = "oracle/isarec/fixtures/cdna5"
COPY = [
    "inventory/isa/cdna5/forms.jsonl",
    "inventory/isa/cdna5/execspec.jsonl",
    "tools/isarec/gen_cdna5.py",
    "tools/isarec/budgets/cdna5",
    "tools/baseline/build_harness.py",
    "oracle/isarec/src/cdna5",
    "oracle/isarec/comparator_cdna5.json",
    FIX,
]


def make_tree():
    tree = tempfile.mkdtemp(prefix="isarec5-identity-")
    for p in COPY:
        src, dst = os.path.join(REPO, p), os.path.join(tree, p)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        if os.path.isdir(src):
            shutil.copytree(src, dst, ignore=shutil.ignore_patterns("__pycache__"))
        else:
            shutil.copy2(src, dst)
    return tree


def gen(tree, *args):
    r = subprocess.run([sys.executable, "-I", os.path.join(tree, "tools/isarec/gen_cdna5.py"),
                        *args, "--root", tree], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def check(tree):
    return gen(tree, "check", "--manifest", os.path.join(tree, FIX, "manifest.json"),
               "--records", os.path.join(tree, FIX))


def results_file(tree, identity):
    path = os.path.join(tree, "results.json")
    with open(path, "w") as f:
        json.dump({"results_identity": identity}, f)
    return path


def check_results(tree, path):
    return gen(tree, "check-results", path, "--manifest", os.path.join(tree, FIX, "manifest.json"))


def first_shard(tree):
    m = json.load(open(os.path.join(tree, FIX, "manifest.json")))
    return os.path.join(tree, FIX, m["shards"][0]["path"]), m


def violate_input(tree):
    p = os.path.join(tree, "inventory/isa/cdna5/forms.jsonl")
    lines = open(p).read().splitlines(True)
    rec = json.loads(lines[0])
    rec["mnemonic"] = rec["mnemonic"] + "_CHANGED"
    lines[0] = json.dumps(rec) + "\n"
    open(p, "w").write("".join(lines))


def violate_record(tree):
    p, _m = first_shard(tree)
    lines = gzip.open(p, "rt").read().splitlines(True)
    rec = json.loads(lines[0])
    rec["post"]["frame"]["pc"] = "0x0000000000100004" if rec["post"]["frame"]["pc"] != \
        "0x0000000000100004" else "0x0000000000100008"
    lines[0] = json.dumps(rec, separators=(",", ":")) + "\n"
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, mtime=0) as g:
        g.write("".join(lines).encode())
    open(p, "wb").write(buf.getvalue())


def violate_shard(tree):
    p, _m = first_shard(tree)
    os.remove(p)


def violate_budget(tree):
    p = os.path.join(tree, "tools/isarec/budgets/cdna5/gate.json")
    t = json.load(open(p))
    t.pop(sorted(t, key=int)[0])
    json.dump(t, open(p, "w"), indent=1)


def main():
    failures = []
    base = make_tree()
    try:
        code, out = check(base)
        if code != 0:
            sys.exit(f"test_identity_cdna5: the untouched fixtures do not pass:\n{out}")
        m = json.load(open(os.path.join(base, FIX, "manifest.json")))
        code, out = check_results(base, results_file(base, m["results_identity"]))
        if code != 0:
            sys.exit(f"test_identity_cdna5: current results are refused:\n{out}")
    finally:
        shutil.rmtree(base, ignore_errors=True)

    cases = [
        ("input field changed", violate_input, check, "identity changed: inputs"),
        ("record replaced, same count", violate_record, check, "sha256 differs"),
        ("shard removed", violate_shard, check, "missing shard"),
        ("budget changed", violate_budget, check, "identity changed: generator.plan_sha256"),
    ]
    for name, violate, run, want in cases:
        tree = make_tree()
        try:
            violate(tree)
            code, out = run(tree)
            ok = code != 0 and want in out
            first = out.strip().splitlines()[0] if out.strip() else ""
            print(f"{'ok  ' if ok else 'FAIL'} {name}: exit {code}; {first}")
            if not ok:
                failures.append(name)
        finally:
            shutil.rmtree(tree, ignore_errors=True)

    tree = make_tree()
    try:
        m = json.load(open(os.path.join(tree, FIX, "manifest.json")))
        res = results_file(tree, m["results_identity"])
        cp = os.path.join(tree, "oracle/isarec/comparator_cdna5.json")
        c = json.load(open(cp))
        c["exact_modes"] = sorted(set(c["exact_modes"]) | {1})
        json.dump(c, open(cp, "w"), indent=1)
        code_r, out_r = check_results(tree, res)
        code_c, out_c = check(tree)
        ok = code_r != 0 and "results identity" in out_r and code_c != 0 and \
            "comparator options changed" in out_c
        print(f"{'ok  ' if ok else 'FAIL'} results reused after comparator change: "
              f"check-results exit {code_r}, check exit {code_c}")
        if not ok:
            failures.append("comparator change")
    finally:
        shutil.rmtree(tree, ignore_errors=True)

    if failures:
        sys.exit(f"test_identity_cdna5: violations not detected: {failures}")
    print("test_identity_cdna5: all five violations detected")


if __name__ == "__main__":
    main()
