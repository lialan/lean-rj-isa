#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O2 region oracle corpus (docs/machine.md, "O2 region oracle"): the per-architecture generators.

  gen.py [--arch cdna4|cdna5] CMD ...   CMD of tools/region/gen_<arch>.py (default cdna4)
  gen.py same-cdna4 [--fixtures]        re-record the cdna4 corpus (or the fixtures) into a
                                        temporary directory and require every shard to be byte
                                        for byte the committed manifest's (sha256) and the
                                        manifest identity to be the tree's

cdna4 (gfx950, wave64) is tools/region/gen_cdna4.py: the generator this file was before the cdna5
corpus, byte for byte, with the same commands, files and identity. Its identity hashes
gen_cdna4.py (so the committed cdna4 manifests, records and fixtures are unchanged); this file routes
commands and checks replay counts outside both generator identities. cdna5 (gfx1250, wave32) is
tools/region/gen_cdna5.py.

Imported as a module (tools/v6_report.py), this file is the cdna4 generator: it exposes
gen_cdna4's names, with GENERATOR = tools/region/gen_cdna4.py.
"""

import argparse
import collections
import gzip
import importlib.util
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ARCHES = ("cdna4", "cdna5")


def load(arch):
    spec = importlib.util.spec_from_file_location(f"o2gen_{arch}",
                                                  os.path.join(HERE, f"gen_{arch}.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    if arch == "cdna4":
        mod.GENERATOR = "tools/region/gen_cdna4.py"
    return mod


_cdna4 = load("cdna4")
globals().update({k: v for k, v in vars(_cdna4).items() if not k.startswith("__")})


def same_cdna4(fixtures):
    """Re-record every shard of the committed cdna4 manifest with the cdna4 recorder build and
    compare it byte for byte (the gzip bytes' sha256, as `gen.py run` writes them)."""
    g = _cdna4
    root = g.REPO
    rec_dir, man = g.paths(fixtures)
    m = json.load(open(os.path.join(root, man)))
    ident, corpus_id = g.corpus_identity(root, fixtures)
    bad = []
    if m["identity"] != ident or m["corpus_identity"] != corpus_id:
        bad.append(f"{man}: identity differs from the tree "
                   f"{[k for k in ident if m['identity'].get(k) != ident[k]]}")
    if not g.load_build(root):
        g.die(f"no cdna4 recorder build for these sources in {g.build_dir()}")
    _mod, cs = g.cases(root, fixtures)
    with tempfile.TemporaryDirectory() as tmp:
        for k, s in enumerate(m["shards"]):
            sel = [c for c in cs if c["region"] in s["regions"]]
            cpath = os.path.join(tmp, f"cases-{k}.jsonl")
            rpath = os.path.join(tmp, f"rec-{k}.jsonl")
            with open(cpath, "w") as f:
                for c in sel:
                    f.write(json.dumps(c, separators=(",", ":")) + "\n")
            subprocess.run([os.path.join(g.build_dir(), "isarec"), cpath, "--corpus",
                            m["corpus_identity"], "-o", rpath], check=True)
            gz = g.gzip_bytes(open(rpath, "rb").read())
            if g.sha256_bytes(gz) != s["sha256"]:
                bad.append(f"shard {s['path']} differs from {man}")
    if bad:
        g.die("; ".join(bad))
    print(f"ok: the {len(m['shards'])} cdna4 {'fixture' if fixtures else 'corpus'} shards "
          f"({m['totals']['records']} records) re-record byte for byte ({man})")


def result_problems(arch, m, records, r):
    """Reconcile replay counts with the controls in the manifest's shards."""
    if not isinstance(r, dict) or any(r.get(k) != m[k] for k in
                                     ("results_identity", "corpus_identity")):
        return ["replay identity differs from manifest"]
    verdicts = ["pass"] if arch == "cdna4" else ["pass", "pending", "decided_gaps"]
    fields = verdicts + (["records"] if arch == "cdna4" else ["records", "pending_steps"])
    if any(type(r.get(k)) is not int or r[k] < 0 for k in fields):
        return ["missing or invalid replay counts"]
    sizes = collections.Counter(x["region"] for x in records)
    outcomes = collections.Counter(x["outcome"] for x in records)
    controls = {x["control"]: x["region"] for x in records}
    if (len(controls) != len(records) or r["records"] != len(records)
            or r["records"] != m["totals"]["records"] or r.get("problems") != []
            or r.get("outcomes") != dict(outcomes)
            or any(type(n) is not int for n in r["outcomes"].values())):
        return ["replay records, outcomes or problems disagree with corpus"]
    fail = r.get("fail")
    if (not isinstance(fail, list) or any(not isinstance(x, str) or x not in controls for x in fail)
            or len(set(fail)) != len(fail)):
        return ["missing or invalid failing controls"]
    failures = collections.Counter(controls[x] for x in fail)
    regions = r.get("regions")
    if not isinstance(regions, dict) or set(regions) != set(sizes):
        return ["replay regions differ from corpus"]
    totals = collections.Counter()
    for region, counts in regions.items():
        if (not isinstance(counts, dict) or any(type(n) is not int or n <= 0 for n in counts.values())
                or sum(counts.values()) != sizes[region]):
            return [f"{region}: inconsistent replay counts"]
        for tag, n in counts.items():
            if tag in ("error", "fail", "gap"):
                failures[region] -= n
            elif tag == "pass":
                totals["pass"] += n
            elif arch == "cdna5" and tag == "gap-decided":
                totals["decided_gaps"] += n
            elif arch == "cdna5" and tag.startswith("pending: "):
                totals["pending"] += n
            else:
                return [f"{region}: unknown replay verdict {tag}"]
    if any(failures.values()) or any(totals[k] != r[k] for k in verdicts):
        return ["regional verdicts disagree with failing controls or global totals"]
    return []


def check_results(mod, arch, fixtures, results):
    rec_dir, man = mod.paths(fixtures)
    with open(os.path.join(mod.REPO, man)) as f:
        m = json.load(f)
    records = []
    for shard in m["shards"]:
        with gzip.open(os.path.join(mod.REPO, rec_dir, shard["path"]), "rt") as f:
            records.extend(json.loads(line) for line in f if line.strip())
    with open(results) as f:
        bad = result_problems(arch, m, records, json.load(f))
    if bad:
        mod.die("; ".join(bad))
    mod.cmd_check_results(mod.REPO, fixtures, results)


def main():
    argv = sys.argv[1:]
    arch = "cdna4"
    rest = []
    i = 0
    while i < len(argv):
        if argv[i] == "--arch" and i + 1 < len(argv):
            arch = argv[i + 1]
            i += 2
        elif argv[i].startswith("--arch="):
            arch = argv[i][len("--arch="):]
            i += 1
        else:
            rest.append(argv[i])
            i += 1
    if arch not in ARCHES:
        print(f"gen.py: unknown --arch {arch} (one of {', '.join(ARCHES)})", file=sys.stderr)
        sys.exit(2)
    if rest[:1] == ["same-cdna4"]:
        if arch != "cdna4" or rest[1:] not in ([], ["--fixtures"]):
            print("usage: gen.py same-cdna4 [--fixtures]", file=sys.stderr)
            sys.exit(2)
        same_cdna4(rest[1:] == ["--fixtures"])
        return
    mod = _cdna4 if arch == "cdna4" else load(arch)
    if rest[:1] == ["check-results"]:
        ap = argparse.ArgumentParser()
        ap.add_argument("results")
        ap.add_argument("--fixtures", action="store_true")
        args = ap.parse_args(rest[1:])
        return check_results(mod, arch, args.fixtures, args.results)
    sys.argv = [sys.argv[0]] + rest
    mod.main()


if __name__ == "__main__":
    main()
