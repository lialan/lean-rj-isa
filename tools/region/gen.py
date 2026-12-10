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
gen_cdna4.py (so the committed cdna4 manifests, records and fixtures are unchanged); this file only
routes and is in neither architecture's identity. cdna5 (gfx1250, wave32) is
tools/region/gen_cdna5.py.

Imported as a module (tools/v6_report.py), this file is the cdna4 generator: it exposes
gen_cdna4's names, with GENERATOR = tools/region/gen_cdna4.py.
"""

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
    sys.argv = [sys.argv[0]] + rest
    mod.main()


if __name__ == "__main__":
    main()
