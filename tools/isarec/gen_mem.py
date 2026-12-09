#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""O1 memory oracle corpus, per architecture (docs/memory_oracle.md): generate, manifest, check.

  gen_mem.py [--arch cdna4|cdna5] CMD [OPTIONS]      (default --arch cdna4)

CMD and OPTIONS are the architecture generator's (run, check, fixtures, check-results, plan,
digest):

  cdna4  tools/isarec/gen_mem_cdna4.py, the gfx950 memory corpus
         (inventory/isa/cdna4/o1_mem_manifest.json, oracle/isarec/fixtures/mem,
         oracle/isarec/records_mem). It is the pre-Phase-8 gen_mem.py byte for byte; its identity
         field `generator.gen_mem.py` hashes that file, so the committed cdna4 memory manifests,
         fixtures and records keep their identity (cdna4 is frozen).
  cdna5  tools/isarec/gen_mem_cdna5.py, the gfx1250 memory corpus
         (inventory/isa/cdna5/o1_mem_manifest.json, oracle/isarec/fixtures/cdna5/mem,
         oracle/isarec/records_mem_cdna5).

Imported as a module, gen_mem.py exposes the cdna4 generator's attributes.
"""

import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
GENERATORS = {"cdna4": "gen_mem_cdna4.py", "cdna5": "gen_mem_cdna5.py"}


def load(arch):
    """The generator module of @p arch. The cdna4 generator hashes itself (not this dispatcher)
    as its identity's `gen_mem.py`."""
    name = GENERATORS[arch]
    spec = importlib.util.spec_from_file_location(f"isarec_{name[:-3]}", os.path.join(HERE, name))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    if arch == "cdna4":
        mod.GENERATOR = "tools/isarec/" + name
    return mod


def split_arch(argv):
    """(arch, argv without --arch)."""
    arch, rest, i = "cdna4", [], 0
    while i < len(argv):
        a = argv[i]
        if a == "--arch" and i + 1 < len(argv):
            arch, i = argv[i + 1], i + 2
            continue
        if a.startswith("--arch="):
            arch, i = a.split("=", 1)[1], i + 1
            continue
        rest.append(a)
        i += 1
    if arch not in GENERATORS:
        sys.exit(f"gen_mem.py: unknown --arch {arch} (one of {', '.join(GENERATORS)})")
    return arch, rest


if __name__ == "__main__":
    arch, rest = split_arch(sys.argv[1:])
    sys.argv = [sys.argv[0]] + rest
    load(arch).main()
else:
    globals().update({k: v for k, v in vars(load("cdna4")).items() if not k.startswith("__")})
