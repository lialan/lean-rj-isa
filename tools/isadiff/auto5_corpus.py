#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Build the gfx1250 region pairs of the automated-proof corpus (docs/auto.md).

Each pair under oracle/isadiff/cdna5/auto/corpus/<name>.json lists the old and new instruction
bodies of a gfx1250 function (C calling convention; the `s_set_pc_i64` return is added here, no
`s_wait_*` prologue: a wait is not a plain issue, so it would end every proof at the region's
context instruction). The script writes old.s/new.s, runs

  rj_isa_diff analyze --target gfx1250 --wave-size 32 --calling-convention c --return-vgprs R
      --entry-sgprs S --entry-vgprs N --function-mode 0xf0 --context 1
  rj_isa_diff test --seed 1 [--strict-nan when the pair asks for it]

(R, S, N: the pair's `return_vgprs`, `entry_sgprs`, `entry_vgprs`, default 1, 3, 2) and keeps
case.json/results.json under oracle/isadiff/cdna5/auto/<name>/ (with the .s inputs).
Run on nod:

  auto5_corpus.py --tool DIR --llvm-bin DIR [--only NAME ...]

--tool holds rj_isa_diff (the isadiff-bot tool build), --llvm-bin an llvm-mc that assembles
gfx1250 with ld.lld and llvm-objcopy.
"""

import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CORPUS = ROOT / "oracle/isadiff/cdna5/auto/corpus"
OUT = ROOT / "oracle/isadiff/cdna5/auto"

PROLOGUE = ""
EPILOGUE = "\ts_set_pc_i64 s[30:31]\n"


def asm(body):
    lines = "".join(f"\t{line}\n" for line in body)
    return ("\t.amdgcn_target \"amdgcn-amd-amdhsa--gfx1250\"\n\t.text\n\t.globl\tf\n"
            "\t.p2align\t7\n\t.type\tf,@function\nf:\n" + PROLOGUE + lines + EPILOGUE +
            ".Lfunc_end0:\n\t.size\tf, .Lfunc_end0-f\n")


def run(cmd):
    p = subprocess.run(cmd, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def build(spec, tool, llvm_bin):
    name = spec["name"]
    dest = OUT / name
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        (t / "old.s").write_text(asm(spec["old"]))
        (t / "new.s").write_text(asm(spec["new"]))
        rc, out = run([str(tool / "rj_isa_diff"), "analyze", "--old", str(t / "old.s"),
                       "--new", str(t / "new.s"), "--out", str(t / "case"),
                       "--llvm-bin", str(llvm_bin), "--target", "gfx1250", "--wave-size", "32",
                       "--calling-convention", "c", "--return-vgprs",
                       str(spec.get("return_vgprs", 1)), "--entry-sgprs",
                       str(spec.get("entry_sgprs", 3)),
                       "--entry-vgprs", str(spec.get("entry_vgprs", 2)), "--function-mode",
                       "0xf0", "--context", "1", "--kernel", "f"])
        if not (t / "case/case.json").exists():
            return f"{name}: analyze rc={rc}: {out.strip()[-300:]}"
        rc2, out2 = run([str(tool / "rj_isa_diff"), "test", "--case", str(t / "case"),
                         "--seed", "1"] + (["--strict-nan"] if spec.get("strict_nan") else []))
        if dest.exists():
            shutil.rmtree(dest)
        dest.mkdir(parents=True)
        for f in ("case.json", "results.json"):
            if (t / "case" / f).exists():
                shutil.copy(t / "case" / f, dest / f)
        shutil.copy(t / "old.s", dest / "old.s")
        shutil.copy(t / "new.s", dest / "new.s")
        last = (out2.strip().splitlines() or [""])[-1]
        return f"{name}: analyze rc={rc}, test rc={rc2}: {last[:200]}"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--tool", required=True)
    ap.add_argument("--llvm-bin", required=True)
    ap.add_argument("--only", nargs="*")
    a = ap.parse_args(argv)
    for f in sorted(CORPUS.glob("*.json")):
        spec = json.loads(f.read_text())
        if a.only and spec["name"] not in a.only:
            continue
        print(build(spec, Path(a.tool), Path(a.llvm_bin)), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
