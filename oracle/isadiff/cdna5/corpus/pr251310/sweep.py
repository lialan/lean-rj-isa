#!/usr/bin/env python3
"""Compile the PR's four test files (head tree) with llc-before and llc-after for gfx1250 and
gfx950, SelectionDAG and GlobalISel, and list the functions whose body differs.

Usage: sweep.py LLC_DIR OUT_DIR
Writes OUT/ir/*.ll, OUT/asm/<mcpu>/<sel>/<before|after>/<file>.s, OUT/diff.json, OUT/diff.txt.
Functions llc rejects (i64 amdgcn.[su]bfe in SelectionDAG, amdgpu_ps on HSA) are dropped from a
filtered copy of the IR (OUT/ir/<file>.<mcpu>-<sel>.filtered.ll) and listed with llc's reason.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

HEAD = "eaacf882675069e5ea2c4540957f46799df4e9c2"
FILES = {
    "sbfe.ll": "llvm/test/CodeGen/AMDGPU/llvm.amdgcn.sbfe.ll",
    "ubfe.ll": "llvm/test/CodeGen/AMDGPU/llvm.amdgcn.ubfe.ll",
    "gisel_sbfe.ll": "llvm/test/CodeGen/AMDGPU/GlobalISel/llvm.amdgcn.sbfe.ll",
    "gisel_ubfe.ll": "llvm/test/CodeGen/AMDGPU/GlobalISel/llvm.amdgcn.ubfe.ll",
}
MCPUS = ["gfx1250", "gfx950"]
SELS = {"sdag": [], "gisel": ["-global-isel"]}


def bodies(text):
    """Function name -> list of instruction/label lines (comments and blank lines dropped)."""
    out = {}
    cur = None
    for raw in text.splitlines():
        line = raw.split(";", 1)[0].rstrip()
        m = re.match(r"^([A-Za-z_.$][\w.$]*):", line)
        if cur is None:
            if m and not m.group(1).startswith("."):
                cur = m.group(1)
                out[cur] = []
            continue
        if m and m.group(1).startswith(".Lfunc_end"):
            cur = None
            continue
        s = line.strip()
        if not s or (s.startswith(".") and not s.endswith(":")):
            continue
        out[cur].append(s)
    return out


def drop_functions(text, names):
    """The IR without the definitions of `names` (each `define ... {` up to its closing `}`)."""
    out, skip = [], False
    for line in text.splitlines(keepends=True):
        m = re.match(r"^define\b.*?@([\w.$]+)\(", line)
        if m and m.group(1) in names:
            skip = True
        if not skip:
            out.append(line)
        elif line.startswith("}"):
            skip = False
    return "".join(out)


def compile_pair(llc_dir, ir, stem, mcpu, flags, d):
    per = {}
    for side in ("before", "after"):
        dd = d / side
        dd.mkdir(parents=True, exist_ok=True)
        s = dd / (stem + ".s")
        cmd = [str(llc_dir / f"llc-{side}"), "-mtriple=amdgcn-amd-amdhsa", f"-mcpu={mcpu}",
               *flags, str(ir), "-o", str(s)]
        p = subprocess.run(cmd, capture_output=True, text=True)
        per[side] = {"error": p.stderr} if p.returncode != 0 else bodies(s.read_text())
    return per


def main():
    llc_dir, out = Path(sys.argv[1]), Path(sys.argv[2])
    (out / "ir").mkdir(parents=True, exist_ok=True)
    for name, path in FILES.items():
        text = subprocess.run(["git", "-C", str(Path.home() / "llvm-project"), "show",
                               f"{HEAD}:{path}"], check=True, capture_output=True,
                              text=True).stdout
        (out / "ir" / name).write_text(text)
    result = {}
    lines = []
    for mcpu in MCPUS:
        for sel, flags in SELS.items():
            key = f"{mcpu}/{sel}"
            result[key] = {}
            for name in FILES:
                stem = name[:-3]
                d = out / "asm" / mcpu / sel
                ir = out / "ir" / name
                per = compile_pair(llc_dir, ir, stem, mcpu, flags, d)
                rejected = {}
                if "error" in per["before"] or "error" in per["after"]:
                    for side in per:
                        for f, why in re.findall(r"in function (\S+) [^:]*: (.*)",
                                                 per[side].get("error", "")):
                            rejected.setdefault(f, set()).add(why.strip())
                    if rejected:
                        fir = out / "ir" / f"{stem}.{mcpu}-{sel}.filtered.ll"
                        fir.write_text(drop_functions(ir.read_text(), set(rejected)))
                        per = compile_pair(llc_dir, fir, stem, mcpu, flags, d)
                if "error" in per["before"] or "error" in per["after"]:
                    result[key][name] = {"error": [per[x]["error"][-2000:] for x in per
                                                   if "error" in per[x]]}
                    lines.append(f"{key} {name}: llc error")
                    continue
                b, a = per["before"], per["after"]
                diff = sorted(f for f in a if b.get(f) != a.get(f))
                result[key][name] = {"functions": len(a), "differ": diff,
                                     "rejected": {f: sorted(w) for f, w in rejected.items()}}
                lines.append(f"{key} {name}: {len(a)} functions compiled, {len(diff)} differ: "
                             + " ".join(diff))
                for f, w in sorted(rejected.items()):
                    lines.append(f"  (not compiled: {f}: {'; '.join(sorted(w))})")
                for f in diff:
                    lines.append(f"  - {f}")
                    lines.append("    before: " + " | ".join(b.get(f, ["<missing>"])))
                    lines.append("    after:  " + " | ".join(a.get(f, ["<missing>"])))
    (out / "diff.json").write_text(json.dumps(result, indent=1) + "\n")
    (out / "diff.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


main()
