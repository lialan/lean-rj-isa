#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Which gfx1250 VINT classes the automated region proofs cover (docs/auto.md).

Every VINT class (inventory/isa/cdna5/families.json) is listed in
oracle/isadiff/cdna5/auto/coverage.json, covered or excluded with a reason. A class whose
descriptor shape has an issue family (unary, binary, ternary: `RjIsa.Logic.Cdna5.Auto.Vint`,
`RjIsa.Logic.Cdna5.Auto.Ternary`; permlane16; the empty body) gets one sample instruction
(`v1` written from `v2`, `v3`, `v4`; permlane16 selectors `s3`, `s4`; V_BITOP3_B32 with a truth
table), assembled by llvm-mc; the describe helper decodes the samples, tools/isadiff/auto5.py
picks each one's family lemma exactly as for a corpus pair (or refuses it, the refusal being the
class's reason), and RjIsa/Logic/Export/Cdna5/Auto/Smoke.lean states and proves the sample's
`InstOk`. A class is covered when its instance elaborates. Other shapes are excluded by shape.

  auto5_cover.py gen --llvm-bin DIR    assemble the samples, describe, elaborate the instances,
                                       write coverage.json and Smoke.lean
  auto5_cover.py check                 from the samples recorded in coverage.json (no llvm-mc):
                                       describe again and compare coverage.json and Smoke.lean
                                       with a regeneration (scripts/ci_auto5.sh builds Smoke)
"""

import argparse
import collections
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import auto5  # noqa: E402

COVERAGE = ROOT / "oracle/isadiff/cdna5/auto/coverage.json"
SMOKE = ROOT / "RjIsa/Logic/Export/Cdna5/Auto/Smoke.lean"
FAMILIES = ROOT / "inventory/isa/cdna5/families.json"
FORMS = ROOT / "inventory/isa/cdna5/forms.jsonl"
GEN = ROOT / "RjIsa/Exec/Families/Cdna5/Gen"
SPEC_FILES = ("VintAlu", "VintCmpVop3", "VintCmpVopc")

# The lane-wise shapes: a class is an eligible same-shape class when its shape is one of these
# and its sample reads and writes whole 32-bit VGPRs (every byte selection 0xF).
LANEWISE = ("unary", "binary", "ternary")
# Sample operands per descriptor shape with an issue family.
OPERANDS = {"unary": "v1, v2", "binary": "v1, v2, v3", "ternary": "v1, v2, v3, v4",
            "permlane16": "v1, v2, s3, s4", "nop": ""}
# Sample operands and extra syntax per class mnemonic, where the shape's differ.
OPERANDS_MN = {"V_PERMLANE16_VAR_B32": "v1, v2, v3", "V_PERMLANEX16_VAR_B32": "v1, v2, v3"}
EXTRA = {"V_BITOP3_B32": " bitop3:0x6c"}

# Shapes without an issue family yet, and why.
EXCLUDED = {
    "cmp": "integer compare: writes a lane mask to VCC or an SGPR pair (compare/select family, "
           "step 2)",
    "fcmp": "float compare: writes a lane mask to VCC or an SGPR pair and the FP status "
            "(compare/select family, step 2)",
    "carry": "carry arithmetic: writes the carry-out lane mask (compare/select family, step 2)",
    "cndmask": "reads a lane mask condition from VCC or an SGPR pair (compare/select family, "
               "step 2)",
    "int16": "16-bit operands (True16 halves, op_sel); the lane-wise families read and write "
             "whole 32-bit VGPRs",
    "binary64": "64-bit operands (VGPR pairs)",
    "shift64": "64-bit operands (VGPR pairs)",
    "shiftAdd64": "64-bit operands (VGPR pairs)",
    "mad64": "64-bit result (VGPR pair) and a carry-out lane mask",
    "mad64nc": "64-bit result (VGPR pair)",
    "pairMove": "64-bit operands (VGPR pairs)",
    "qsad": "64-bit and multi-VGPR operands (VGPR pairs, quads)",
    "packedPerm": "multi-VGPR operands (VGPR pairs)",
    "permlane64": "cross-lane: reads the other half of the wave",
    "groupPerm": "cross-lane: reads lanes chosen by a selector VGPR",
    "permlaneIdx": "cross-lane: reads lanes chosen by a selector VGPR",
    "permlaneSwap": "cross-lane: writes two VGPRs from swapped lane halves",
    "swap": "writes two VGPRs",
    "readLane": "cross-lane: writes an SGPR from one lane",
    "writeLane": "writes one lane chosen by an SGPR",
    "dsPermute": "cross-lane: LDS permute (addresses per lane)",
    "dsSwizzle": "cross-lane: LDS swizzle",
    "movrel": "M0-relative VGPR operands",
    "swaprel": "M0-relative VGPR operands, writes two VGPRs",
}


class Error(Exception):
    pass


def vint_classes():
    """[(class id, mnemonic, encoding, shape constructor)] of every VINT class."""
    fam = json.loads(FAMILIES.read_text())["classes"]
    ids = sorted(int(k) for k, v in fam.items() if v == "VINT")
    forms = {}
    for line in FORMS.read_text().splitlines():
        d = json.loads(line)
        forms[d["id"]] = d
    shapes = {}
    for f in SPEC_FILES:
        text = (GEN / f"{f}.lean").read_text()
        for m in re.finditer(r"^def c(\d+) : Spec where\n(.*?)(?=^def |\Z)", text, re.S | re.M):
            sh = re.search(r"shape := \.(\w+)", m.group(2))
            shapes[int(m.group(1))] = sh.group(1) if sh else None
    missing = [i for i in ids if i not in shapes or shapes[i] is None]
    if missing:
        raise Error(f"no descriptor shape for VINT classes {missing[:10]}")
    return [(i, forms[i]["mnemonic"], forms[i]["encoding"], shapes[i]) for i in ids]


def sample_asms(mn, enc, shape):
    """Spellings of a class's sample: 32-bit VGPRs, then 16-bit low halves for the destination,
    the sources or both (the True16 forms)."""
    suffix = "_e32" if enc in ("VOP1", "VOP2") else "_e64"
    ops = OPERANDS_MN.get(mn, OPERANDS[shape])
    ops = ops.split(", ") if ops else []
    half = lambda xs: [x + ".l" if x.startswith("v") else x for x in xs]
    variants = [ops]
    if ops:
        variants += [half(ops[:1]) + ops[1:], ops[:1] + half(ops[1:]), half(ops)]
    return [f"{mn.lower()}{suffix}{' ' + ', '.join(v) if v else ''}{EXTRA.get(mn, '')}"
            for v in variants]


def assemble_any(llvm_bin, asms):
    """(asm, words) of the first spelling llvm-mc assembles."""
    errs = []
    for asm in asms:
        try:
            return asm, assemble(llvm_bin, asm)
        except Error as ex:
            errs.append(str(ex))
    raise Error("; ".join(errs[:1]))


def assemble(llvm_bin, asm):
    """The 32-bit words of one instruction (llvm-mc -show-encoding)."""
    p = subprocess.run([str(Path(llvm_bin) / "llvm-mc"), "-arch=amdgcn", "-mcpu=gfx1250",
                        "-show-encoding"], input=asm + "\n", capture_output=True, text=True)
    m = re.search(r"encoding: \[([^\]]*)\]", p.stdout)
    if p.returncode != 0 or not m:
        raise Error(f"llvm-mc: {asm}: {(p.stderr or p.stdout).strip()[:200]}")
    bs = [int(x, 16) for x in m.group(1).split(",")]
    return [f"0x{int.from_bytes(bytes(bs[j:j + 4]), 'little'):08x}" for j in range(0, len(bs), 4)]


def describe_samples(rows):
    """{class id: describe object} for the sampled classes (one describe run)."""
    words, start = [], {}
    for r in rows:
        if "words" not in r:
            continue
        start[len(words)] = r["cls"]
        words += [int(w, 16) for w in r["words"]]
    out = {}
    for i in auto5.describe(words):
        cls = start.get(i["k"])
        if cls is None:
            raise Error(f"describe: instruction at word {i['k']} is not a sample start")
        if "error" in i or i.get("cls") != cls:
            raise Error(f"describe: the sample of class {cls} decodes as {i}")
        out[cls] = i
    return out


def classify(rows, desc):
    """Each sampled class's (writes, proof) or reason; family names for the report."""
    for r in rows:
        if "words" not in r:
            continue
        i = dict(desc[r["cls"]], k=0)
        r["bytes"] = ((i.get("vint") or {}).get("mods") or {}).get("bytes")
        try:
            w, proof, _ = auto5.family(i, r["asm"], "sample")
        except auto5.Fail as ex:
            r.update(status="excluded", reason=str(ex).split(": ", 1)[-1])
            continue
        r.update(status="covered", family=w.strip("()").split()[0], n=i["n"],
                 writes=w, proof=proof)


def smoke_text(rows):
    thms = []
    for r in rows:
        if r.get("status") != "covered":
            continue
        code = "#[" + ", ".join(f"0x{int(w, 16):x}#32" for w in r["words"]) + "]"
        stmt = auto5.fill(f"InstOk b {code} 0 {r['n']} {r['writes']}", 4, 6)
        thms.append(f"/-- `{r['asm']}` (class {r['cls']}, {r['mnemonic']} {r['encoding']}) -/\n"
                    f"theorem c{r['cls']} (b : BitVec 64) :\n{stmt} :=\n"
                    f"{auto5.fill(r['proof'])}\n")
    body = "\n".join(thms)
    return f"""-- SPDX-License-Identifier: MIT
-- Generated by tools/isadiff/auto5_cover.py; do not edit.
import RjIsa.Logic.Export.Cdna5.Auto.Adapt
import RjIsa.Logic.Cdna5.Auto.Tactic

/-!
# Automated region proofs on gfx1250: one instance per covered VINT class

For every VINT class oracle/isadiff/cdna5/auto/coverage.json lists as covered, the `InstOk` of
its sample instruction, proved by the family lemma tools/isadiff/auto5.py picks for it in a
corpus pair.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace RjIsa.Logic.Export.Cdna5.Auto.Smoke

open RjIsa RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Export.Cdna5.Auto

{body}
end RjIsa.Logic.Export.Cdna5.Auto.Smoke
"""


def coverage_json(classes, rows):
    by = {r["cls"]: r for r in rows}
    out, fams, total = [], collections.Counter(), collections.Counter()
    eligible = collections.Counter()
    for cls, mn, enc, shape in classes:
        r = by.get(cls)
        e = {"cls": cls, "mnemonic": mn, "encoding": enc, "shape": shape}
        if r is None:
            e.update(status="excluded", reason=EXCLUDED.get(shape, f"no issue family for {shape}"))
        elif "words" not in r:
            e.update(status="excluded", reason=r["reason"])
        else:
            e.update(asm=r["asm"], words=r["words"], status=r["status"])
            e["eligible"] = shape in LANEWISE and r.get("bytes") == [15, 15]
            eligible[e["status"]] += e["eligible"]
            if r["status"] == "covered":
                e["family"] = r["family"]
                fams[r["family"]] += 1
            else:
                e["reason"] = r["reason"]
        total[e["status"]] += 1
        out.append(e)
    return {"generated_by": "tools/isadiff/auto5_cover.py", "vint_classes": len(classes),
            "covered": total["covered"], "excluded": total["excluded"],
            "eligible_same_shape": eligible["covered"] + eligible["excluded"],
            "eligible_same_shape_covered": eligible["covered"],
            "covered_by_family": dict(sorted(fams.items())), "classes": out}


def sampled(classes, recorded=None, llvm_bin=None, reasons=None):
    """The sample rows of the classes with an issue family: assembled, or as recorded."""
    rows = []
    for cls, mn, enc, shape in classes:
        if shape not in OPERANDS:
            continue
        if recorded is not None:
            if cls not in recorded:
                raise Error(f"coverage.json has no sample for class {cls}")
            if recorded[cls] is None:
                rows.append({"cls": cls, "mnemonic": mn, "encoding": enc, "shape": shape,
                             "status": "excluded", "reason": reasons[cls]})
                continue
            asm, words = recorded[cls]
        else:
            try:
                asm, words = assemble_any(llvm_bin, sample_asms(mn, enc, shape))
            except Error as ex:
                rows.append({"cls": cls, "mnemonic": mn, "encoding": enc, "shape": shape,
                             "status": "excluded", "reason": f"no sample instruction ({ex})"})
                continue
        rows.append({"cls": cls, "mnemonic": mn, "encoding": enc, "shape": shape, "asm": asm,
                     "words": words})
    return rows


def failing_theorems(out):
    """{class id: first error} of an elaboration of Smoke.lean."""
    bad = {}
    text = SMOKE.read_text().split("\n")
    for m in re.finditer(r":(\d+):\d+: error: (.*?)(?=\n\S+\.lean:\d+:\d+: |\Z)", out, re.S):
        ln = int(m.group(1))
        for j in range(ln - 1, -1, -1):
            t = re.match(r"theorem c(\d+)", text[j])
            if t:
                bad.setdefault(int(t.group(1)), " ".join(m.group(2).split())[:300])
                break
    return bad


def cmd_gen(a):
    classes = vint_classes()
    rows = sampled(classes, llvm_bin=a.llvm_bin)
    classify(rows, describe_samples(rows))
    SMOKE.write_text(smoke_text(rows))
    ok, out, secs = auto5.run_lean(SMOKE)
    if not ok:
        bad = failing_theorems(out)
        if not bad:
            raise Error(f"Smoke.lean does not elaborate: {out[:600]}")
        for r in rows:
            if r["cls"] in bad:
                r.update(status="excluded", reason=f"instance does not elaborate: {bad[r['cls']]}")
        SMOKE.write_text(smoke_text(rows))
        ok, out, secs = auto5.run_lean(SMOKE)
        if not ok:
            raise Error(f"Smoke.lean does not elaborate after dropping {sorted(bad)}: {out[:600]}")
    cov = coverage_json(classes, rows)
    COVERAGE.write_text(json.dumps(cov, indent=1) + "\n")
    print(f"auto5_cover gen: {cov['eligible_same_shape_covered']} of "
          f"{cov['eligible_same_shape']} eligible same-shape classes, {cov['covered']} of "
          f"{cov['vint_classes']} VINT classes covered ({cov['covered_by_family']}), "
          f"Smoke.lean {secs:.0f}s")
    return 0


def cmd_check(a):
    classes = vint_classes()
    old = json.loads(COVERAGE.read_text())
    recorded = {e["cls"]: (e["asm"], e["words"]) if "words" in e else None
                for e in old["classes"] if e["shape"] in OPERANDS}
    reasons = {e["cls"]: e.get("reason", "") for e in old["classes"]}
    rows = sampled(classes, recorded=recorded, reasons=reasons)
    classify(rows, describe_samples(rows))
    # Instances gen dropped because they did not elaborate stay dropped (Smoke is built by CI).
    for e in old["classes"]:
        if e.get("reason", "").startswith("instance does not elaborate"):
            r = next(r for r in rows if r["cls"] == e["cls"])
            r.update(status="excluded", reason=e["reason"])
    bad = []
    if SMOKE.read_text() != smoke_text(rows):
        bad.append(str(SMOKE.relative_to(ROOT)))
    if COVERAGE.read_text() != json.dumps(coverage_json(classes, rows), indent=1) + "\n":
        bad.append(str(COVERAGE.relative_to(ROOT)))
    if bad:
        print("auto5_cover check: differs from a regeneration:\n  " + "\n  ".join(bad))
        return 1
    print(f"auto5_cover check: {old['covered']} of {old['vint_classes']} VINT classes covered")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("gen")
    g.add_argument("--llvm-bin", required=True)
    sub.add_parser("check")
    a = ap.parse_args(argv)
    try:
        return {"gen": cmd_gen, "check": cmd_check}[a.cmd](a)
    except Error as ex:
        print(f"auto5_cover {a.cmd}: {ex}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
