#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Which gfx1250 VINT, SALU and VFP classes and VOPD slot operations the automated region proofs
cover (docs/auto.md).

Every VINT class (inventory/isa/cdna5/families.json) is listed in
oracle/isadiff/cdna5/auto/coverage.json, covered or excluded with a reason. A class whose
descriptor shape has an issue family (unary, binary, ternary: `RjIsa.Logic.Cdna5.Auto.Vint`,
`RjIsa.Logic.Cdna5.Auto.Ternary`; permlane16; the empty body; the integer compares, carry ops
and `V_CNDMASK`: `Cmp`, `Carry`, `Cnd`; `V_READFIRSTLANE_B32`: `ReadFirstLane`) gets one sample
instruction (`v1` written from `v2`, `v3`, `v4`; permlane16 selectors `s3`, `s4`; V_BITOP3_B32
with a truth table; a compare into VCC_LO (VOPC) or `s3` (VOP3); a carry op through VCC_LO
(VOP2) or `s3`, `s4` (VOP3); a select on VCC_LO or `s3`; a lane read into `s1` from `v2`),
assembled by llvm-mc; the describe helper decodes the samples, tools/isadiff/auto5.py picks
each one's family lemma exactly as for a corpus pair (or refuses
it, the refusal being the class's reason), and RjIsa/Logic/Export/Cdna5/Auto/Smoke.lean states
and proves the sample's `InstOk`. A class is covered when its instance elaborates. Other shapes
are excluded by shape. Every SALU class is sampled the same way (`s1` written from `s2`, `s3`,
or a 64-bit spelling; the SALU family, `RjIsa.Logic.Cdna5.Auto.Salu`) and listed under
`salu_classes`. Every VFP class whose generated body makes the FP32 binary call
(`arith:execute_float_binary32`, `auto5.vfp_calls`) is sampled as `v1` from `v2`, `v3` (the VFP
family, `RjIsa.Logic.Cdna5.Auto.Vfp`); the other VFP classes are excluded by call shape; all are
listed under `vfp_classes`. The dual-issue class VOPD (class 0) is listed per slot operation
under `vopd_slots`: each of the 26 slot operations is sampled in the X slot beside a
`v_dual_mov_b32` Y slot (`v1` from `v2`, `v3`; the Y slot when llvm-mc takes the operation only
there), and the VOPD family (`RjIsa.Logic.Cdna5.Auto.Vopd`) covers it or refuses it.
`families` counts, per issue family, the classes (for `vopd`: the slot operations) it covers among
those of its shapes, and the reasons of the others.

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
            "permlane16": "v1, v2, s3, s4", "nop": "", "readLane": "s1, v2"}
# Sample operands and extra syntax per class mnemonic, where the shape's differ.
OPERANDS_MN = {"V_PERMLANE16_VAR_B32": "v1, v2, v3", "V_PERMLANEX16_VAR_B32": "v1, v2, v3",
               "V_READLANE_B32": "s1, v2, s3"}
EXTRA = {"V_BITOP3_B32": " bitop3:0x6c"}
# Mnemonic suffix per class, where the encoding's differs (llvm-mc spells the VOP3-only
# readlane without `_e64`).
SUFFIX = {"V_READLANE_B32": ""}

# The mask shapes: sample operand spellings per shape (VOP2/VOPC, VOP3), tried in order.
MASK = ("cmp", "carry", "cndmask")

# Shapes without an issue family yet, and why.
EXCLUDED = {
    "fcmp": "float compare: its entries report FP exception causes (TRAPSTS and the pending ALU "
            "causes), outside the plain issue step (BodyOk takes causes = 0)",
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


def mask_ops(mn, enc, shape):
    """Operand spellings of a mask-shape sample: 32-bit, then 64-bit sources."""
    vop3 = enc == "VOP3"
    if shape == "cmp":
        d = "" if "CMPX" in mn else ("s3, " if vop3 else "vcc_lo, ")
        return [f"{d}v2, v3", f"{d}v[2:3], v[4:5]", f"{d}v[2:3], v4"]
    if shape == "carry":
        if "_CI_" in mn:
            return ["v1, s3, v2, v3, s4" if vop3 else "v1, vcc_lo, v2, v3, vcc_lo"]
        return ["v1, s3, v2, v3" if vop3 else "v1, vcc_lo, v2, v3"]
    return ["v1, v2, v3, s3" if vop3 else "v1, v2, v3, vcc_lo"]


def sample_asms(mn, enc, shape):
    """Spellings of a class's sample: 32-bit VGPRs, then 16-bit low halves for the destination,
    the sources or both (the True16 forms)."""
    suffix = SUFFIX.get(mn, "_e32" if enc in ("VOP1", "VOP2", "VOPC") else "_e64")
    if shape in MASK:
        alts = mask_ops(mn, enc, shape)
    else:
        alts = [OPERANDS_MN.get(mn, OPERANDS[shape])]
    half = lambda xs: [x + ".l" if re.fullmatch(r"v\d+", x) else x for x in xs]
    variants = []
    for a in alts:
        ops = a.split(", ") if a else []
        variants.append(ops)
        if ops:
            variants += [half(ops[:1]) + ops[1:], ops[:1] + half(ops[1:]), half(ops)]
    out = []
    for v in variants:
        s = f"{mn.lower()}{suffix}{' ' + ', '.join(v) if v else ''}{EXTRA.get(mn, '')}"
        if s not in out:
            out.append(s)
    return out


# SALU sample operand spellings per encoding: 32-bit, then 64-bit operands.
SALU_OPS = {
    "SOP1": ["s1, s2", "s[2:3], s[4:5]", "s1, s[4:5]", "s[2:3], s4", "s[2:3]"],
    "SOP2": ["s1, s2, s3", "s[2:3], s[4:5], s[6:7]", "s[2:3], s[4:5], s6", "s1, s[4:5], s6",
             "s[2:3], s4, s5", "s1, s2, s3, 0x1234", "s1, s2, 0x1234, s3"],
    "SOPC": ["s2, s3", "s[2:3], s[4:5]", "s[2:3], s4"],
    "SOPK": ["s1, 0x1234", "0x1234"],
    "SOPP": ["", "0x1"],
}


def salu_asms(mn, enc):
    return [f"{mn.lower()}{' ' + o if o else ''}" for o in SALU_OPS.get(enc, [""])]


def salu_classes():
    """[(class id, mnemonic, encoding)] of every SALU class."""
    fam = json.loads(FAMILIES.read_text())["classes"]
    forms = {}
    for line in FORMS.read_text().splitlines():
        d = json.loads(line)
        forms[d["id"]] = d
    ids = sorted(int(k) for k, v in fam.items() if v == "SALU")
    return [(i, forms[i]["mnemonic"], forms[i]["encoding"]) for i in ids]


def vfp_classes():
    """[(class id, mnemonic, encoding, call shape)] of every VFP class (the call shape of its
    generated body, `auto5.vfp_calls`)."""
    fam = json.loads(FAMILIES.read_text())["classes"]
    forms = {}
    for line in FORMS.read_text().splitlines():
        d = json.loads(line)
        forms[d["id"]] = d
    calls = auto5.vfp_calls()
    ids = sorted(int(k) for k, v in fam.items() if v == "VFP")
    missing = [i for i in ids if i not in calls]
    if missing:
        raise Error(f"no generated VFP body for classes {missing[:10]}")
    return [(i, forms[i]["mnemonic"], forms[i]["encoding"], calls[i]["call"]) for i in ids]


def vfp_asms(mn, enc):
    """Spellings of an FP32 binary VFP sample (`v1` from `v2`, `v3`)."""
    sfx = ["_e32"] if enc in ("VOP1", "VOP2", "VOPC") else ["_e64", ""]
    return [f"{mn.lower()}{s} v1, v2, v3" for s in sfx]


def vopd_ops():
    """{slot opcode: operation} of the VOPD slot switch (`Glue.Cdna5.Vopd.op*`): the slots the
    VOPD family takes, the FP slots and CNDMASK (`auto5.VOPD_SLOTS`, `auto5.VOPD_FP_SLOTS`)."""
    ops = {op: mn[len("v_dual_"):] for op, (mn, _, _) in auto5.VOPD_SLOTS.items()}
    ops.update(auto5.VOPD_FP_SLOTS)
    ops[9] = "cndmask_b32"
    return dict(sorted(ops.items()))


# Sample operands of the VOPD slot operations whose operands differ from `v1, v2, v3`.
VOPD_OPERANDS = {"mov_b32": "v1, v2", "fmaak_f32": "v1, v2, v3, 0x1234",
                 "fmamk_f32": "v1, v2, 0x1234, v3", "fma_f32": "v1, v2, v3, v4",
                 "bitop2_b32": "v1, v2, v3 bitop3:0x6c",
                 "fma_f64": "v[2:3], v[4:5], v[6:7], v[8:9]"}


def vopd_asms(name):
    """Spellings of a VOPD slot operation's sample: in X beside a move, then in Y after one."""
    if name.endswith("_f64"):
        ops, mate = VOPD_OPERANDS.get(name, "v[2:3], v[4:5], v[6:7]"), "v_dual_mov_b32 v1, v10"
    else:
        ops = VOPD_OPERANDS.get(name, "v1, v2, v3")
        mate = "v_dual_mov_b32 v6, v5" if name == "fma_f32" else "v_dual_mov_b32 v4, v5"
    s = f"v_dual_{name} {ops}"
    return [f"{s} :: {mate}", f"{mate} :: {s}"]


def sampled_vopd(recorded=None, llvm_bin=None, reasons=None):
    """The sample rows of the VOPD slot operations: assembled, or as recorded."""
    rows = []
    for op, name in vopd_ops().items():
        key = f"vopd{op}"
        base = {"cls": 0, "key": key, "op": op, "mnemonic": f"V_DUAL_{name.upper()}",
                "encoding": "VOPD", "shape": "vopd"}
        if recorded is not None:
            if key not in recorded:
                raise Error(f"coverage.json has no VOPD sample for slot operation {op}")
            if recorded[key] is None:
                rows.append(dict(base, status="excluded", reason=reasons[key]))
                continue
            asm, words = recorded[key]
        else:
            try:
                asm, words = assemble_any(llvm_bin, vopd_asms(name))
            except Error as ex:
                rows.append(dict(base, status="excluded", reason=f"no sample instruction ({ex})"))
                continue
        rows.append(dict(base, asm=asm, words=words))
    return rows


def rkey(r):
    """A sample row's key: its class id, or `vopd<op>` for a VOPD slot operation."""
    return r.get("key", r["cls"])


# Issue families of the shapes (VINT) and the SALU classes, for the per-family counts.
FAMILY_OF = {"unary": "lanewise", "binary": "lanewise", "ternary": "lanewise",
             "permlane16": "permlane16", "permlane16_x": "permlane16", "nop": "empty",
             "cmp": "compare", "carry": "carry", "cndmask": "cndmask", "salu": "salu",
             "vfp": "vfp", "vopd": "vopd", "readLane": "readfirstlane"}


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
    """{row key (`rkey`): describe object} for the sampled rows (one describe run)."""
    words, start = [], {}
    for r in rows:
        if "words" not in r:
            continue
        start[len(words)] = r
        words += [int(w, 16) for w in r["words"]]
    out = {}
    for i in auto5.describe(words):
        r = start.get(i["k"])
        if r is None:
            raise Error(f"describe: instruction at word {i['k']} is not a sample start")
        if "error" in i or i.get("cls") != r["cls"]:
            raise Error(f"describe: the sample of {rkey(r)} decodes as {i}")
        out[rkey(r)] = i
    return out


def classify(rows, desc):
    """Each sampled class's (writes, proof) or reason; family names for the report."""
    for r in rows:
        if "words" not in r:
            continue
        i = dict(desc[rkey(r)], k=0)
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
        what = (f"class 0 VOPD, slot operation {r['op']} {r['mnemonic']}" if "op" in r else
                f"class {r['cls']}, {r['mnemonic']} {r['encoding']}")
        name = r["key"] if "key" in r else f"c{r['cls']}"
        thms.append(f"/-- `{r['asm']}` ({what}) -/\n"
                    f"theorem {name} (b : BitVec 64) :\n{stmt} :=\n"
                    f"{auto5.fill(r['proof'])}\n")
    body = "\n".join(thms)
    return f"""-- SPDX-License-Identifier: MIT
-- Generated by tools/isadiff/auto5_cover.py; do not edit.
import RjIsa.Logic.Export.Cdna5.Auto.Adapt
import RjIsa.Logic.Cdna5.Auto.Tactic

/-!
# Automated region proofs on gfx1250: one instance per covered class and VOPD slot operation

For every VINT, SALU and VFP class and every VOPD slot operation
oracle/isadiff/cdna5/auto/coverage.json lists as covered, the `InstOk` of its sample instruction,
proved by the family lemma tools/isadiff/auto5.py picks for it in a corpus pair.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace RjIsa.Logic.Export.Cdna5.Auto.Smoke

open RjIsa RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Export.Cdna5.Auto

{body}
end RjIsa.Logic.Export.Cdna5.Auto.Smoke
"""


def family_counts(vint, salu, vfp, vopd):
    """{family: {classes, covered, misses: {reason: count}}} over the VINT entries of the shapes
    with an issue family, the SALU entries, the VFP entries and the VOPD slot operations."""
    fams = collections.OrderedDict()
    for es in (vint, salu, vfp, vopd):
        for e in es:
            f = FAMILY_OF.get(e["shape"])
            if f is None:
                continue
            d = fams.setdefault(f, {"classes": 0, "covered": 0, "misses": collections.Counter()})
            d["classes"] += 1
            if e["status"] == "covered":
                d["covered"] += 1
            else:
                d["misses"][e["reason"]] += 1
    out = {f: {"classes": d["classes"], "covered": d["covered"],
               "misses": [{"reason": r, "classes": n} for r, n in
                          sorted(d["misses"].items(), key=lambda x: (-x[1], x[0]))]}
           for f, d in sorted(fams.items())}
    return out


def salu_json(srows):
    """The coverage entries of the SALU, VFP or VOPD sample rows."""
    out = []
    for r in srows:
        e = {"cls": r["cls"]}
        if "op" in r:
            e["op"] = r["op"]
        e.update(mnemonic=r["mnemonic"], encoding=r["encoding"], shape=r["shape"])
        if "call" in r:
            e["call"] = r["call"]
        if "words" in r:
            e.update(asm=r["asm"], words=r["words"])
        e["status"] = r["status"]
        if r["status"] == "covered":
            e["family"] = r["family"]
        else:
            e["reason"] = r["reason"]
        out.append(e)
    return out


def coverage_json(classes, rows, srows, vfrows, vdrows):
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
    salu = salu_json(srows)
    vfp = salu_json(vfrows)
    vopd = salu_json(vdrows)
    for e in salu + vfp:
        if e["status"] == "covered":
            fams[e["family"]] += 1
    return {"generated_by": "tools/isadiff/auto5_cover.py", "vint_classes": len(classes),
            "covered": total["covered"], "excluded": total["excluded"],
            "eligible_same_shape": eligible["covered"] + eligible["excluded"],
            "eligible_same_shape_covered": eligible["covered"],
            "salu_classes_total": len(salu),
            "salu_covered": sum(e["status"] == "covered" for e in salu),
            "vfp_classes_total": len(vfp),
            "vfp_covered": sum(e["status"] == "covered" for e in vfp),
            "vopd_slots_total": len(vopd),
            "vopd_slots_covered": sum(e["status"] == "covered" for e in vopd),
            "covered_by_family": dict(sorted(fams.items())),
            "families": family_counts(out, salu, vfp, vopd), "classes": out, "salu_classes": salu,
            "vfp_classes": vfp, "vopd_slots": vopd}


def sampled_salu(sclasses, recorded=None, llvm_bin=None, reasons=None):
    """The sample rows of the SALU classes: assembled, or as recorded."""
    rows = []
    for cls, mn, enc in sclasses:
        base = {"cls": cls, "mnemonic": mn, "encoding": enc, "shape": "salu"}
        if recorded is not None:
            if cls not in recorded:
                raise Error(f"coverage.json has no SALU sample for class {cls}")
            if recorded[cls] is None:
                rows.append(dict(base, status="excluded", reason=reasons[cls]))
                continue
            asm, words = recorded[cls]
        else:
            try:
                asm, words = assemble_any(llvm_bin, salu_asms(mn, enc))
            except Error as ex:
                rows.append(dict(base, status="excluded", reason=f"no sample instruction ({ex})"))
                continue
        rows.append(dict(base, asm=asm, words=words))
    return rows


def sampled_vfp(vclasses, recorded=None, llvm_bin=None, reasons=None):
    """The sample rows of the VFP classes: those of the FP32 binary call assembled (or as
    recorded), the others excluded by call shape."""
    rows = []
    for cls, mn, enc, call in vclasses:
        base = {"cls": cls, "mnemonic": mn, "encoding": enc, "shape": "vfp", "call": call}
        if call != auto5.VFP_CALL:
            rows.append(dict(base, status="excluded",
                             reason=f"VFP call {call}; the VFP family takes the FP32 binary call "
                                    f"({auto5.VFP_CALL})"))
            continue
        if recorded is not None:
            if cls not in recorded:
                raise Error(f"coverage.json has no VFP sample for class {cls}")
            if recorded[cls] is None:
                rows.append(dict(base, status="excluded", reason=reasons[cls]))
                continue
            asm, words = recorded[cls]
        else:
            try:
                asm, words = assemble_any(llvm_bin, vfp_asms(mn, enc))
            except Error as ex:
                rows.append(dict(base, status="excluded", reason=f"no sample instruction ({ex})"))
                continue
        rows.append(dict(base, asm=asm, words=words))
    return rows


def sampled(classes, recorded=None, llvm_bin=None, reasons=None):
    """The sample rows of the classes with an issue family: assembled, or as recorded."""
    rows = []
    for cls, mn, enc, shape in classes:
        if shape not in OPERANDS and shape not in MASK:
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
    """{row key: first error} of an elaboration of Smoke.lean."""
    bad = {}
    text = SMOKE.read_text().split("\n")
    for m in re.finditer(r":(\d+):\d+: error: (.*?)(?=\n\S+\.lean:\d+:\d+: |\Z)", out, re.S):
        ln = int(m.group(1))
        for j in range(ln - 1, -1, -1):
            t = re.match(r"theorem (c|vopd)(\d+)", text[j])
            if t:
                key = int(t.group(2)) if t.group(1) == "c" else f"vopd{t.group(2)}"
                bad.setdefault(key, " ".join(m.group(2).split())[:300])
                break
    return bad


def cmd_gen(a):
    classes = vint_classes()
    vrows = sampled(classes, llvm_bin=a.llvm_bin)
    srows = sampled_salu(salu_classes(), llvm_bin=a.llvm_bin)
    frows = sampled_vfp(vfp_classes(), llvm_bin=a.llvm_bin)
    drows = sampled_vopd(llvm_bin=a.llvm_bin)
    rows = vrows + srows + frows + drows
    classify(rows, describe_samples(rows))
    SMOKE.write_text(smoke_text(rows))
    ok, out, secs = auto5.run_lean(SMOKE)
    if not ok:
        bad = failing_theorems(out)
        if not bad:
            raise Error(f"Smoke.lean does not elaborate: {out[:600]}")
        for r in rows:
            if rkey(r) in bad:
                r.update(status="excluded", reason=f"instance does not elaborate: {bad[r['cls']]}")
        SMOKE.write_text(smoke_text(rows))
        ok, out, secs = auto5.run_lean(SMOKE)
        if not ok:
            raise Error(f"Smoke.lean does not elaborate after dropping {sorted(bad)}: {out[:600]}")
    cov = coverage_json(classes, vrows, srows, frows, drows)
    COVERAGE.write_text(json.dumps(cov, indent=1) + "\n")
    fam = ", ".join(f"{f} {d['covered']}/{d['classes']}" for f, d in cov["families"].items())
    print(f"auto5_cover gen: {cov['eligible_same_shape_covered']} of "
          f"{cov['eligible_same_shape']} eligible same-shape classes, {cov['covered']} of "
          f"{cov['vint_classes']} VINT classes, {cov['salu_covered']} of "
          f"{cov['salu_classes_total']} SALU classes, {cov['vfp_covered']} of "
          f"{cov['vfp_classes_total']} VFP classes, {cov['vopd_slots_covered']} of "
          f"{cov['vopd_slots_total']} VOPD slot operations covered ({fam}), "
          f"Smoke.lean {secs:.0f}s")
    return 0


def cmd_check(a):
    classes = vint_classes()
    old = json.loads(COVERAGE.read_text())
    olds = old.get("salu_classes", []) + old.get("vfp_classes", [])
    vopds = [dict(e, key=f"vopd{e['op']}") for e in old.get("vopd_slots", [])]
    recorded = {rkey(e): (e["asm"], e["words"]) if "words" in e else None
                for e in old["classes"] + olds + vopds if e["shape"] in OPERANDS
                or e["shape"] in MASK or e["shape"] in ("salu", "vfp", "vopd")}
    reasons = {rkey(e): e.get("reason", "") for e in old["classes"] + olds + vopds}
    rows = sampled(classes, recorded=recorded, reasons=reasons)
    srows = sampled_salu(salu_classes(), recorded=recorded, reasons=reasons)
    frows = sampled_vfp(vfp_classes(), recorded=recorded, reasons=reasons)
    drows = sampled_vopd(recorded=recorded, reasons=reasons)
    every = rows + srows + frows + drows
    classify(every, describe_samples(every))
    # Instances gen dropped because they did not elaborate stay dropped (Smoke is built by CI).
    for e in old["classes"] + olds + vopds:
        if e.get("reason", "").startswith("instance does not elaborate"):
            r = next(r for r in every if rkey(r) == rkey(e))
            r.update(status="excluded", reason=e["reason"])
    bad = []
    if SMOKE.read_text() != smoke_text(every):
        bad.append(str(SMOKE.relative_to(ROOT)))
    if COVERAGE.read_text() != json.dumps(coverage_json(classes, rows, srows, frows, drows),
                                          indent=1) + "\n":
        bad.append(str(COVERAGE.relative_to(ROOT)))
    if bad:
        print("auto5_cover check: differs from a regeneration:\n  " + "\n  ".join(bad))
        return 1
    print(f"auto5_cover check: {old['covered']} of {old['vint_classes']} VINT classes, "
          f"{old['salu_covered']} of {old['salu_classes_total']} SALU classes, "
          f"{old['vfp_covered']} of {old['vfp_classes_total']} VFP classes, "
          f"{old.get('vopd_slots_covered', 0)} of {old.get('vopd_slots_total', 0)} VOPD slot "
          "operations covered")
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
