#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Turn gfx1250 rj_isa_diff region pairs into Lean equivalence proofs (docs/auto.md).

For each entry of oracle/isadiff/cdna5/auto/manifest.json the generator reads the case (the
region's code and contract, as `export_lean.py --arch cdna5` does), decodes both sides with the
Lean describe helper (`RjIsa.Logic.Cdna5.Auto.Describe`), picks each instruction's family lemma
(`RjIsa.Logic.Cdna5.Auto.Family`) and writes

  RjIsa/Logic/Export/Cdna5/Auto/Gen/<Module>.lean   the exported goal (unless the cdna5 export
                                                    already has it: `goal` in the manifest)
  RjIsa/Logic/Export/Cdna5/Auto/<Module>.lean       the proof: per-instruction `InstOk`, the two
                                                    programs, the V5 `equivAt`/`equiv`, the
                                                    machine theorem, `goal_holds`, `keep_holds`
                                                    (memory in flight at the entry: the goal
                                                    over `PreInflight` or `PreWait`, and
                                                    `machineRel`; a region that waits: the
                                                    wait layer, `InstOkW`, `ProgOkW`,
                                                    `ReadyW waits`)

and keeps the index RjIsa/Logic/Export/Cdna5/Auto.lean and the `auto5` block of RjIsa.lean (the
index and every generated module: isalint and scripts/ci_logic.sh cover them through it).

Commands (run on nod, from the repository root):

  auto5.py prove [--only M ...] [--manifest F] [--out-status F]
      generate, build each proof module's imports and elaborate it (`lake env lean`), print
      one line per entry:
      PROVED (elaboration time), FAILED instruction k <mnemonic>: <reason>, or FAILED compare
      <live-out>: <residual goal>; write the status file (default
      oracle/isadiff/cdna5/auto/status.json), keep the modules that prove and the index
      RjIsa/Logic/Export/Cdna5/Auto.lean.
  auto5.py gen [--check]
      regenerate the goal modules, the proof modules of the entries the status file lists as
      PROVED and the index, without elaborating; --check compares them with the tree.
  auto5.py negative [--negative F]
      the negative checks (oracle/isadiff/cdna5/auto/negative.json): each entry is a corpus pair
      with a mutated new side; rj_isa_diff test must report a mismatch (LOCAL_MISMATCH), and the
      proof the generator writes for the goal the exporter would state for a passing pair (the
      region and contract of the case) must fail with `FAILED compare <live-out>: <residual
      goal>`. The goal and proof go to one file under .lake/auto5-neg/ (never into the tree).
      Its `waits` entries state a case's goal over `PreWait` without one wait target, which
      the proof must fail to show (`FAILED waits_ok`); its `refusals` entries mutate a case's
      in-flight contract (`NEG_MUTATIONS`), which the export must refuse.

The status file also records each entry's forms (class id and length in words of every
instruction of the two sides, from the describe helper): tools/v6_report.py --arch cdna5
registers the PROVED entries' `equiv` and `machine` theorems with them, and
tools/isadiff/auto5_v6.py writes their V6 kernels.
"""

import argparse
import copy
import json
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import export_lean  # noqa: E402
from auto5_lanes import MIRROR_B, MIRROR_BL, MIRROR_T, MIRROR_U, MODS_ENTRIES  # noqa: E402
from auto5_salu import MIRROR_S  # noqa: E402

MANIFEST = ROOT / "oracle/isadiff/cdna5/auto/manifest.json"
NEGATIVE = ROOT / "oracle/isadiff/cdna5/auto/negative.json"
NEG_DIR = ROOT / ".lake/auto5-neg"
STATUS = ROOT / "oracle/isadiff/cdna5/auto/status.json"
OUT_DIR = ROOT / "RjIsa/Logic/Export/Cdna5/Auto"
GEN_DIR = OUT_DIR / "Gen"
INDEX = ROOT / "RjIsa/Logic/Export/Cdna5/Auto.lean"
ROOT_MODULE = ROOT / "RjIsa.lean"
BLOCK_BEGIN = "-- auto5:begin (tools/isadiff/auto5.py writes this block)"
BLOCK_END = "-- auto5:end"
NS = "RjIsa.Logic.Export.Cdna5.Auto"

# The mirror lemmas and lane functions of the same-shape VINT entries (entry -> (lemma, lane
# function), per shape) are tools/isadiff/auto5_lanes.py's tables.

# The status file's `assume` of an entry whose goal is over `PreWait` (docs/auto.md, "Memory in
# flight at the entry").
WAIT_ASSUME = (
    "memory in flight at the entry (pending_effects DISJOINT; old: {old}; new: {new}; loads "
    "with destinations: {loads}): goal over PreWait (PreInflight, and the wait counters satisfy "
    "the regions' wait targets: {targets}), assuming the in-flight operations completed and "
    "released their counters before the wave issues the region, as the wave machine completes "
    "the wave's own request before it issues again (RjIsa/Machine/Cdna5/Mem.lean:48-76, "
    ":227-243); machineRel for inputs whose completions raise no counter above its entry value "
    "(RelDec)")


# The status file's `assume` of a memory goal (docs/auto.md, "Memory in the region").
MEM_ASSUME = (
    "memory in the region ({fields}; loads: {loads}; stores: {stores}): goal on the gfx1250 wave "
    "machine with memory (MemGoal) for inputs without releases, over MemPre: the contract's Pre "
    "(every wait counter 0), an idle wave, both codes loaded (new code at {placed}), every access "
    "of either side completing in bounds on a data page (neither side faults: stronger than the "
    "contract, whose input domain excludes only old's faults); observed: the live-out cells and "
    "every data byte; no inputs/frame/keep clause")


# The report line of a region proved over a refill of its undefined inactive input lanes
# (`goalU`), and its status `assume`.
REFILL_LINE = "PROVED (refinement over undefined inactive lanes)"
UNDEF_ASSUME = (
    "goalU (EquivU): new's observations are old's from a refill of the lanes outside the entry "
    "EXEC of {undef} (rj_isa_diff vgpr_undef_inactive_old); no equiv/machine theorem, no V6 kernel")


class Fail(Exception):
    pass


def lean_env():
    import os
    env = dict(os.environ)
    env["PATH"] = f"{Path.home()}/.elan/bin:{Path.home()}/.local/bin:" + env.get("PATH", "")
    env.setdefault("LEAN_NUM_THREADS", "6")
    return env


_BUILT = set()


def build_imports(text):
    """`lake build` the project modules @p text imports (each once per run): `lake env lean`
    loads whatever .olean files exist, so a missing one fails and a stale one (built at an
    older commit) can change the verdict. Returns the build output on failure, else None."""
    mods = [m for m in re.findall(r"^import (RjIsa\S*)\s*$", text, re.M) if m not in _BUILT]
    if not mods:
        return None
    p = subprocess.run(["lake", "build", *mods], cwd=ROOT, env=lean_env(),
                       capture_output=True, text=True)
    if p.returncode != 0:
        return p.stdout + p.stderr
    _BUILT.update(mods)
    return None


def run_lean(path):
    """Build the file's imports, then elaborate it; (ok, output, seconds of the elaboration)."""
    err = build_imports(Path(path).read_text())
    if err is not None:
        return False, f"lake build of the imports failed:\n{err[-2000:]}", 0.0
    t0 = time.monotonic()
    p = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, env=lean_env(),
                       capture_output=True, text=True)
    return p.returncode == 0, p.stdout + p.stderr, time.monotonic() - t0


def describe(words):
    """The describe helper's JSON objects for a window."""
    if not words:
        return []
    arr = ", ".join(f"0x{w:08x}#32" for w in words)
    src = ("import RjIsa.Logic.Cdna5.Auto.Describe\n"
           f"#eval (RjIsa.Logic.Cdna5.Auto.Describe.describe #[{arr}]).forM IO.println\n")
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT / ".lake", delete=False) as f:
        f.write(src)
        tmp = Path(f.name)
    try:
        ok, out, _ = run_lean(tmp)
    finally:
        tmp.unlink()
    if not ok:
        raise Fail(f"describe failed: {out[:400]}")
    return [json.loads(line) for line in out.splitlines() if line.startswith("{")]


def bv(v):
    return f"0x{int(v, 16):x}#32"


def split_top(text):
    """`text` split at its spaces outside brackets."""
    out, cur, depth = [], "", 0
    for ch in text:
        depth += (ch in "([{⟨") - (ch in ")]}⟩")
        if ch == " " and depth == 0:
            if cur:
                out.append(cur)
            cur = ""
        else:
            cur += ch
    return out + ([cur] if cur else [])


def fill(text, first=2, rest=4, width=100):
    """A term on lines of at most `width` columns, split at its top-level spaces: the first line
    indented by `first`, the others by `rest` (a longer piece stays whole; a final `:=` stays
    with the piece before it)."""
    lines, line = [], " " * first
    ps = split_top(text)
    if len(ps) > 1 and ps[-1] == ":=":
        ps = ps[:-2] + [ps[-2] + " :="]
    for p in ps:
        if line.strip() and len(line) + 1 + len(p) > width:
            lines.append(line)
            line = " " * rest
        line += (" " if line.strip() else "") + p
    return "\n".join(lines + [line])


def src_term(o):
    """(SrcK term, SrcIs proof) of a decoded source, or None."""
    if o["vgpr"] is not None:
        return f"(.vgpr {o['vgpr']})", "(srcIs_reg (by decide))"
    if o["sgpr"] is not None:
        return f"(.sgpr {o['sgpr']})", "(srcIs_reg (by decide))"
    if o["const"] is not None:
        return f"(.const {bv(o['const'])})", "(srcIs_const fun _ _ => rfl)"
    return None


_FAMILIES = None
_VFP_CALLS = None
VFP_GEN = ROOT / "RjIsa/Exec/Families/Cdna5/Gen"
VFP_CALL = "arith:execute_float_binary32"

# The FP32 binary VFP entries (RjIsa.Logic.Cdna5.Auto.Vfp): entry -> mirror lemma.
MIRROR_F = {f"rj_arith_v_{op}_f32_w32_gfx1250": f"mirrorF_{lem}"
            for op, lem in (("add", "add"), ("sub", "sub"), ("subrev", "subrev"),
                            ("min_num", "minNum"), ("max_num", "maxNum"),
                            ("minimum", "minimum"), ("maximum", "maximum"))}
# The FP32 binary entries without a mirror lemma, and why (docs/auto.md, "Limits").
VFP_ENTRY_REASON = {
    "rj_arith_v_mul_f32_w32_gfx1250":
        "V_MUL_F32 on gfx1250 reports range-only FP exception causes under Compatibility "
        "(binaryPolicy .mul); the VFP family takes entries without causes (the plain issue "
        "step: BodyOk takes causes = 0)",
    "rj_arith_v_mul_dx9_zero_f32_w32_gfx1250":
        "no mirror lemma: the entry (legacyMulRun) returns FpMisc.out1, the VFP lemmas "
        "(mirrorF_of) take fpBinaryOut entries",
    "rj_arith_v_ldexp_f32_w32_gfx12":
        "no mirror lemma: the entry (ldexpF32Entry) returns FpMisc.out1, the VFP lemmas "
        "(mirrorF_of) take fpBinaryOut entries",
}


def class_family(cls):
    """The instruction family of a cdna5 class (inventory/isa/cdna5/families.json)."""
    global _FAMILIES
    if _FAMILIES is None:
        _FAMILIES = json.loads((ROOT / "inventory/isa/cdna5/families.json").read_text())["classes"]
    return _FAMILIES.get(str(cls))


def vfp_calls():
    """{class id: {call, entry, guard}} of the generated VFP bodies (RjIsa/Exec/Families/Cdna5/
    Gen/Vfp*.lean): the call shape (the docstring's tag, e.g. `arith:execute_float_binary32`),
    the entry of a `floatBinary32` call, and whether the tail starts with the EXEC and
    semantics guards (`vfpTail`) or calls the helper directly (`vfpTail0`)."""
    global _VFP_CALLS
    if _VFP_CALLS is None:
        _VFP_CALLS = {}
        pat = re.compile(r"^/-- `\w+::execute_impl` \([\w.]+, class (\d+)\): ([^;\n]*?)[;.\n]"
                         r".*?-/\ndef \w+ .*?:=\n(.*?)(?=\n/--|\Z)", re.S | re.M)
        for p in sorted(VFP_GEN.glob("Vfp*.lean")):
            for m in pat.finditer(p.read_text()):
                call = re.search(r"^  floatBinary32 c ⟨\"(\w+)\"", m.group(3), re.M)
                _VFP_CALLS[int(m.group(1))] = {
                    "call": m.group(2).strip(), "entry": call.group(1) if call else None,
                    "guard": "if exec == 0 then noOp else" in m.group(3)}
    return _VFP_CALLS


def vfp(where, i, common):
    """An FP32 binary VFP instance (`instOk_vfpB`, `instOk_vfpB0`): an entry with a mirror lemma,
    off the DPP path, the VOP3 ABS, NEG, OMOD and CLAMP fields 0, a VGPR destination and two
    lane sources."""
    c = vfp_calls().get(i["cls"])
    if c is None:
        raise Fail(f"{where}: no generated VFP body for class {i['cls']}")
    if c["call"] != VFP_CALL:
        raise Fail(f"{where}: VFP call {c['call']}; the VFP family takes the FP32 binary call "
                   f"({VFP_CALL})")
    e = c["entry"]
    if e not in MIRROR_F:
        raise Fail(f"{where}: {VFP_ENTRY_REASON.get(e, f'no VFP mirror lemma for {e}')}")
    f = i.get("vfp") or {}
    if f.get("modpath"):
        raise Fail(f"{where}: DPP encoding (modifier path); the VFP family takes the plain "
                   "encodings")
    if any(int(x) for x in f.get("fields", [])):
        raise Fail(f"{where}: ABS/NEG/OMOD/CLAMP fields {f['fields']}; the VFP mirror lemmas take "
                   "a zero modifier word")
    dsts, srcs = i["dsts"], i["srcs"]
    r = dsts[0]["vgpr"] if dsts else None
    ss = [src_term(o) for o in srcs[:2]]
    if r is None or len(ss) < 2 or None in ss:
        raise Fail(f"{where}: operands outside the VFP family (destination not a VGPR or a source "
                   "not a VGPR, SGPR s0-s101 or constant)")
    lem = "instOk_vfpB" if c["guard"] else "instOk_vfpB0"
    return (f"(wVfpB {r} RjArith.Api.{e} 0 {ss[0][0]} {ss[1][0]})",
            f"{lem} {common} rfl rfl rfl {MIRROR_F[e]} (by vfp_body_rfl) rfl {ss[0][1]} "
            f"{ss[1][1]}", [("v", r)])


# The VOPD slot operations the VOPD family takes (RjIsa.Logic.Cdna5.Auto.Vopd): slot opcode ->
# (mnemonic, SlotOk lemma, lane function; None for BITOP2, whose lane function takes the truth
# table, and for the move, whose `src1` is not read).
VOPD_SLOTS = {
    8: ("v_dual_mov_b32", "slotOk_mov", None),
    16: ("v_dual_add_nc_u32", "slotOk_add", "addNc"),
    17: ("v_dual_lshlrev_b32", "slotOk_lshlrev", "lane_lshlrev_b32"),
    18: ("v_dual_bitop2_b32", "slotOk_bitop2", None),
    20: ("v_dual_sub_nc_u32", "slotOk_sub", "lane_sub_nc_u32"),
    21: ("v_dual_lshrrev_b32", "slotOk_lshrrev", "lane_lshrrev_b32"),
    22: ("v_dual_ashrrev_i32", "slotOk_ashrrev", "lane_ashrrev_i32"),
    23: ("v_dual_max_i32", "slotOk_max", "lane_max_i32"),
    24: ("v_dual_min_i32", "slotOk_min", "lane_min_i32"),
}
# The other slot operations (Glue.Cdna5.Vopd.op*) and why the family does not take them
# (docs/auto.md, "Limits").
VOPD_FP_SLOTS = {0: "fmac_f32", 1: "fmaak_f32", 2: "fmamk_f32", 3: "mul_f32", 4: "add_f32",
                 5: "sub_f32", 6: "subrev_f32", 7: "mul_dx9_zero_f32", 10: "max_num_f32",
                 11: "min_num_f32", 19: "fma_f32", 32: "fma_f64", 33: "add_f64", 34: "mul_f64",
                 35: "max_num_f64", 36: "min_num_f64"}


def vopd_slot(where, name, x):
    """(lane function, source terms, SlotOk proof, destination VGPR) of one VOPD slot."""
    op = x["op"]
    if op in VOPD_FP_SLOTS:
        raise Fail(f"{where}: {name} slot v_dual_{VOPD_FP_SLOTS[op]} (an FP slot: MODE flags and "
                   "FP status); the VOPD family takes the integer and move slots")
    if op == 9:
        raise Fail(f"{where}: {name} slot v_dual_cndmask_b32 (reads VCC or an SGPR lane mask); "
                   "the VOPD family takes the integer and move slots")
    if op not in VOPD_SLOTS:
        raise Fail(f"{where}: {name} slot opcode {op} outside the VOPD slot switch")
    mn, lem, lane = VOPD_SLOTS[op]
    r = x["dst"]["vgpr"]
    a = src_term(x["src0"])
    b = src_term(x["src1"]) if op != 8 else ("(.const 0)", None)
    if x["wide"] or r is None or a is None or b is None:
        raise Fail(f"{where}: {name} slot {mn} operands outside the VOPD family (destination not "
                   "a 32-bit VGPR or a source not a VGPR, SGPR s0-s101 or constant)")
    if op == 8:
        return "movL", [a[0], b[0]], f"({lem} (by decide) (by decide) (by decide) {a[1]})", r
    checks = "(by decide) " * (7 if op == 18 else 3)
    if op == 18:
        t = x["imm"]
        if t >> 8:
            raise Fail(f"{where}: {name} slot {mn} truth table 0x{t:x} outside 8 bits")
        lane = f"(bitop2L 0x{t:x}#64)"
    return lane, [a[0], b[0]], f"({lem} {checks}{a[1]} {b[1]})", r


def vopd(where, v, common):
    """A VOPD/VOPD3 instance (`instOk_vopd`): both slots integer or move slots with 32-bit VGPR
    destinations and lane sources, and the decode-time operand check passing."""
    if v["invalid"]:
        raise Fail(f"{where}: invalid VOPD operand combination (bank conflict or scalar inputs: "
                   "undefined behaviour); the VOPD family takes valid pairs")
    fx, sx, px, rx = vopd_slot(where, "X", v["x"])
    fy, sy, py, ry = vopd_slot(where, "Y", v["y"])
    return (f"(wVopd {rx} {fx} {' '.join(sx)} {ry} {fy} {' '.join(sy)})",
            f"instOk_vopd {common} rfl rfl rfl rfl (by decide) {px} {py}",
            [("v", rx), ("v", ry)])


def family(i, asm, tag, allow_x=False):
    """(writes term, InstOk proof text, written cells) of one described instruction: a written
    cell is ("v", r) for VGPR r, ("s", k) for SGPR k, ("status",) for SCC, ("vcclo",) and
    ("vcchi",) for VCC."""
    k, n = i["k"], i.get("n")
    mn = asm.split()[0] if asm else f"class {i.get('cls')}"
    where = f"instruction {k} ({tag}) {mn}"
    if "error" in i:
        raise Fail(f"{where}: does not decode")
    if not i["plain"]:
        raise Fail(f"{where}: not a plain ALU class (memory, branch, trap, wait, MSB or "
                   "misaligned-SGPR diagnostic class; the plain issue step does not cover it)")
    words = ", ".join(f"{bv(w)}" for w in i["words"])
    d = f"(d := {{ cls := {i['cls']}, words := #[{words}] }})"
    common = f"{d} (by decide) (by decide) (by decide) (by rfl) rfl"
    form = i["form"] or {}
    if i["empty"] and not i["dsts"]:
        return "wNone", f"instOk_empty {common} (fun _ => rfl)", []
    if i.get("salu") is not None:
        return salu(where, i["salu"], common)
    if i.get("vopd") is not None:
        return vopd(where, i["vopd"], common)
    v = i.get("vint")
    if v is None and class_family(i["cls"]) == "VFP":
        return vfp(where, i, common)
    if v is None:
        raise Fail(f"{where}: no family lemma for form {form.get('name')} "
                   f"({'SALU' if form.get('salu') else 'not VINT'})")
    shape, entry = v["shape"], v["entry"]
    dsts, srcs = i["dsts"], i["srcs"]
    if shape in ("unary", "binary", "ternary"):
        return lanewise(where, shape, entry, v, common, dsts, srcs)
    if shape == "cndmask":
        return cndmask(where, entry, v, common)
    if shape == "cmp":
        return compare(where, entry, v, common, allow_x)
    if shape == "carry":
        return carry(where, entry, v, common)
    if shape == "readfirstlane":
        return readfirstlane(where, dsts, srcs, common)
    if shape in ("permlane16", "permlane16_x"):
        cross = "true" if shape.endswith("_x") else "false"
        r = dsts[0]["vgpr"] if dsts else None
        mv = int(((v.get("mods") or {}).get("mods")) or "0x0", 16)
        if mv & ~3:
            raise Fail(f"{where}: modifier word {mv:#x} beyond FI and BOUND_CTRL; the "
                       "permlane16 family takes FI and BOUND_CTRL only")
        if r is None or len(srcs) < 3 or srcs[0]["vgpr"] is None or srcs[1]["ssrc"] is None \
                or srcs[2]["ssrc"] is None:
            return permlane_k(where, cross, r, srcs, common, mv)
        a, k1, k2 = srcs[0]["vgpr"], srcs[1]["ssrc"], srcs[2]["ssrc"]
        if mv == 0:
            return (f"(wPerm {cross} {r} {a} {k1} {k2})",
                    f"instOk_perm {cross} {common} rfl rfl rfl (by body_rfl) rfl rfl rfl "
                    "rfl", [("v", r)])
        fi, bc = ("true" if mv & 1 else "false"), ("true" if mv & 2 else "false")
        return (f"(wPermFb {cross} {fi} {r} {a} {k1} {k2})",
                f"instOk_permFb {cross} {fi} {bc} rfl {common} rfl rfl rfl (by body_rfl) rfl "
                "rfl rfl rfl", [("v", r)])
    if shape.startswith("permlane16") and shape.endswith("_var"):
        raise Fail(f"{where}: lane op with per-lane VGPR selectors; the permlane16 family takes "
                   "SGPR or constant selectors")
    raise Fail(f"{where}: no family lemma for VINT shape {shape} ({entry})")


# The lane-wise shapes: (number of sources, mirror table, writes, InstOk lemma).
LANEWISE = {
    "unary": (1, MIRROR_U, "wUnary", "instOk_unary"),
    "binary": (2, MIRROR_B, "wBinary", "instOk_binary"),
    "binaryL": (2, MIRROR_BL, "wBinaryL", "instOk_binaryL"),
    "ternary": (3, MIRROR_T, "wTernary", "instOk_ternary"),
}


def lane_mods(where, entry, v):
    """The modifier word of a lane-wise instance, or Fail when the family does not take it."""
    m = v.get("mods") or {}
    if v.get("modpath"):
        raise Fail(f"{where}: DPP/SDWA encoding (modifier path); the lane-wise families take the "
                   "plain encodings")
    if any(b != 15 for b in m.get("bytes", [])):
        raise Fail(f"{where}: byte selections {m['bytes']} (16-bit halves); the lane-wise "
                   "families read and write whole 32-bit VGPRs")
    mv = int(m.get("mods", "0x0"), 16)
    if mv and entry not in MODS_ENTRIES:
        raise Fail(f"{where}: modifier word {m['mods']} (CLAMP, ABS/NEG or OP_SEL set); the "
                   "mirror lemma takes a zero modifier word")
    return mv


def lanewise(where, shape, entry, v, common, dsts, srcs):
    """A unary, binary (plain or lane-indexed) or ternary VINT instance."""
    if shape == "binary" and entry in MIRROR_BL:
        shape = "binaryL"
    nsrc, table, wname, lemma_name = LANEWISE[shape]
    mv = lane_mods(where, entry, v)
    if entry not in table:
        raise Fail(f"{where}: no lane-wise lemma ({wname[1:]} family) for {entry}")
    lem, fn = table[entry]
    if entry in MODS_ENTRIES:
        lem, fn = f"({lem} 0x{mv:x}#64 (by decide) (by decide))", f"({fn} 0x{mv:x}#64)"
    r = dsts[0]["vgpr"] if dsts else None
    ss = [src_term(o) for o in srcs[:nsrc]]
    if r is None or len(ss) < nsrc or None in ss:
        raise Fail(f"{where}: operands outside the {shape} family (destination not a VGPR or a "
                   "source not a VGPR, SGPR s0-s101 or constant)")
    return (f"({wname} {r} {fn} {' '.join(t for t, _ in ss)})",
            f"{lemma_name} {common} rfl rfl rfl {lem} (by body_rfl) rfl "
            f"{' '.join(p for _, p in ss)}", [("v", r)])


def cndmask(where, entry, v, common):
    """A `V_CNDMASK_B32` instance (`instOk_cnd`): VGPR destination, two lane sources, the
    condition VCC (VOP2), or VCC_LO or an SGPR `s0`-`s101` (VOP3 `src2`)."""
    c = v.get("cnd") or {}
    if v.get("modpath"):
        raise Fail(f"{where}: DPP/SDWA encoding (modifier path); the cndmask family takes the "
                   "plain encodings")
    if int(c.get("mods", "0x0"), 16):
        raise Fail(f"{where}: modifier word {c['mods']} (ABS/NEG set); the cndmask family takes a "
                   "zero modifier word")
    if c.get("half"):
        raise Fail(f"{where}: 16-bit half select; the cndmask family takes the B32 select")
    if entry != "rj_arith_v_cndmask_b32_w32":
        raise Fail(f"{where}: no cndmask mirror lemma for {entry}")
    r = c["d"]["vgpr"]
    a, b = src_term(c["a"]), src_term(c["b"])
    if r is None or a is None or b is None:
        raise Fail(f"{where}: operands outside the cndmask family (destination not a VGPR or a "
                   "source not a VGPR, SGPR s0-s101 or constant)")
    cond = c["cond"]
    if cond == "vcc":
        x, cp = ".vccLo", "(condIs_vcc _ _)"
    elif cond["ssrc"] is not None:
        x, cp = (f"(.sgpr {cond['ssrc']})",
                 "(condIs_scalar _ _ _ (scalarIs_sgpr (by decide)))")
    elif cond["vcclo"]:
        x, cp = ".vccLo", "(condIs_scalar _ _ _ (scalarIs_vccLo (by decide)))"
    else:
        raise Fail(f"{where}: condition not VCC, VCC_LO or an SGPR s0-s101")
    return (f"(wCnd {r} {a[0]} {b[0]} {x})",
            f"instOk_cnd {common} rfl rfl rfl mirrorC_cndmask (by body_rfl) rfl {a[1]} {b[1]} "
            f"{cp}", [("v", r)])


# The 32-bit integer compare entries (RjIsa.Logic.Cdna5.Auto.Cmp): entry -> (mirror lemma, lane
# predicate).
MIRROR_K = {
    f"rj_arith_v_cmp_{p}_{t}32_w32": (f"mirrorK_{p}_{t}32",
                                      f"icmp {'true' if t == 'i' else 'false'} .{q}")
    for p, q in (("eq", "equal"), ("ne", "notEqual"), ("lt", "less"), ("le", "lessEqual"),
                 ("gt", "greater"), ("ge", "greaterEqual"))
    for t in ("u", "i")
}
MIRROR_K.update({
    f"rj_arith_v_cmpx_{p}_{t}32_w32": (f"mirrorKx_{p}_{t}32",
                                       f"icmp {'true' if t == 'i' else 'false'} .{q}")
    for p, q in (("eq", "equal"), ("ne", "notEqual"), ("lt", "less"), ("le", "lessEqual"),
                 ("gt", "greater"), ("ge", "greaterEqual"))
    for t in ("u", "i")
})


def compare(where, entry, v, common, allow_x=False):
    """A 32-bit integer compare (`instOk_cmp`): VOPC commits to VCC, VOP3 to an SGPR. With
    `allow_x` (a memory program, `MI.xalu`) a VOPC CMPX commits to EXEC (`instOkX_cmpx`)."""
    c = v.get("cmp") or {}
    if v.get("modpath"):
        raise Fail(f"{where}: DPP/SDWA encoding (modifier path); the compare family takes the "
                   "plain encodings")
    if int(c.get("mods", "0x0"), 16):
        raise Fail(f"{where}: modifier word {c['mods']}; the compare family takes a zero modifier "
                   "word")
    if c.get("bits") != ["32", "32"] and c.get("bits") != [32, 32]:
        raise Fail(f"{where}: {c.get('bits')}-bit sources; the compare family takes 32-bit "
                   "integer compares")
    if c.get("constant"):
        raise Fail(f"{where}: constant predicate (V_CMP_F/T reads no source)")
    if c.get("commit") == "exec" and not allow_x:
        raise Fail(f"{where}: CMPX commits EXEC (not a plain issue; memory programs take it)")
    if entry not in MIRROR_K:
        raise Fail(f"{where}: no compare mirror lemma for {entry} (the family takes the 32-bit "
                   "integer EQ/NE/LT/LE/GT/GE entries)")
    lem, pred = MIRROR_K[entry]
    a, b = src_term(c["a"]), src_term(c["b"])
    if a is None or b is None:
        raise Fail(f"{where}: a source not a VGPR, SGPR s0-s101 or constant")
    if c["commit"] == "vcc":
        x, hi, pc, cells = ".vccLo", "true", "(commitIs_vcc _ rfl _)", [("vcclo",), ("vcchi",)]
    elif c["commit"] == "sdst":
        k = c["sd"]["sdst"]
        if k is None:
            raise Fail(f"{where}: scalar destination not an SGPR s0-s101 (VCC_LO through VOP3 is "
                       "outside the family)")
        x, hi, pc, cells = f"(.sgpr {k})", "false", "(commitIs_sdst _ rfl (by decide))", [("s", k)]
    else:
        return (f"(wCmpx ({pred}) {a[0]} {b[0]})",
                f"instOkX_cmpx {common} rfl rfl rfl {lem} (by body_rfl) (by decide) {a[1]} "
                f"{b[1]} (commitX_exec _ rfl _)", [("execlo",), ("exechi",)])
    return (f"(wCmp {x} {hi} ({pred}) {a[0]} {b[0]})",
            f"instOk_cmp {common} rfl rfl rfl {lem} (by body_rfl) (by decide) {a[1]} {b[1]} {pc} "
            "(by decide)", cells)


# The 32-bit carry entries (RjIsa.Logic.Cdna5.Auto.Carry): entry -> (mirror lemma, carry op,
# carry-in form).
MIRROR_Y = {
    f"rj_arith_v_{op}_co{'_ci' if ci else ''}_u32_w32": (
        f"mirrorY_{op}{'_ci' if ci else ''}", f".{op}", ci)
    for op in ("add", "sub", "subrev")
    for ci in (False, True)
}


def carry(where, entry, v, common):
    """A 32-bit carry op without CLAMP (`instOk_carry`): VGPR destination, two lane sources, the
    carry-in VCC (VOP2) or VCC_LO or an SGPR `s0`-`s101` (VOP3 `src2`), the carry-out committed
    to VCC (VOP2) or an SGPR `s0`-`s101` (VOP3)."""
    c = v.get("carry") or {}
    if v.get("modpath"):
        raise Fail(f"{where}: DPP/SDWA encoding (modifier path); the carry family takes the "
                   "plain encodings")
    if int(c.get("mods", "0x0"), 16):
        raise Fail(f"{where}: modifier word {c['mods']} (CLAMP set); the carry family takes a "
                   "zero modifier word")
    if entry not in MIRROR_Y:
        raise Fail(f"{where}: no carry mirror lemma for {entry} (the family takes the 32-bit "
                   "ADD/SUB/SUBREV carry entries)")
    lem, op, ci = MIRROR_Y[entry]
    r = c["d"]["vgpr"]
    a, b = src_term(c["a"]), src_term(c["b"])
    if r is None or a is None or b is None:
        raise Fail(f"{where}: operands outside the carry family (destination not a VGPR or a "
                   "source not a VGPR, SGPR s0-s101 or constant)")
    cin = c["cin"]
    if cin == "zero":
        wc, xc, pci = "false", ".vccLo", "(carryInIs_zero _ _ _)"
    elif cin == "vcc":
        wc, xc, pci = "true", ".vccLo", "(carryInIs_vcc _ _)"
    elif cin["ssrc"] is not None:
        wc, xc, pci = ("true", f"(.sgpr {cin['ssrc']})",
                       "(carryInIs_scalar _ _ _ (scalarIs_sgpr (by decide)))")
    elif cin["vcclo"]:
        wc, xc, pci = "true", ".vccLo", "(carryInIs_scalar _ _ _ (scalarIs_vccLo (by decide)))"
    else:
        raise Fail(f"{where}: carry-in not VCC, VCC_LO or an SGPR s0-s101")
    if (wc == "true") != ci:
        raise Fail(f"{where}: carry-in form does not match {entry}")
    if c["commit"] == "vcc":
        x, hi, pc, cells = ".vccLo", "true", "(commitIs_carry_vcc _ rfl _)", \
            [("vcclo",), ("vcchi",)]
    elif c["commit"] == "sdst":
        k = c["sd"]["sdst"]
        if k is None:
            raise Fail(f"{where}: carry-out destination not an SGPR s0-s101 (VCC_LO through VOP3 "
                       "is outside the family)")
        x, hi, pc, cells = f"(.sgpr {k})", "false", "(commitIs_carry_sdst _ rfl (by decide))", \
            [("s", k)]
    else:
        raise Fail(f"{where}: carry-out commits EXEC (not a plain issue)")
    return (f"(wCarry {r} {x} {hi} {op} {a[0]} {b[0]} {wc} {xc})",
            f"instOk_carry {common} rfl rfl rfl {lem} (by body_rfl) rfl {a[1]} {b[1]} {pci} {pc} "
            "(by decide)", [("v", r)] + cells)


# The SALU shapes (RjIsa.Logic.Cdna5.Auto.Salu `SShape`): the operand of the destination SGPR,
# the two-source shapes and the shapes that write SCC.
SALU_DST = {"s1": 1, "s1c": 1, "s2": 2, "s2c": 2, "sci": 2, "csel": 2}
SALU_TWO = {"s2", "s2c", "scmp", "sci", "csel"}
SALU_SCC = {"s1c", "s2c", "scmp", "sci"}


def ssrc_term(o):
    """(SrcK term, SSrc proof) of a scalar source, or None."""
    if o["ssrc"] is not None:
        return f"(.sgpr {o['ssrc']})", "(sSrc_sgpr (by decide))"
    if o["sconst"] is not None:
        return f"(.const {bv(o['sconst'])})", "(sSrc_const fun _ => rfl)"
    if o.get("execlo"):
        return "(.execLo)", "(sSrc_execLo (by decide))"
    return None


def salu(where, s, common):
    """A SALU instance of a 32-bit shape (`instOk_salu`)."""
    entry, sh, ops = s["entry"], s["shape"], s["ops"]
    if entry == MOVK:
        return movk(where, s, common)
    if sh is None:
        raise Fail(f"{where}: SALU spec outside the 32-bit shapes of the SALU family (64-bit "
                   "operands, SCC guard, MODE flags, EXEC argument or 16-bit immediate)")
    if entry not in MIRROR_S:
        raise Fail(f"{where}: no SALU mirror lemma for {entry}")
    if s["cross"]:
        raise Fail(f"{where}: an operand crosses a 64-bit selector region (diagnostics path)")
    if not s["nottmp"]:
        raise Fail(f"{where}: TTMP destination (lockedBody restores SCC)")
    _, lem, kern = MIRROR_S[entry]
    a = ssrc_term(ops[0]) if ops else None
    b = ssrc_term(ops[1]) if sh in SALU_TWO and len(ops) > 1 else None
    if a is None or (sh in SALU_TWO and b is None):
        raise Fail(f"{where}: a source not a 32-bit SGPR s0-s101 or a constant (16-bit "
                   "SALU sources are not taken)")
    if sh not in SALU_TWO:
        b, bp = ("(.const 0#32)", None), "(fun h => absurd h (by decide))"
    else:
        bp = f"(fun _ => {b[1]})"
    cells = []
    if sh in SALU_DST:
        o = ops[SALU_DST[sh]] if len(ops) > SALU_DST[sh] else {}
        if o.get("sdst") is None:
            raise Fail(f"{where}: destination not an SGPR s0-s101")
        d = f"(some {o['sdst']})"
        cells.append(("s", o["sdst"]))
    else:
        d = "none"
    if sh in SALU_SCC:
        cells.append(("status",))
    c = "true" if sh in SALU_SCC else "false"
    return (f"(wSalu {d} {c} ({kern}) {a[0]} {b[0]})",
            f"instOk_salu {common} rfl rfl rfl (by decide) (by decide) rfl rfl {lem} {a[1]} {bp} "
            "(by decide) rfl", cells)


# PERMLANE16/X16 with constant selectors, S_MOVK_I32 and V_READFIRSTLANE_B32
# (RjIsa.Logic.Cdna5.Auto.PermK, Movk, ReadFirstLane).
MOVK = "rj_arith_s_movk_i32"


def permlane_k(where, cross, r, srcs, common, mv):
    """A PERMLANE16/X16 instance whose selectors are SGPRs s0-s101 or constants, at least one a
    constant: `instOk_permK` for the modifier word `mv` 0, `instOk_permFbK` for FI and/or
    BOUND_CTRL (two SGPRs take `instOk_perm`, `instOk_permFb`)."""
    a = srcs[0]["vgpr"] if srcs else None
    ks = [ssrc_term(o) for o in srcs[1:3]]
    if r is None or a is None or len(ks) < 2 or None in ks:
        raise Fail(f"{where}: operands outside the permlane16 family (VGPR source and "
                   "destination, selectors SGPRs s0-s101 or constants)")
    if mv == 0:
        return (f"(wPermK {cross} {r} {a} {ks[0][0]} {ks[1][0]})",
                f"instOk_permK {cross} {common} rfl rfl rfl (by body_rfl) rfl rfl {ks[0][1]} "
                f"{ks[1][1]}", [("v", r)])
    fi, bc = ("true" if mv & 1 else "false"), ("true" if mv & 2 else "false")
    return (f"(wPermFbK {cross} {fi} {r} {a} {ks[0][0]} {ks[1][0]})",
            f"instOk_permFbK {cross} {fi} {bc} rfl {common} rfl rfl rfl (by body_rfl) rfl rfl "
            f"{ks[0][1]} {ks[1][1]}", [("v", r)])


def movk(where, s, common):
    """`S_MOVK_I32` (`instOk_movk`): the sign-extended 16-bit immediate into an SGPR s0-s101."""
    ops, ev = s["ops"], s.get("ev") or []
    if s["cross"]:
        raise Fail(f"{where}: the immediate or the destination is a crossing 64-bit selector "
                   "number (runForm takes the diagnostics path)")
    if not s["nottmp"]:
        raise Fail(f"{where}: TTMP destination (lockedBody restores SCC)")
    if len(ops) < 2 or ops[1].get("sdst") is None or not ev:
        raise Fail(f"{where}: destination not an SGPR s0-s101")
    imm = ev[0] % 0x10000
    v = imm | 0xFFFF0000 if imm & 0x8000 else imm
    k = ops[1]["sdst"]
    return (f"(wMovk {k} 0x{v:x}#32)",
            f"instOk_movk {common} rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl "
            "(by decide)", [("s", k)])


def readfirstlane(where, dsts, srcs, common):
    """`V_READFIRSTLANE_B32` (`instOk_rfl`): the source on the first EXEC lane (lane 0 for an
    empty EXEC) into an SGPR s0-s101."""
    k = dsts[0]["sdst"] if dsts else None
    if k is None:
        raise Fail(f"{where}: destination not an SGPR s0-s101 (VCC_LO, M0, EXEC, TTMP and NULL "
                   "destinations are not taken)")
    a = src_term(srcs[0]) if srcs else None
    if a is None:
        raise Fail(f"{where}: source not a VGPR, an SGPR s0-s101 or a constant")
    return (f"(wRfl {k} {a[0]})", f"instOk_rfl {common} rfl rfl rfl (by body_rfl) rfl {a[1]}",
            [("s", k)])


# Their footprint (`nw_`) arguments and `waitFree_` argument counts.
NW_ARGS_K = {"wPermK": " _ (fun _ => rfl) _ _ _", "wPermFbK": " _ _ (fun _ => rfl) _ _ _",
             "wMovk": " rfl _", "wRfl": " rfl _"}


# The wait classes whose body installs a target (RjIsa/Glue/Cdna5/ScalarCtrl.lean `sWaitSopp`):
# s_wait_idle (145), s_wait_loadcnt ... s_wait_tensorcnt (171-179 but s_wait_xcnt, 173, whose
# body is empty).
WAIT_CLASSES = {145, 171, 172, 174, 175, 176, 177, 178, 179}


def wait_inst(i):
    """(InstOkW proof text, target term) of a wait (`instOkW_wait`: a `PlainAlu` class whose body
    has no writes and installs `waitTarget cls SIMM16`), or None when `i` is no such wait."""
    if "error" in i or not i.get("plain") or i.get("empty") or i.get("cls") not in WAIT_CLASSES:
        return None
    words = ", ".join(f"{bv(w)}" for w in i["words"])
    d = f"(d := {{ cls := {i['cls']}, words := #[{words}] }})"
    t = f"(Glue.Cdna5.ScalarCtrl.waitTarget {i['cls']} {int(i['words'][0], 16) & 0xFFFF})"
    return (f"instOkW_wait {d} (by decide) (by decide) (by decide) (by rfl) rfl (fun _ => rfl)",
            t)


def waits_of(desc):
    """The target term each instruction of a described side installs (None: no wait)."""
    return [(wait_inst(i) or (None, None))[1] for i in desc]


def side(desc, lines, tag, code):
    """The instance theorems, program and footprint of one side."""
    asms = [a for _, _, a in lines]
    thms, prog, vg = [], [], set()
    for idx, i in enumerate(desc):
        asm = asms[idx] if idx < len(asms) else ""
        wt = wait_inst(i)
        w, proof, cells = ("wNone", wt[0], []) if wt else family(i, asm, tag)
        vg.update(cells)
        ok = fill(f"InstOkW b {code} {i['k']} {i['n']} {w} (some {wt[1]}) :=", 4, 6) if wt \
            else f"    InstOk b {code} {i['k']} {i['n']} {w} :="
        thms.append(f"/-- `{asm}` (class {i['cls']}) -/\n"
                    f"theorem {tag}{i['k']} (b : BitVec 64) :\n"
                    f"{ok}\n{fill(proof)}\n")
        prog.append((i["n"], w, f"{tag}{i['k']}"))
    return thms, prog, vg


def prog_text(tag, code, prog):
    head = f"def {tag}Prog : RjIsa.Logic.Cdna5.Auto.Prog := "
    items = [f"({n}, {w})" for n, w, _ in prog]
    lst = "[" + ", ".join(items) + "]"
    if len(head) + len(lst) > 100:
        lst = export_lean.lean_list(items, 4)
    oks = "".join(f"{t} b, " for _, _, t in prog)
    fp = [f"{'  ' * (j + 1)}(fpOk_cons (nw_{'wNone' if w == 'wNone' else w.split()[0][1:]}"
          f"{nw_args(w)})" for j, (_, w, _) in enumerate(prog)]
    fp = ("\n".join(fp) + " (fpOk_nil _)" + ")" * len(prog)) if prog else "  (fpOk_nil _)"
    return (f"/-- The {tag} program. -/\n"
            f"{head}{lst}\n\n"
            f"theorem {tag}Prog_ok (b : BitVec 64) : ProgOk b {code} 0 {tag}Prog :=\n"
            f"{fill(f'⟨{oks}rfl⟩' if prog else 'rfl')}\n\n"
            f"theorem {tag}Prog_fp : FpOk {tag}Fp {tag}Prog :=\n"
            f"{fp}\n")


def progw_text(tag, code, prog, waits):
    """The program of a side, its issues installing the targets `waits` (the wait layer,
    RjIsa/Logic/Cdna5/Auto/Wait.lean): `<tag>Waits`, `ProgOkW` (a plain instruction's `InstOk`
    lifted by `InstOk.w`), `ProgTF` (no write reads the wait target) and `prog_text`'s
    footprint."""
    text = prog_text(tag, code, prog)
    head, rest = text.split(f"theorem {tag}Prog_ok ", 1)
    fp = rest[rest.index(f"theorem {tag}Prog_fp "):]
    items = [f"some {t}" if t else "none" for t in waits]
    lhs = f"def {tag}Waits : List (Option WaitTarget) := "
    lst = "[" + ", ".join(items) + "]"
    if len(lhs) + len(lst) > 100:
        lst = export_lean.lean_list(items, 4)
    oks = "".join(f"{t} b, " if w else f"({t} b).w, " for (_, _, t), w in zip(prog, waits))
    tf = [f"{'  ' * (j + 1)}(progTF_cons (fun _ _ => rfl)" for j in range(len(prog))]
    tf = ("\n".join(tf) + " progTF_nil" + ")" * len(prog)) if prog else "  progTF_nil"
    return (f"{head}/-- The targets the {tag} program's issues install. -/\n{lhs}{lst}\n\n"
            f"theorem {tag}Prog_ok (b : BitVec 64) : ProgOkW b {code} 0 {tag}Prog {tag}Waits :=\n"
            f"{fill(f'⟨{oks}rfl⟩' if prog else 'rfl')}\n\n"
            f"theorem {tag}Prog_tf : ProgTF {tag}Prog :=\n{tf}\n\n{fp}")


def wf_text(tag, prog):
    """`<tag>Prog_wf : ProgWF <tag>Prog` (no write reads the wait counters)."""
    wf = [f"{'  ' * (j + 1)}(progWF_cons (waitFree_{w.strip('()').split()[0]}"
          f"{' _' * WF_ARGS[w.strip('()').split()[0]]})" for j, (_, w, _) in enumerate(prog)]
    wf = ("\n".join(wf) + " progWF_nil" + ")" * len(prog)) if prog else "  progWF_nil"
    return f"theorem {tag}Prog_wf : ProgWF {tag}Prog :=\n{wf}\n"


# The explicit arguments of each family's `waitFree_` lemma
# (RjIsa/Logic/Cdna5/Auto/MachineRel.lean).
WF_ARGS = {"wNone": 0, "wUnary": 3, "wBinary": 4, "wBinaryL": 4, "wTernary": 5, "wPerm": 5,
           "wSalu": 5, "wCnd": 4, "wCmp": 5, "wCarry": 8, "wVfpB": 5, "wVopd": 8,
           "wPermFb": 6}
WF_ARGS.update({"wPermK": 5, "wPermFbK": 6, "wMovk": 2, "wRfl": 2})


def nw_args(w):
    if w == "wNone":
        return ""
    parts = w.strip("()").split()
    if parts[0] in NW_ARGS_K:
        return NW_ARGS_K[parts[0]]
    if parts[0] == "wUnary":
        return " (fun _ => rfl) _ _"
    if parts[0] in ("wBinary", "wBinaryL"):
        return " (fun _ => rfl) _ _ _"
    if parts[0] == "wTernary":
        return " (fun _ => rfl) _ _ _ _"
    if parts[0] == "wPerm":
        return " _ (fun _ => rfl) _ _ _"
    if parts[0] == "wPermFb":
        return " _ _ (fun _ => rfl) _ _ _"
    if parts[0] == "wCnd":
        return " (fun _ => rfl) _ _ _"
    if parts[0] == "wSalu":
        return " rfl rfl _ _ _"
    if parts[0] == "wCmp":
        return " rfl rfl _ _ _"
    if parts[0] == "wCarry":
        return " (fun _ => rfl) rfl rfl _ _ _ _ _"
    if parts[0] == "wVfpB":
        return " (fun _ => rfl) _ _ _ _"
    if parts[0] == "wVopd":
        return " (fun _ => rfl) (fun _ => rfl) _ _ _ _ _ _"
    raise Fail(f"no footprint lemma for {w}")


def footprint(tag, cells):
    vgprs = sorted(c[1] for c in cells if c[0] == "v")
    sgprs = sorted(c[1] for c in cells if c[0] == "s")
    status = ("status",) in cells
    vcc = [c[0] for c in cells if c[0] in ("vcclo", "vcchi")]
    cond = " || ".join(f"r == {r}" for r in vgprs) or "false"
    what = "the VGPRs it writes"
    if sgprs or status or vcc:
        what = "the VGPRs, SGPRs" + (", VCC" if vcc else "") + \
            (" and STATUS" if status else "") + " it writes"
    text = (f"/-- The {tag} side's footprint: the PC and {what}. -/\n"
            f"def {tag}Fp : RjIsa.Logic.Export.Footprint\n"
            f"  | .pcLo | .pcHi => true\n"
            f"  | .vgpr {'r' if vgprs else '_'} _ => {cond}\n")
    if sgprs:
        text += f"  | .sgpr k => {' || '.join(f'k == {k}' for k in sgprs)}\n"
    if status:
        text += "  | .status => true\n"
    if "vcclo" in vcc:
        text += "  | .vccLo => true\n"
    if "vcchi" in vcc:
        text += "  | .vccHi => true\n"
    if ("execlo",) in cells:
        text += "  | .execLo | .execHi => true\n"
    return text + "  | _ => false\n"


CELL_TEXT = {"status": ".status", "vcclo": ".vccLo", "vcchi": ".vccHi", "execlo": ".execLo",
             "exechi": ".execHi"}
CELL_NAME = {"status": "SCC", "vcclo": "VCC_LO", "vcchi": "VCC_HI", "execlo": "EXEC_LO",
             "exechi": "EXEC_HI"}


def cell_text(c):
    return f"(.sgpr {c[1]})" if c[0] == "s" else CELL_TEXT[c[0]]


def cell_name(c):
    return f"s{c[1]}" if c[0] == "s" else CELL_NAME[c[0]]


def out_cells(g):
    """The live-out cells of the contract (`.cell`/`.key` items; `.scc` as STATUS)."""
    out = []
    for it in g["items"]:
        m = re.fullmatch(r"\.cell \(\.sgpr (\d+)\)", it) or \
            re.fullmatch(r"\.key \(\.cell \(\.sgpr (\d+)\)\) \S+", it)
        if m:
            out.append(("s", int(m.group(1))))
        elif it.startswith(".key .scc "):
            out.append(("status",))
        else:
            v = re.fullmatch(r"\.cell \.(vccLo|vccHi)", it) or \
                re.fullmatch(r"\.key \(\.cell \.(vccLo|vccHi)\) \S+", it)
            if v:
                out.append((v.group(1).lower(),))
    return out


def lane_regs(g):
    rs = []
    for it in g["items"]:
        m = re.match(r"\.lanes (\d+) ", it)
        if m:
            rs.append(int(m.group(1)))
    return rs


def goal_module(g, module, entry):
    text = export_lean.render5(g, module, entry)
    text = text.replace(f"RjIsa.Logic.Export.Cdna5.Gen.{module}", f"{NS}.Gen.{module}")
    text = text.replace("Generated by `tools/isadiff/export_lean.py --arch cdna5`",
                        "Generated by `tools/isadiff/auto5.py` (the `export_lean.py --arch cdna5` "
                        "goal)")
    return text


def describe_sides(g):
    """The describe objects of the two sides."""
    return describe(g["old"][1]), describe(g["new"][1])


def forms_of(desc):
    """{"old": [[class id, words], ...], "new": ...} of the described sides."""
    return {s: [[i.get("cls"), i.get("n")] for i in d] for s, d in zip(("old", "new"), desc)}


def mem_side(desc, lines, tag, code, insts):
    """The instance theorems, machine-level program items, footprint cells and footprint proofs
    of one side of a memory goal: `insts` are the export's memory instructions (`mem_plan`)."""
    asms = [a for _, _, a in lines]
    at = {i["k"]: i for i in insts}
    thms, items, oks, fps, cells = [], [], [], [], set()
    for idx, i in enumerate(desc):
        asm = asms[idx] if idx < len(asms) else ""
        words = ", ".join(f"{bv(w)}" for w in i.get("words", []))
        d = f"(d := {{ cls := {i.get('cls')}, words := #[{words}] }})"
        name, k, n = f"{tag}{i['k']}", i["k"], i.get("n")
        m = at.get(k)
        if "error" in i:
            raise Fail(f"instruction {k} ({tag}) {asm.split()[0] if asm else ''}: does not decode")
        if m and m["kind"] == "load":
            a = f"(sA {m['B']} {export_lean.lean_int(m['off'])})"
            stmt = f"LoadOk b {code} {k} {n} {m['D']} {m['cnt']} {a}"
            proof = (f"loadOk_of {d} (by decide) (by rfl) rfl rfl rfl rfl (fun _ => rfl) "
                     "(by decide) (by decide) (by decide)")
            items.append(f".load {n} {m['D']} {m['cnt']} {a}")
            oks.append(f"{name} b")
            fps.append("(by decide)")
            cells.update(("s", m["D"] + j) for j in range(m["cnt"]))
        elif m and m["kind"] == "store":
            stmt = (f"StoreAt b {code} {k} {n} {m['cnt']} {m['S']} {m['V']} {m['R']} "
                    f"{m['ioff']}")
            proof = (f"storeAt_of {d} (by decide) (by rfl) rfl rfl rfl rfl "
                     f"({'.inl' if m['cnt'] == 1 else '.inr'} rfl) "
                     "⟨by decide, by decide, rfl, by decide, rfl⟩ (by decide) (by decide) rfl rfl "
                     "rfl rfl")
            items.append(f".store {n} {m['cnt']} {m['S']} {m['V']} {m['R']} {m['ioff']} {m['C']}")
            oks.append(f"{name} b")
        elif m and m["kind"] == "brz":
            j = m["j"]
            stmt = f"BrOk b {code} {k} {n} {j}"
            proof = (f"brOk_of {d} (by decide) (by decide) (by decide) (by rfl) rfl (by decide) "
                     "(bodyRun_brz rfl (by decide) rfl rfl)")
            items.append(f".brz {n} {j}")
            oks.append(f"{name} b")
        else:
            wt = wait_inst(i)
            if wt:
                stmt = f"InstOkW b {code} {k} {n} wNone (some {wt[1]})"
                proof = wt[0]
                items.append(f".alu {n} wNone (some {wt[1]})")
                oks.append(f"{name} b")
                fps.append("nw_wNone")
            else:
                w, proof, cs = family(i, asm, tag, allow_x=True)
                cells.update(cs)
                if w.startswith("(wCmpx "):
                    stmt = f"InstOkX b {code} {k} {n} {w}"
                    items.append(f".xalu {n} {w}")
                    oks.append(f"{name} b")
                    fps.append("nw_wCmpx rfl rfl _ _ _")
                else:
                    stmt = f"InstOk b {code} {k} {n} {w}"
                    items.append(f".alu {n} {w} none")
                    oks.append(f"({name} b).w")
                    fps.append(f"nw_{'wNone' if w == 'wNone' else w.split()[0][1:]}{nw_args(w)}")
        thms.append(f"/-- `{asm}` (class {i.get('cls')}) -/\n"
                    f"theorem {name} (b : BitVec 64) :\n{fill(stmt + ' :=', 4, 6)}\n"
                    f"{fill(proof)}\n")
    return thms, items, oks, fps, cells


def mem_footprint(tag, cells):
    """`footprint` for a memory goal's side (VGPRs and SGPRs; the loads write SGPRs)."""
    text = footprint(tag, cells)
    return text.replace("the PC and the VGPRs it writes", "the PC and the registers it writes")


def mem_shifts(reads, ind):
    """The offset rewrites of a memory proof: for each scalar load of a base at an offset `o`
    inside another load of that base at a lower offset `m` (the lowest such), the byte index of
    `o` is the one of `m` plus `o - m` (`smemAddr_toNat_shift`), since the access at `m` does not
    wrap (`InBounds`, the hypothesis `hin`). Lines at indent `ind`, or [] when no load lies
    inside another."""
    lines, j = [], 0
    groups = {}
    for r in reads:
        if r["off"] >= 0:
            groups.setdefault((r["lo"], r["hi"]), []).append(r)
    for (lo, hi), rs in groups.items():
        for src in sorted({r["off"] for r in rs}):
            o = src & ~3
            cover = [r for r in rs if (r["off"] & ~3) < o < (r["off"] & ~3) + r["size"]]
            if not cover:
                continue
            c = min(cover, key=lambda r: (r["off"] & ~3, -r["size"]))
            m, z = c["off"], c["size"]
            d = o - (m & ~3)
            lines += [
                fill(f"have w{j} := hin .read (smemAddr ({lo}) ({hi}) "
                     f"{export_lean.lean_int(m)}) {z} (by simp [accesses])", ind, ind + 2),
                fill(f"have o{j} := smemAddr_toNat_shift (lo := {lo}) (hi := {hi}) "
                     f"(o := {export_lean.lean_int(src)}) (m := {export_lean.lean_int(m)}) "
                     f"(d := {d}) (by decide) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left "
                     f"(by decide) _) w{j})", ind, ind + 2)]
            j += 1
    if lines:
        lines.append(" " * ind + "clear hin")
    return lines


def mem_proof_module(g, module, entry, goal_ns, goal_import, desc=None):
    """The proof of a memory goal (`MemGoal`, `memGoal_of`): the instance theorems of both sides
    (the loads `loadOk_of`, the stores `storeAt_of`, the waits `instOkW_wait`, the ALU instructions
    their families), the machine-level programs (`MProg`) with their coverage (`MOk`) and
    footprints (`MFpOk`), and `goal_holds`: the witness of `MemPre`, the accesses of each run
    among `accesses`, the stores' run-time conditions (`MCond`), the live-out cells and the
    stores' bytes compared with `lane_simp` (the rewrites of `RjIsa.Logic.Cdna5.MemLift.Compare`
    in the context, and `mem_shifts`' offset rewrites from the in-bounds hypothesis)."""
    mp = g["mem"]
    (_, _, old_lines), (_, _, new_lines) = g["old"], g["new"]
    d_old, d_new = desc or describe_sides(g)
    t_old, i_old, ok_old, fp_old, v_old = mem_side(d_old, old_lines, "old", "oldCode", mp["old"])
    t_new, i_new, ok_new, fp_new, v_new = mem_side(d_new, new_lines, "new", "newCode", mp["new"])
    rs = lane_regs(g)
    xs = [c for c in out_cells(g) if c in v_old | v_new]
    if (g["mode"] >> 12) & 0xFF:
        raise Fail(f"compare: MODE {g['mode']:#x} selects VGPR-MSB banks (the generated theorems "
                   "need MODE[19:12] = 0)")
    msb = ("Proofs.Pr247220.msb_f0 rfl" if g["mode"] == 0xF0 else
           f"msb_of_mode (m := 0x{g['mode']:08X}#32) rfl (by decide)")
    mode_import = "" if g["mode"] == 0xF0 else "import RjIsa.Logic.Export.Cdna5.Auto.Mode\n"
    rsl = "[" + ", ".join(str(r) for r in rs) + "]"
    xsl = "[" + ", ".join(cell_text(c) for c in xs) + "]"
    loads = {i["cnt"] for s in ("old", "new") for i in mp[s] if i["kind"] == "load"}
    lw = {1: "loadW_one", 2: "loadW_two", 3: "loadW_three", 4: "loadW_four"}
    facts = ["readCell_postW_eq", "execOf_postW", "cellAfter_word", "MemLift.okWrite_sgpr"] + \
        [lw[c] for c in sorted(loads)]
    br = any(i.startswith(".brz") for i in i_old + i_new)
    if br:
        for side in ("old", "new"):
            kinds = [i["kind"] for i in mp[side]]
            if kinds.count("brz") != 1:
                raise Fail(f"compare memory: the {side} side has {kinds.count('brz')} "
                           "S_CBRANCH_EXECZ; the generated comparison takes one on each side")
            if "store" in kinds[:kinds.index("brz")]:
                raise Fail(f"compare memory: a {side} store before the branch (the taken "
                           "branches' bytes would differ from the entry's)")
        if rs or xs:
            raise Fail("compare memory: a branch with compared live-out registers (the "
                       "generated comparison takes the bytes only)")
    if br or any(i.startswith(".xalu") for i in i_old + i_new):
        facts += ["cellAfter_wCmpx", "execOf_wCmpx", "getElem_cmpMask", "getElem_permWr"]
    if br:
        facts.append("brPost_of_ne")
    facts_text = "\n".join(f"  have e{j} := @{f}" for j, f in enumerate(facts))
    sat = "[" + ", ".join(f"({r}, 0x{v:x}#32)" for r, v in mp["sat"]) + "]"
    unf = "oldProg, newProg, mrun, MI.wave, MI.mem, sA"

    def prog(tag, items, oks, fps, code):
        lst = export_lean.lean_list(items, 4)
        return (f"/-- The {tag} program. -/\n"
                f"def {tag}Prog : MProg := {lst}\n\n"
                f"theorem {tag}Prog_ok (b : BitVec 64) : MOk b {code} 0 {tag}Prog :=\n"
                f"{fill('⟨' + ''.join(o + ', ' for o in oks) + 'rfl⟩' if oks else 'rfl')}\n\n"
                f"theorem {tag}Prog_fp : MFpOk {tag}Fp {tag}Prog :=\n"
                f"{fill('⟨' + ''.join(p + ', ' for p in fps) + 'trivial⟩' if fps else 'trivial')}\n")

    def acc(tag, insts, other):
        head = (f"  case acc{other} =>\n    intro s M _ a ha\n" +
                ("    replace ha := macc_sub _ _ ha\n" if br else "") +
                f"    simp only [{tag}Prog, {'maccN' if br else 'macc'}, mrun, MI.acc, MI.wave, MI.mem, List.mem_append,\n"
                "      List.mem_singleton, List.mem_cons, List.mem_nil_iff, or_false, false_or,\n"
                "      List.nil_append, List.append_nil] at ha\n")
        if not insts:
            return head
        pick = " | ".join("rfl" for _ in insts)
        return head + (f"    rcases ha with {pick}\n"
                       "    all_goals (simp only [accesses, stAddr, sA]; lane_simp)\n")

    def cond(tag, other):
        return (f"  case c{other} =>\n    intro s M _\n" +
                ("    apply mcond_of\n" if br else "") +
                f"    (simp only [{tag}Prog, {'MCondN' if br else 'MCond'}, MI.cond, mrun, MI.wave, MI.mem, sA, true_and,\n"
                "      and_true]) <;> lane_simp\n")

    if rs:
        lanes = ("    · obtain ⟨r, hr', l, hl, rfl⟩ := mem_lanesOf hx\n"
                 "      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'\n"
                 f"      rcases hr' with {' | '.join('rfl' for _ in rs)}\n"
                 f"      all_goals (simp only [{unf}]; lane_equiv)\n")
    else:
        lanes = "    · obtain ⟨r, hr', -⟩ := mem_lanesOf hx\n      simp at hr'\n"
    if xs:
        cells = ("    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx\n"
                 f"      rcases hx with {' | '.join('rfl' for _ in xs)}\n" +
                 "".join(f"      · -- {cell_name(c)}\n        simp only [{unf}]\n"
                         "        cell_equiv\n" for c in xs))
    else:
        cells = "    · simp at hx\n"
    shifts = "".join(f"{x}\n" for x in mem_shifts(mp.get("reads", []), 4))
    hin = "hin" if shifts else "_"
    cs = (f"  case cs =>\n    intro s M _ {hin} x hx\n{shifts}"
          "    rcases List.mem_append.1 hx with hx | hx\n" + lanes + cells)

    so = [i for i in mp["old"] if i["kind"] == "store"]
    sn = [i for i in mp["new"] if i["kind"] == "store"]
    if len(so) != len(sn) or any(a["cnt"] != b["cnt"] for a, b in zip(so, sn)):
        raise Fail(f"compare memory: old stores {[a['asm'] for a in so]}, new "
                   f"{[b['asm'] for b in sn]}: the generated comparison pairs the stores in "
                   "order, of equal sizes")

    def stores(j, ind):
        """The comparison of the first `j` stores (`storeMem_eq'`: the bytes before, the EXEC
        masks, the addresses, the data on the EXEC lanes), the last one outermost; the first
        line unindented, the others at `ind`."""
        p = " " * ind
        if j == 0:
            return "rfl\n"
        data = ("refine fun l hl he => laneByte_eq1 ?_" if so[j - 1]["cnt"] == 1 else
                "refine fun l hl he => laneByte_eq2 ?_ ?_")
        return ("apply storeMem_eq'\n"
                f"{p}· " + stores(j - 1, ind + 2) +
                f"{p}· -- memory/store{j}/exec\n{p}  mem_equiv\n"
                f"{p}· -- memory/store{j}/address\n{p}  simp only [stAddr]\n{p}  mem_equiv\n"
                f"{p}· -- memory/store{j}/data\n{p}  {data}\n"
                f"{p}  all_goals (revert he; mem_equiv)\n")

    # With a branch on each side (`ite_snd_eq`): both taken keep the entry's bytes, one taken
    # without the other contradicts the equal EXEC masks, both not taken compare the stores.
    brs = ("    refine ite_snd_eq (fun _ _ => rfl) ?_ ?_ fun h₁ h₂ => ?_\n"
           "    · -- memory/branch\n      branch_equiv\n"
           "    · -- memory/branch\n      branch_equiv\n"
           "    rw [brPost_of_ne _ _ h₁, brPost_of_ne _ _ h₂]\n    clear h₁ h₂\n") if br else ""
    mem = (f"  case mem =>\n    intro s M _ {hin}\n{shifts}    simp only [{unf}]\n{brs}" +
           (f"    {stores(len(so), 4)}" if so else ""))
    doc = "\n".join([
        f"# Automated proof: {entry['title']}", "",
        *export_lean.wrap(f"Generated by `tools/isadiff/auto5.py` from `{entry['case']}` (region "
                          f"`{g['region']}`); do not edit. The goal is `{goal_ns}.goal`, a "
                          "memory goal (`MemGoal`) on the gfx1250 wave machine with memory."), "",
        *export_lean.wrap(f"old: {len(d_old)} instruction(s), new: {len(d_new)}; memory: "
                          f"{len(mp['old'])} + {len(mp['new'])} instruction(s), "
                          f"{len(mp['acc'])} listed access(es); " + "; ".join(
                              ([f"live-out lanes of {', '.join('v' + str(r) for r in rs)}"]
                               if rs else []) +
                              ([f"written live-out cells {', '.join(cell_name(c) for c in xs)}"]
                               if xs else []) + ["the data memory"]) + ".")])
    opens = fill(f"open {goal_ns} (oldCode newCode oldBase newBase contract accesses goal)", 0, 2)
    return f"""-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Auto.Mem
import RjIsa.Logic.Cdna5.MemLift.Compare
import RjIsa.Logic.Export.Cdna5.Proofs.Pr247220
{mode_import}import {goal_import}

/-!
{doc}
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace {NS}.{module}

open RjIsa RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjIsa.Logic.Export.Cdna5.Auto
{opens}

{chr(10).join(t_old)}
{chr(10).join(t_new)}
{mem_footprint("old", v_old)}
{mem_footprint("new", v_new)}
{prog("old", i_old, ok_old, fp_old, "oldCode")}
{prog("new", i_new, ok_new, fp_new, "newCode")}
/-- **The exported goal holds.** -/
theorem goal_holds : goal := by
{facts_text}
{fill(f"refine memGoal_of (rs := {rsl}) (xs := {xsl}) (W₁ := oldFp) (W₂ := newFp) "
      f"(P₁ := oldProg) (P₂ := newProg) ?sat ({msb}) (by decide) (by decide) (oldProg_ok _) "
      "(newProg_ok _) (targetsOk_zero _) (targetsOk_zero _) ?clk ?acc₁ ?acc₂ ?c₁ ?c₂ oldProg_fp "
      "newProg_fp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ?cs ?mem (by decide)", 2, 4)}
  case sat =>
{fill(f"exact RjIsa.Logic.Export.Cdna5.memPre_sat_of (RjIsa.Logic.Export.Cdna5.pre_withSgprs "
      f"contract {sat} (by decide) rfl) (RjIsa.Logic.Export.Cdna5.sleep_withSgprs _ _) "
      "(by decide) (by decide) (by decide) (by decide)", 4, 6)}
  case clk =>
    intro inp c w M
    simp only [accesses, readCell_withClocks]
{acc("old", mp["old"], "₁")}{acc("new", mp["new"], "₂")}{cond("old", "₁")}{cond("new", "₂")}{cs}{mem}
end {NS}.{module}
"""


def proof_module(g, module, entry, goal_ns, goal_import, desc=None, refill=False):
    if g.get("mem"):
        return mem_proof_module(g, module, entry, goal_ns, goal_import, desc)
    (old_pc, old_words, old_lines), (new_pc, new_words, new_lines) = g["old"], g["new"]
    d_old, d_new = desc or describe_sides(g)
    t_old, p_old, v_old = side(d_old, old_lines, "old", "oldCode")
    t_new, p_new, v_new = side(d_new, new_lines, "new", "newCode")
    # Regions that wait, or a goal over `PreWait`: the wait layer (`InstOkW`, `ProgOkW`, the V5
    # theorems over `ReadyW waits`, RjIsa/Logic/Cdna5/Auto/Wait.lean; `waits` is the goal
    # module's list of the regions' targets).
    wl = g.get("pre") == "PreWait" or bool(g.get("targets"))
    rs = lane_regs(g)
    written = v_old | v_new
    xs = [c for c in out_cells(g) if c in written]
    if not rs and not xs:
        raise Fail("compare: the contract observes no VGPR lanes and no cell the regions write")
    # The proofs take only VGPR-MSB bank 0 from MODE: its field MODE[19:12] must be 0
    # (`msb_f0` for MODE 0xf0, `msb_of_mode` of `Auto/Mode.lean` for any other such MODE).
    if (g["mode"] >> 12) & 0xFF:
        raise Fail(f"compare: MODE {g['mode']:#x} selects VGPR-MSB banks (the generated theorems "
                   "need MODE[19:12] = 0)")
    msb = ("Proofs.Pr247220.msb_f0 rfl" if g["mode"] == 0xF0 else
           f"msb_of_mode (m := 0x{g['mode']:08X}#32) rfl (by decide)")
    mode_import = "" if g["mode"] == 0xF0 else "import RjIsa.Logic.Export.Cdna5.Auto.Mode\n"
    if refill:
        return refill_module(g, module, entry, goal_ns, goal_import, d_old, d_new, t_old, p_old,
                             v_old, t_new, p_new, v_new, rs, xs, msb, mode_import)
    rsl ="[" + ", ".join(str(r) for r in rs) + "]"
    xsl = "[" + ", ".join(cell_text(c) for c in xs) + "]"
    cs = f"(lanesOf {rsl})" if not xs else f"(lanesOf {rsl} ++ {xsl})"
    keep = "[" + ", ".join(str(r) for r in g["keep"]) + "]"
    pick = " | ".join("rfl" for _ in rs)
    doc = "\n".join([
        f"# Automated proof: {entry['title']}", "",
        *export_lean.wrap(f"Generated by `tools/isadiff/auto5.py` from `{entry['case']}` (region "
                          f"`{g['region']}`); do not edit. The goal is `{goal_ns}.goal`."), "",
        *export_lean.wrap(f"old: {len(d_old)} instruction(s), new: {len(d_new)}; " + "; ".join(
            ([f"live-out lanes of {', '.join('v' + str(r) for r in rs)}"] if rs else []) +
            ([f"written live-out cells {', '.join(cell_name(c) for c in xs)}"] if xs else [])) +
            ".")])
    opens = fill(f"open {goal_ns} (oldCode newCode oldBase newBase goal keep"
                 f"{' waits' if wl else ''})", 0, 2)
    progs = ("(progA_of (oldProg_ok oldBase) oldProg_fp (by decide) ⟨rfl, rfl⟩) "
             "(progA_of (newProg_ok newBase) newProg_fp (by decide) ⟨rfl, rfl⟩)")
    if wl:
        progs = ("(progAW_of (oldProg_ok oldBase) oldProg_fp waits_ok.1 (by decide) ⟨rfl, rfl⟩) "
                 "(progAW_of (newProg_ok newBase) newProg_fp waits_ok.2 (by decide) ⟨rfl, rfl⟩)")
    # Memory in flight at the entry: the goal over `PreInflight` (`goal_of_autoI`, ...) and the
    # machine theorem for any inputs (`machineRel`).
    fl = bool(g.get("inflight"))
    ga, gc, ka = ("goal_of_autoI", "goal_of_autoI'", "keep_of_autoI") if fl else \
        ("goal_of_auto", "goal_of_auto'", "keep_of_auto")
    # The goal's precondition is satisfiable: no constraints and no input masks (`rfl rfl`), or
    # for `PreInflight` the constraints checked on `satState` (`preInflight_sat_of`).
    sat = "(preInflight_sat_of _ (by decide) rfl)" if fl else "rfl rfl"
    if not xs:
        goal_pf = fill(f"{ga} (equivAt oldBase newBase) {sat} "
                       f"({msb}) (lanesOf_cover _) {progs} (by decide)")
        keep_pf = fill(f"{ka} (ks := {keep}) (equivAt oldBase newBase) "
                       f"({msb}) (lanesOf_cover _) {progs} (by decide)")
    else:
        goal_pf = fill(f"{gc} (xs := {xsl}) (equivAt oldBase newBase) {sat} "
                       f"({msb}) (lanesOf_cover' _ _) "
                       f"(fun _ hx => List.mem_append_right _ hx) {progs} (by decide)")
        keep_pf = fill(f"{ka} (ks := {keep}) (equivAt oldBase newBase) "
                       f"({msb}) (lanesOf_cover' _ _) {progs} (by decide)")
    if wl:
        # The goal's precondition (`Pre`, or `PreWait contract waits`) is satisfiable and implies
        # `ReadyW waits` (`Pre`: every counter is 0).
        pw = g.get("pre") == "PreWait"
        sat = "(preWait_sat_of _ _ (by decide) rfl)" if pw else "(pre_sat _ rfl rfl)"
        hpre = (f"(fun _ hs => readyW_of_preWait (fun _ h => h) ({msb}) hs)" if pw else
                f"(fun _ hs => readyW_of_pre ({msb}) hs)")
        cover = "(lanesOf_cover' _ _)" if xs else "(lanesOf_cover _)"
        hxs = "(fun _ hx => List.mem_append_right _ hx)" if xs else "(fun _ h => nomatch h)"
        goal_pf = fill(f"goal_of_autoW (xs := {xsl}) (equivAt oldBase newBase) {sat} {hpre} "
                       f"{cover} {hxs} {progs} (by decide)")
        keep_pf = fill(f"keep_of_autoW (ks := {keep}) (equivAt oldBase newBase) {hpre} {cover} "
                       f"{progs} (by decide)")
    fl_import = ("import RjIsa.Logic.Export.Cdna5.Auto.Inflight\n"
                 "import RjIsa.Logic.Cdna5.Auto.MachineRel\n") if fl else ""
    wf = f"\n{wf_text('old', p_old)}\n{wf_text('new', p_new)}" if fl else ""
    w_import = ("import RjIsa.Logic.Export.Cdna5.Auto.Wait\n"
                "import RjIsa.Logic.Cdna5.Auto.MachineWait\n") if wl else ""
    if wl:
        progs_text = (f"{progw_text('old', 'oldCode', p_old, waits_of(d_old))}\n"
                      f"{progw_text('new', 'newCode', p_new, waits_of(d_new))}")
        wf += ("\n/-- The targets the two programs install are among the goal's `waits`. -/\n"
               "theorem waits_ok :\n"
               "    (∀ t ∈ targets oldWaits, t ∈ waits) ∧ (∀ t ∈ targets newWaits, t ∈ waits) :=\n"
               "  by decide\n")
        pre_alu, rg = "(ReadyW waits)", "regionW waits"
        eq_doc = ("/-- **V5**: from every `Ready` wave whose wait counters satisfy `waits` "
                  "(`ReadyW`) the two sides\nat `b₁`, `b₂` run to their ends on the plain issue "
                  "machine and agree on the live-out lanes. -/")
        eq_call = ("  equiv_of_progsW (by decide) (by decide) (oldProg_ok b₁) (newProg_ok b₂) "
                   "oldProg_tf newProg_tf\n    waits_ok fun s hr x hx => by")
        mstmt = fill(f"MEquivW inp waits {cs} b₁ oldCode b₂ newCode :=", 4, 6)
        mpf, mdoc = "  liftW hrel hp (equivAt b₁ b₂)", "`RjIsa.Logic.Cdna5.Auto.liftW`"
    else:
        progs_text = (f"{prog_text('old', 'oldCode', p_old)}\n"
                      f"{prog_text('new', 'newCode', p_new)}")
        pre_alu, rg = "Ready", "region"
        eq_doc = ("/-- **V5**: from every `Ready` wave the two sides at `b₁`, `b₂` run to their "
                  "ends on the plain\nissue machine and agree on the live-out lanes. -/")
        eq_call = ("  equiv_of_progs (by decide) (by decide) (oldProg_ok b₁) (newProg_ok b₂) "
                   "fun s hr x hx => by")
        mstmt = fill(f"Examples.Cdna5.Machine.MEquiv inp {cs} b₁ oldCode b₂ newCode :=", 4, 6)
        mpf = "  Examples.Cdna5.Machine.lift hrel hp (equivAt b₁ b₂)"
        mdoc = "`RjIsa.Logic.Examples.Cdna5.Machine.lift`"
    mrel = f"""

/-- V5 on the gfx1250 wave machine for any inputs: the memory operations in flight at the entry
may complete at any step (`RjIsa.Logic.Cdna5.Auto.mequiv_of_progs`). -/
theorem machineRel {{inp : RjIsa.Machine.Inputs}} (b₁ b₂ : BitVec 64)
    (hp : Examples.Cdna5.Machine.Placed b₁ oldCode.size b₂ newCode.size) :
{fill(f"Examples.Cdna5.Machine.MEquiv inp {cs} b₁ oldCode b₂ newCode :=", 4, 6)}
{fill("mequiv_of_progs hp (by decide) (by decide) (oldProg_ok b₁) (newProg_ok b₂) oldProg_wf "
      "newProg_wf (equivAt b₁ b₂)")}""" if fl else ""
    if fl and wl:
        mrel = f"""

/-- V5 on the gfx1250 wave machine for inputs whose completions raise no wait counter above its
value at the entry (`hq`: such an entry satisfies `waits`): the memory operations in flight at
the entry may complete at any step (`RjIsa.Logic.Cdna5.Auto.mequiv_of_progsW`). -/
theorem machineRel {{inp : RjIsa.Machine.Inputs}} (b₁ b₂ : BitVec 64)
    (hp : Examples.Cdna5.Machine.Placed b₁ oldCode.size b₂ newCode.size)
    (hq : ∃ n w, waitsOk waits w = true ∧ Logic.Cdna5.RelDec inp n w) :
{fill(f"MEquivRelW inp waits {cs} b₁ oldCode b₂ newCode :=", 4, 6)}
{fill("mequiv_of_progsW hp (by decide) (by decide) (oldProg_ok b₁) (newProg_ok b₂) oldProg_wf "
      "newProg_wf waits_ok hq (equivAt b₁ b₂)")}"""
    if not xs:
        compare = f"""    obtain ⟨r, hr', l, hl, rfl⟩ := mem_lanesOf hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
    rcases hr' with {pick}
    all_goals (simp only [oldProg, newProg]; lane_equiv)"""
    else:
        if rs:
            lanes = f"""    · obtain ⟨r, hr', l, hl, rfl⟩ := mem_lanesOf hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
      rcases hr' with {pick}
      all_goals (simp only [oldProg, newProg]; lane_equiv)"""
        else:
            lanes = """    · obtain ⟨r, hr', -⟩ := mem_lanesOf hx
      simp at hr'"""
        cells = "\n".join(f"""      · -- {cell_name(c)}
        simp only [oldProg, newProg]
        cell_equiv""" for c in xs)
        compare = f"""    rcases List.mem_append.1 hx with hx | hx
{lanes}
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with {" | ".join("rfl" for _ in xs)}
{cells}"""
    return f"""-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Auto.Adapt
{fl_import}{w_import}import RjIsa.Logic.Cdna5.Auto.Tactic
import RjIsa.Logic.Examples.Cdna5.Machine
import RjIsa.Logic.Export.Cdna5.Proofs.Pr247220
{mode_import}import {goal_import}

/-!
{doc}
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace {NS}.{module}

open RjIsa RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Export.Cdna5.Auto
{opens}

{chr(10).join(t_old)}
{chr(10).join(t_new)}
{footprint("old", v_old)}
{footprint("new", v_new)}
{progs_text}{wf}
{eq_doc}
theorem equivAt (b₁ b₂ : BitVec 64) :
{fill(f"Equiv (aluMachine cfg) {pre_alu} (obs {cs}) ({rg} b₁ oldCode) ({rg} b₂ newCode) :=", 4, 6)}
{eq_call}
{compare}

/-- V5 on the cdna5 issue machine, both sides at `b`. -/
theorem equiv (b : BitVec 64) :
{fill(f"Equiv (Logic.Cdna5.machine cfg) {pre_alu} (obs {cs}) ({rg} b oldCode) "
       f"({rg} b newCode) :=", 4, 6)}
  Logic.Cdna5.Equiv.of_alu (equivAt b b)

/-- V5 on the gfx1250 wave machine ({mdoc}). -/
theorem machine {{inp : RjIsa.Machine.Inputs}} (hrel : ∀ k, inp.releases k = [])
    (b₁ b₂ : BitVec 64) (hp : Examples.Cdna5.Machine.Placed b₁ oldCode.size b₂ newCode.size) :
{mstmt}
{mpf}{mrel}

/-- **The exported goal holds.** -/
theorem goal_holds : goal :=
{goal_pf}

/-- **The keep-inactive clause holds.** -/
theorem keep_holds : keep :=
{keep_pf}

end {NS}.{module}
"""


# A PERMLANE16/X16 with FI (`wPermFb`/`wPermFbK` with `fi` true): its destination and source.
FI_PERM = re.compile(r"\(wPermFbK? (?:true|false) true (\d+) (\d+) ")


def refill_witness(g, p_old, p_new):
    """The refill of old's entry for the `goalU` proof: {old VGPR: new VGPR} on the lanes outside
    EXEC, from the PERMLANE16/X16 with FI of the two sides (the instructions that read lanes
    outside EXEC), paired in order by destination. Old's FI source `a` takes new's source `b` of
    the same destination. None when the two sides' FI permlanes do not pair, or when no source
    differs."""
    fo = [m.groups() for _, w, _ in p_old for m in [FI_PERM.match(w)] if m]
    fn = [m.groups() for _, w, _ in p_new for m in [FI_PERM.match(w)] if m]
    if not fo or len(fo) != len(fn):
        return None
    wit = {}
    for (ro, a), (rn, b) in zip(fo, fn):
        if ro != rn:
            return None
        a, b = int(a), int(b)
        if a == b:
            continue
        if a not in g["undef"] or wit.get(a, b) != b:
            return None
        wit[a] = b
    return wit or None


def refill_module(g, module, entry, goal_ns, goal_import, d_old, d_new, t_old, p_old, v_old,
                  t_new, p_new, v_new, rs, xs, msb, mode_import):
    """The proof of the goal `goalU` (`EquivU`, RjIsa/Logic/Export/Cdna5/Undef.lean): old runs
    from a refill of the lanes outside EXEC of `undefLanes` (`refill_witness`), and the two
    sides' exit states agree on the live-out lanes in EXEC and on the written live-out cells
    (`RefillRuns`, `goalU_of_autoI` / `goalU_of_auto`,
    RjIsa/Logic/Export/Cdna5/Auto/Undef.lean)."""
    if g.get("pre") not in ("Pre", "PreInflight") or g.get("targets") or g["keep"] \
            or not g.get("undef"):
        raise Fail("compare: no refill goal (goalU needs Pre or PreInflight, no waits and no "
                   "keep-inactive VGPRs)")
    wit = refill_witness(g, p_old, p_new)
    if wit is None:
        raise Fail("compare: no refill witness (the FI permlanes of the two sides do not pair)")
    fl = g.get("pre") == "PreInflight"
    sel = "r"
    for a, b in sorted(wit.items(), reverse=True):
        sel = f"if r = {a} then {b} else {sel}"
    reads = ("    obtain ⟨hrv, hre, hrs, hrvl, hrvh, hrst, hrm⟩ := "
             "refill_reads undefLanes (refillOf s) s")
    hu = f"    have hu : undefLanes = [{', '.join(str(r) for r in g['undef'])}] := rfl"
    pick = " | ".join("rfl" for _ in rs)
    if rs:
        lanes = f"""(fun s hr r hr' l hl ha => by
  {hu}
  {reads}
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
      rcases hr' with {pick}
      all_goals (simp only [oldProg, newProg, refillOf, hu] at *; lane_equiv))"""
    else:
        lanes = "(fun _ _ _ h => nomatch h)"
    if xs:
        cells = "\n".join(f"""      · -- {cell_name(c)}
        simp only [oldProg, newProg, refillOf, hu] at *
        cell_equiv""" for c in xs)
        cellp = f"""(fun s hr x hx => by
  {hu}
  {reads}
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with {" | ".join("rfl" for _ in xs)}
{cells})"""
    else:
        cellp = "(fun _ _ _ h => nomatch h)"
    rsl = "[" + ", ".join(str(r) for r in rs) + "]"
    xsl = "[" + ", ".join(cell_text(c) for c in xs) + "]"
    progs = ("(progA_of (oldProg_ok oldBase) oldProg_fp (by decide) ⟨rfl, rfl⟩)\n"
             "    (progA_of (newProg_ok newBase) newProg_fp (by decide) ⟨rfl, rfl⟩)")
    if fl:
        goal_pf = (f"  goalU_of_autoI (equivAtU oldBase newBase) "
                   f"(preInflight_sat_of _ (by decide) rfl)\n"
                   f"    ({msb}) (by decide) (by decide)\n    {progs} (by decide)")
    else:
        goal_pf = (f"  goalU_of_auto (equivAtU oldBase newBase) rfl rfl ({msb})\n"
                   f"    {progs} (by decide)")
    wtext = ", ".join(f"`v{a}` takes new's `v{b}`" for a, b in sorted(wit.items()))
    doc = "\n".join([
        f"# Automated proof: {entry['title']}", "",
        *export_lean.wrap(f"Generated by `tools/isadiff/auto5.py` from `{entry['case']}` (region "
                          f"`{g['region']}`); do not edit. The goal is `{goal_ns}.goalU`."), "",
        *export_lean.wrap(
            f"old: {len(d_old)} instruction(s), new: {len(d_new)}. The two sides read different "
            "VGPRs outside EXEC (PERMLANE16/X16 with FI), whose lanes there are undefined: the "
            "exact goal `goal` does not hold, and the proof is of `goalU`, the contract's "
            f"refinement. Old runs from the refill in which, outside EXEC, {wtext}.")])
    opens = fill(f"open {goal_ns} (oldCode newCode oldBase newBase goalU keep undefLanes)", 0, 2)
    return f"""-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Auto.Adapt
import RjIsa.Logic.Export.Cdna5.Auto.Undef
import RjIsa.Logic.Cdna5.Auto.Tactic
import RjIsa.Logic.Export.Cdna5.Proofs.Pr247220
{mode_import}import {goal_import}

/-!
{doc}
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace {NS}.{module}

open RjIsa RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Export.Cdna5.Auto
{opens}

{chr(10).join(t_old)}
{chr(10).join(t_new)}
{footprint("old", v_old)}
{footprint("new", v_new)}
{prog_text('old', 'oldCode', p_old)}
{prog_text('new', 'newCode', p_new)}
/-- The refill of old's entry: outside EXEC, {wtext}. -/
def refillOf (s : WaveState cfg) (r l : Nat) : BitVec 32 :=
  s.readCell (.vgpr ({sel}) l)

/-- **V5 over the refill**: from every `Ready` wave `s`, old from `refill undefLanes (refillOf s) s`
and new from `s` run to their ends on the plain issue machine and agree on the live-out lanes in
EXEC and on the written live-out cells. -/
theorem equivAtU (b₁ b₂ : BitVec 64) :
{fill(f"RefillRuns undefLanes refillOf b₁ oldCode b₂ newCode {rsl} {xsl} :=", 4, 6)}
  refillRuns_of_progs (by decide) (by decide) (oldProg_ok b₁) (newProg_ok b₂)
    {lanes}
    {cellp}

/-- **The exported goal holds** over refills of the undefined lanes (`goalU`). -/
theorem goal_holds : goalU :=
{goal_pf}

/-- **The keep-inactive clause holds** (no VGPRs). -/
theorem keep_holds : keep := keepsInactive_nil

end {NS}.{module}
"""


def classify(out, text, g):
    """The first failure of an elaboration, as a report line."""
    lines = text.split("\n")
    m = re.search(r":(\d+):\d+: error: (.*?)(?=\n\S+\.lean:\d+:\d+: |\Z)", out, re.S)
    if not m:
        return "FAILED elaboration: " + out.strip()[:300]
    ln, msg = int(m.group(1)), m.group(2).strip()
    thm = None
    for i in range(ln - 1, -1, -1):
        t = re.match(r"theorem (\w+)", lines[i])
        if t:
            thm = t.group(1)
            break
    t = re.match(r"(old|new)(\d+)$", thm or "")
    if t:
        side_name, k = t.group(1), int(t.group(2))
        asm = next((a for p, _, a in g[side_name][2]
                    if int(p, 16) == g[side_name][0] + 4 * k), "")
        return f"FAILED instruction {k} ({side_name}) {asm.split()[0] if asm else ''}: " + \
            " ".join(msg.split())[:400]
    # A memory goal's `goal_holds` compares in its `cs` (cells) and `mem` (stores) cases.
    if thm == "goal_holds" and "residual goal:" not in msg:
        case = next((c.group(1) for j in range(ln - 1, -1, -1)
                     for c in [re.match(r"\s*case (\S+) =>", lines[j])] if c), None)
        return f"FAILED goal_holds{f' (case {case})' if case else ''}: " + \
            " ".join(msg.split())[:400]
    if thm in ("equivAt", "equivAtU", "goal_holds"):
        goal = msg.split("residual goal:", 1)[-1]
        if thm in ("goal_holds", "equivAtU") and "⊢" in goal:
            # The memory proof's context holds its rewrite facts (`have e<j> := ...`), the
            # refill proof's the reads of the refill: the residual is the goal alone.
            goal = "⊢" + goal.rsplit("⊢", 1)[1]
        lane = re.search(r"Cell\.vgpr (\d+) l", goal)
        where = f"v{lane.group(1)} lane l" if lane else "live-out lane"
        for j in range(ln - 1, -1, -1):
            c = re.fullmatch(r"\s*· -- (\S+)", lines[j])
            if c:
                where = c.group(1)
                break
            if lines[j].startswith("theorem "):
                break
        return f"FAILED compare {where}: " + " ".join(goal.split())[:600]
    return f"FAILED {thm or 'module'}: " + " ".join(msg.split())[:400]


def load_entries(path):
    return json.loads(Path(path).read_text())["entries"]


def plan_of(e):
    case, results = export_lean.load(ROOT / e["case"])
    return export_lean.plan(case, results, export_lean.entry_region(e, case, results), "cdna5")


def goal_names(e):
    if e.get("goal"):
        return e["goal"], e["goal"]
    return f"{NS}.Gen.{e['module']}", f"{NS}.Gen.{e['module']}"


def render(e):
    """(goal module text or None, proof module text) of an entry; Fail on refusal."""
    g = plan_of(e)
    goal_ns, goal_import = goal_names(e)
    gm = None if e.get("goal") else goal_module(g, e["module"], e)
    return g, gm, proof_module(g, e["module"], e, goal_ns, goal_import)


def refused(e):
    """Whether export_lean.py refuses the entry's region (then no goal module is written)."""
    try:
        plan_of(e)
    except export_lean.Refused:
        return True
    return False


def index_mods(entries, status):
    """The generated modules: every goal, every PROVED entry's proof and the coverage instances
    (tools/isadiff/auto5_cover.py)."""
    mods = []
    for e in entries:
        if not e.get("goal") and not refused(e):
            mods.append(f"{NS}.Gen.{e['module']}")
        if status.get(e["module"], {}).get("status") == "PROVED":
            mods.append(f"{NS}.{e['module']}")
    if (OUT_DIR / "Smoke.lean").exists():
        mods.append(f"{NS}.Smoke")
    return mods


def index_text(entries, status):
    body = "\n".join(f"import {m}" for m in index_mods(entries, status))
    return ("-- SPDX-License-Identifier: MIT\n"
            "-- Generated by tools/isadiff/auto5.py; do not edit.\n"
            f"{body}\n")


def root_text(entries, status):
    """RjIsa.lean with its `auto5` block: the index and every generated module."""
    mods = [NS] + sorted(index_mods(entries, status))
    block = BLOCK_BEGIN + "\n" + "".join(f"import {m}\n" for m in mods) + BLOCK_END + "\n"
    top = ROOT_MODULE.read_text()
    m = re.search(rf"^{re.escape(BLOCK_BEGIN)}\n.*?^{re.escape(BLOCK_END)}\n", top, re.S | re.M)
    return (top[:m.start()] + block + top[m.end():] if m
            else top + ("" if top.endswith("\n") else "\n") + block)


def build(mods):
    if not mods:
        return
    subprocess.run(["lake", "build", *mods], cwd=ROOT, env=lean_env(), check=True,
                   capture_output=True, text=True)


def cmd_prove(a):
    entries = load_entries(a.manifest)
    status_path = Path(a.out_status) if a.out_status else STATUS
    status = json.loads(status_path.read_text()) if status_path.exists() else {}
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    GEN_DIR.mkdir(parents=True, exist_ok=True)
    worst = 0
    for e in entries:
        if a.only and e["module"] not in a.only:
            continue
        mod = e["module"]
        path = OUT_DIR / f"{mod}.lean"
        forms = None
        assume = None
        kind = None
        g = None
        try:
            g = plan_of(e)
            if g.get("mem"):
                assume = MEM_ASSUME.format(**g["mem"]["note"])
                if g.get("inflight"):
                    assume += ("; memory in flight at the entry (pending_effects DISJOINT; old: "
                               "{old}; new: {new}) assumed completed before the region issues "
                               "(idle entry, every counter 0)").format(**g["inflight"])
            elif g.get("pre") == "PreWait":
                assume = WAIT_ASSUME.format(
                    old=g["inflight"]["old"], new=g["inflight"]["new"],
                    loads="; ".join(g["inflight"]["loads"]) or "none",
                    targets=", ".join(g["targets"]) or "none")
            elif g.get("inflight"):
                assume = ("memory in flight at the entry (pending_effects DISJOINT, no "
                          "destinations; old: {old}; new: {new}): goal over PreInflight (any "
                          "wait counters), machineRel for any inputs").format(**g["inflight"])
            goal_ns, goal_import = goal_names(e)
            if not e.get("goal"):
                (GEN_DIR / f"{mod}.lean").write_text(goal_module(g, mod, e))
            build([goal_import])
            desc = describe_sides(g)
            forms = forms_of(desc)
            text = proof_module(g, mod, e, goal_ns, goal_import, desc)
        except (Fail, export_lean.Refused) as ex:
            line, secs = f"FAILED {ex}", 0.0
            if path.exists():
                path.unlink()
        else:
            path.write_text(text)
            ok, out, secs = run_lean(path)
            if ok:
                line = "PROVED"
            else:
                line = classify(out, text, g)
                failed = ROOT / ".lake/auto5-failed"
                failed.mkdir(parents=True, exist_ok=True)
                (failed / f"{mod}.lean").write_text(text)
                (failed / f"{mod}.log").write_text(out)
                path.unlink()
                # The exact comparison failed on a region with undefined inactive input lanes:
                # prove the contract's refinement `goalU` over a refill of them instead.
                if line.startswith("FAILED compare") and g.get("undef"):
                    try:
                        text_u = proof_module(g, mod, e, goal_ns, goal_import, desc, refill=True)
                    except Fail as ex:
                        line += f" (refill: {ex})"
                    else:
                        path.write_text(text_u)
                        ok, out_u, secs_u = run_lean(path)
                        secs += secs_u
                        if ok:
                            line, kind = REFILL_LINE, "undef"
                            assume = (assume + "; " if assume else "") + UNDEF_ASSUME.format(
                                undef=", ".join(f"v{r}" for r in g["undef"]))
                        else:
                            line += " (refill: " + classify(out_u, text_u, g) + ")"
                            (failed / f"{mod}.refill.lean").write_text(text_u)
                            (failed / f"{mod}.refill.log").write_text(out_u)
                            path.unlink()
        st = "PROVED" if line.startswith("PROVED") else "FAILED"
        if st != e.get("expect", st):
            worst = 1
        status[mod] = {"status": st, "line": line, "seconds": round(secs, 1)}
        if forms is not None:
            status[mod]["forms"] = forms
        if assume is not None:
            status[mod]["assume"] = assume
        if g is not None and g.get("mem"):
            status[mod]["kind"] = "mem"
        if kind is not None:
            status[mod]["kind"] = kind
        tag = f" [{'memory' if g.get('mem') else 'in flight'}: {g['pre']}]" if assume else ""
        print(f"{mod}: {line} ({secs:.1f}s){tag}", flush=True)
    listed = {e["module"] for e in entries}
    status = {m: v for m, v in status.items() if m in listed}
    status_path.write_text(json.dumps(status, indent=1, sort_keys=True) + "\n")
    if not a.out_status:
        INDEX.write_text(index_text(entries, status))
        ROOT_MODULE.write_text(root_text(entries, status))
    return worst


def cmd_gen(a):
    entries = load_entries(a.manifest)
    status = json.loads(STATUS.read_text()) if STATUS.exists() else {}
    want = {}
    for e in entries:
        mod = e["module"]
        proved = status.get(mod, {}).get("status") == "PROVED"
        try:
            g = plan_of(e)
        except export_lean.Refused:
            continue
        goal_ns, goal_import = goal_names(e)
        if not e.get("goal"):
            want[GEN_DIR / f"{mod}.lean"] = goal_module(g, mod, e)
        if proved:
            want[OUT_DIR / f"{mod}.lean"] = proof_module(
                g, mod, e, goal_ns, goal_import,
                refill=status[mod].get("kind") == "undef")
    want[INDEX] = index_text(entries, status)
    want[ROOT_MODULE] = root_text(entries, status)
    bad = []
    for p, text in want.items():
        if a.check:
            if not p.exists() or p.read_text() != text:
                bad.append(str(p.relative_to(ROOT)))
        else:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
    if bad:
        print("auto5 gen --check: differs from a regeneration:\n  " + "\n  ".join(bad))
        return 1
    print(f"auto5 gen{' --check' if a.check else ''}: {len(want)} file(s) ok")
    return 0


def neg_file(gm, pm, goal_import):
    """The goal and proof modules as one file (imports first)."""
    imps, body = [], []
    for text in (gm, pm):
        for line in text.splitlines():
            if line.startswith("import "):
                if line != f"import {goal_import}" and line not in imps:
                    imps.append(line)
            elif not line.startswith("-- SPDX"):
                body.append(line)
    return "-- SPDX-License-Identifier: MIT\n" + "\n".join(imps) + "\n" + "\n".join(body) + "\n"


def cmd_negative(a):
    """The negative checks: rj_isa_diff mismatch, and the generated proof fails on a lane."""
    NEG_DIR.mkdir(parents=True, exist_ok=True)
    worst = 0
    for e in load_entries(a.negative):
        mod, rid = e["module"], e.get("region", "r0")
        case, results = export_lean.load(ROOT / e["case"])
        res = export_lean.region_result(results, rid) or {}
        ts, mism = res.get("test_status"), res.get("counts", {}).get("mismatches", 0)
        problems = []
        if not (ts or "").endswith("MISMATCH") or not mism:
            problems.append(f"rj_isa_diff test status {ts} ({mism} mismatching case(s)), not a "
                            "mismatch")
        # The goal of a passing pair: the exporter's plan with the tester's verdict replaced.
        passing = copy.deepcopy(results)
        export_lean.region_result(passing, rid)["test_status"] = "NO_MISMATCH_FOUND"
        line, secs = "", 0.0
        try:
            g = export_lean.plan(case, passing, rid, "cdna5")
            goal_ns = f"{NS}.Gen.{mod}"
            gm = goal_module(g, mod, e).replace(
                "rj_isa_diff test: NO_MISMATCH_FOUND",
                f"rj_isa_diff test: {ts} (negative check; goal stated as for a passing pair)")
            pm = proof_module(g, mod, e, goal_ns, goal_ns)
        except (Fail, export_lean.Refused) as ex:
            line = f"FAILED {ex}"
        else:
            path = NEG_DIR / f"{mod}.lean"
            path.write_text(neg_file(gm, pm, goal_ns))
            ok, out, secs = run_lean(path)
            (NEG_DIR / f"{mod}.log").write_text(out)
            line = "PROVED" if ok else classify(out, neg_file(gm, pm, goal_ns), g)
            # A region with undefined inactive input lanes: the refinement `goalU` must fail
            # too (a refill of undefined lanes must not hide the mutation).
            if line.startswith("FAILED compare ") and g.get("undef"):
                try:
                    pm_u = proof_module(g, mod, e, goal_ns, goal_ns, refill=True)
                except Fail as ex:
                    line += f" (refill: {ex})"
                else:
                    path.write_text(neg_file(gm, pm_u, goal_ns))
                    ok, out_u, secs_u = run_lean(path)
                    secs += secs_u
                    (NEG_DIR / f"{mod}.refill.log").write_text(out_u)
                    line = REFILL_LINE if ok else \
                        classify(out_u, neg_file(gm, pm_u, goal_ns), g) + " (refill)"
        if not line.startswith("FAILED compare ") or len(line.split(": ", 1)[-1].strip()) < 8:
            problems.append(f"Lean: {line or 'no result'} (expected FAILED compare with a "
                            "residual)")
        verdict = "ok" if not problems else "BAD: " + "; ".join(problems)
        print(f"{mod} (mutates {e.get('mutates')}): rj_isa_diff {ts} ({mism} mismatching "
              f"case(s)); Lean {line} ({secs:.1f}s): {verdict}", flush=True)
        worst |= bool(problems)
    data = json.loads(Path(a.negative).read_text())
    for e in data.get("waits", []):
        worst |= neg_wait(e)
    for e in data.get("refusals", []):
        worst |= neg_refusal(e)
    return int(worst)


def neg_wait(e):
    """A wait whose target the precondition does not give: the goal over `PreWait` of a passing
    case with the target `drop` left out of `waits`, which the generated proof must fail to
    show (`FAILED waits_ok`: a wait of the region installs a target `waits` lacks)."""
    mod, rid = e["module"], e.get("region", "r0")
    case, results = export_lean.load(ROOT / e["case"])
    problems, line, secs = [], "", 0.0
    try:
        g = export_lean.plan(case, results, rid, "cdna5")
        if g["pre"] != "PreWait" or e["drop"] not in g["targets"]:
            problems.append(f"the goal is over {g['pre']} with the targets {g['targets']}, not "
                            f"over PreWait with {e['drop']}")
        g["targets"] = [t for t in g["targets"] if t != e["drop"]]
        goal_ns = f"{NS}.Gen.{mod}"
        gm = goal_module(g, mod, e).replace(
            "rj_isa_diff test: NO_MISMATCH_FOUND",
            f"rj_isa_diff test: NO_MISMATCH_FOUND (negative check: `waits` leaves out {e['drop']})")
        pm = proof_module(g, mod, e, goal_ns, goal_ns)
    except (Fail, export_lean.Refused) as ex:
        line = f"FAILED {ex}"
    else:
        path = NEG_DIR / f"{mod}.lean"
        path.write_text(neg_file(gm, pm, goal_ns))
        ok, out, secs = run_lean(path)
        (NEG_DIR / f"{mod}.log").write_text(out)
        line = "PROVED" if ok else classify(out, neg_file(gm, pm, goal_ns), g)
    if not line.startswith("FAILED waits_ok"):
        problems.append(f"Lean: {line or 'no result'} (expected FAILED waits_ok)")
    verdict = "ok" if not problems else "BAD: " + "; ".join(problems)
    print(f"{mod} (precondition without the wait target {e['drop']}): Lean {line[:200]} "
          f"({secs:.1f}s): {verdict}", flush=True)
    return bool(problems)


def _pending_ops(k, side, dests_only=True):
    for p in k.get(side, []):
        for op in p["ops"]:
            if not dests_only or op["dests"] or op["vgpr_dests"]:
                yield p, op


# The mutations of a contract the in-flight rule must refuse (negative.json `refusals`).
NEG_MUTATIONS = {
    "op_unknown_effects": lambda k: [op.update(unknown_effects=True)
                                     for s in ("pending_old", "pending_new")
                                     for _, op in _pending_ops(k, s)],
    "counter_unknown_effects": lambda k: [p.update(unknown_effects=True)
                                          for s in ("pending_old", "pending_new")
                                          for p, _ in _pending_ops(k, s)],
    "ops_incomplete": lambda k: [p.update(ops_complete=False)
                                 for s in ("pending_old", "pending_new")
                                 for p, _ in _pending_ops(k, s)],
    "load_kind_other": lambda k: [op.update(kind="other") for s in ("pending_old", "pending_new")
                                  for _, op in _pending_ops(k, s)],
    "load_asm_new": lambda k: [op.update(asm=op["asm"].replace(", 0x0", ", 0x8"))
                               for _, op in _pending_ops(k, "pending_new")],
    "pending_conflict": lambda k: k.update(pending_effects="CONFLICT"),
    "pending_unknown": lambda k: k.update(pending_effects="UNKNOWN"),
}


def neg_refusal(e):
    """A contract the in-flight rule must refuse: the case's region with the contract mutated
    (`NEG_MUTATIONS`), whose plan must raise a refusal containing `refused`."""
    rid = e.get("region", "r0")
    case, results = export_lean.load(ROOT / e["case"])
    reg = next(r for r in export_lean.all_regions(case) if r.get("id") == rid)
    NEG_MUTATIONS[e["mutate"]](reg["contract"])
    try:
        export_lean.plan(case, results, rid, "cdna5")
        got = None
    except export_lean.Refused as ex:
        got = str(ex)
    ok = got is not None and e["refused"] in got
    print(f"{e['case'].split('/')[-1]} {rid} mutated {e['mutate']}: "
          f"{'refused: ' + got[:160] if got else 'exported'}: "
          f"{'ok' if ok else 'BAD: expected a refusal with ' + repr(e['refused'])}", flush=True)
    return not ok


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--manifest", default=str(MANIFEST))
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("prove")
    p.add_argument("--only", nargs="*")
    p.add_argument("--out-status")
    g = sub.add_parser("gen")
    g.add_argument("--check", action="store_true")
    n = sub.add_parser("negative")
    n.add_argument("--negative", default=str(NEGATIVE))
    a = ap.parse_args(argv)
    return {"prove": cmd_prove, "gen": cmd_gen, "negative": cmd_negative}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
