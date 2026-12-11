#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""The kernels and mirror lemmas of the SALU entries the SALU family takes (docs/auto.md).

One row per rj-arith entry of a generated cdna5 SALU class whose spec has one of the 32-bit
shapes of `RjIsa.Logic.Cdna5.Auto.Salu` (`SShape`: s1, s1c, s2, s2c, scmp, sci, csel): the entry,
the shape, and the entry's kernel `K a b c` (sources `a`, `b`, input SCC `c`) as a term of the
lean-rj-arith kernel it runs, read off the entry's body (`let r := Scalar.k a b` with outputs
`d := r.1`, `scc := r.2`; `d := Scalar.k a b`; `scc := FpCompare.integerScc ...`). The script
writes RjIsa/Logic/Cdna5/Auto/SaluLanes.lean: for each row the mirror lemma `mirrorS_<stem>`
(`MirrorS shape entry K`), all proved by the same script (`salu_mirror`). tools/isadiff/auto5.py
reads the table `MIRROR_S` from here.

  auto5_salu.py [--check]    write SaluLanes.lean; --check compares instead
"""

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "RjIsa/Logic/Cdna5/Auto/SaluLanes.lean"

S = "RjArith.Scalar."
C = "RjArith.Scalar.FpCompare."

# (stem, shape, kind, term): kind "pair" when the kernel returns (d, scc), "d" when it returns d
# (no SCC), "scc" for the compares; `c32` is the input SCC word.
ROWS = [
    ("s_mov_b32", "s1", "d", S + "mov a"),
    ("s_brev_b32", "s1", "d", S + "brevB32 a"),
    ("s_ctz_i32_b32", "s1", "d", S + "ctz a"),
    ("s_clz_i32_u32", "s1", "d", S + "clz a"),
    ("s_cls_i32", "s1", "d", S + "clsI32 a"),
    ("s_sext_i32_i8", "s1", "d", S + "sextI32I8 a"),
    ("s_sext_i32_i16", "s1", "d", S + "sextI32I16 a"),
    ("s_abs_i32", "s1c", "pair", S + "absI32 a"),
    ("s_bcnt0_i32_b32", "s1c", "pair", S + "bcnt0B32 a"),
    ("s_bcnt1_i32_b32", "s1c", "pair", S + "bcnt1B32 a"),
    ("s_quadmask_b32", "s1c", "pair", S + "quadmask a"),
    ("s_wqm_b32", "s1c", "pair", S + "wqm a"),
    ("s_not_b32", "s1c", "pair", S + "notB a"),
    ("s_cmp_eq_i32", "scmp", "scc", C + "integerScc true .equal a b"),
    ("s_cmp_lg_i32", "scmp", "scc", C + "integerScc true .notEqual a b"),
    ("s_cmp_gt_i32", "scmp", "scc", C + "integerScc true .greater a b"),
    ("s_cmp_ge_i32", "scmp", "scc", C + "integerScc true .greaterEqual a b"),
    ("s_cmp_lt_i32", "scmp", "scc", C + "integerScc true .less a b"),
    ("s_cmp_le_i32", "scmp", "scc", C + "integerScc true .lessEqual a b"),
    ("s_cmp_eq_u32", "scmp", "scc", C + "integerScc false .equal a b"),
    ("s_cmp_lg_u32", "scmp", "scc", C + "integerScc false .notEqual a b"),
    ("s_cmp_gt_u32", "scmp", "scc", C + "integerScc false .greater a b"),
    ("s_cmp_ge_u32", "scmp", "scc", C + "integerScc false .greaterEqual a b"),
    ("s_cmp_lt_u32", "scmp", "scc", C + "integerScc false .less a b"),
    ("s_cmp_le_u32", "scmp", "scc", C + "integerScc false .lessEqual a b"),
    ("s_bitcmp0_b32", "scmp", "scc", C + "bitScc false a b"),
    ("s_bitcmp1_b32", "scmp", "scc", C + "bitScc true a b"),
    ("s_add_co_u32", "s2c", "pair", S + "addCoU32 a b"),
    ("s_sub_co_u32", "s2c", "pair", S + "subCoU32 a b"),
    ("s_add_co_i32", "s2c", "pair", S + "addCoI32 a b"),
    ("s_sub_co_i32", "s2c", "pair", S + "subCoI32 a b"),
    ("s_add_co_ci_u32", "sci", "pair", S + "addCoCiU32 a b c32"),
    ("s_sub_co_ci_u32", "sci", "pair", S + "subCoCiU32 a b c32"),
    ("s_absdiff_i32", "s2c", "pair", S + "absdiffI32 a b"),
    ("s_lshl_b32", "s2c", "pair", S + "lshl a b"),
    ("s_lshr_b32", "s2c", "pair", S + "lshr a b"),
    ("s_ashr_i32", "s2c", "pair", S + "ashr a b"),
    ("s_lshl1_add_u32", "s2c", "pair", S + "lshlAdd 1 a b"),
    ("s_lshl2_add_u32", "s2c", "pair", S + "lshlAdd 2 a b"),
    ("s_lshl3_add_u32", "s2c", "pair", S + "lshlAdd 3 a b"),
    ("s_lshl4_add_u32", "s2c", "pair", S + "lshlAdd 4 a b"),
    ("s_min_i32", "s2c", "pair", S + "minI32 a b"),
    ("s_min_u32", "s2c", "pair", S + "minU32 a b"),
    ("s_max_i32", "s2c", "pair", S + "maxI32 a b"),
    ("s_max_u32", "s2c", "pair", S + "maxU32 a b"),
    ("s_and_b32", "s2c", "pair", S + "andB a b"),
    ("s_or_b32", "s2c", "pair", S + "orB a b"),
    ("s_xor_b32", "s2c", "pair", S + "xorB a b"),
    ("s_nand_b32", "s2c", "pair", S + "nandB a b"),
    ("s_nor_b32", "s2c", "pair", S + "norB a b"),
    ("s_xnor_b32", "s2c", "pair", S + "xnorB a b"),
    ("s_and_not1_b32", "s2c", "pair", S + "andNot1B a b"),
    ("s_or_not1_b32", "s2c", "pair", S + "orNot1B a b"),
    ("s_bfe_u32", "s2c", "pair", S + "bfeU a b"),
    ("s_bfe_i32", "s2c", "pair", S + "bfeI a b"),
    ("s_bfm_b32", "s2", "d", S + "bfmB32 a b"),
    ("s_mul_i32", "s2", "d", S + "mulI32 a b"),
    ("s_mul_hi_u32", "s2", "d", S + "mulHiU32 a b"),
    ("s_mul_hi_i32", "s2", "d", S + "mulHiI32 a b"),
    ("s_cselect_b32", "csel", "d", S + "cselect a b c32"),
    ("s_pack_ll_b32_b16", "s2", "d", S + "packLL a b"),
    ("s_pack_lh_b32_b16", "s2", "d", S + "packLH a b"),
    ("s_pack_hh_b32_b16", "s2", "d", S + "packHH a b"),
    ("s_pack_hl_b32_b16", "s2", "d", S + "packHL a b"),
]


def entry(stem):
    return f"rj_arith_{stem}"


def lemma(stem):
    return f"mirrorS_{stem}"


def kernel(shape, kind, term):
    """The kernel `K` of a row as a Lean function of `a`, `b`, `c`."""
    c32 = "(if c then 1 else 0)"
    if shape == "csel":
        term = term.replace(" a b c32", " (if c then a else 0) (if c then 0 else b) c32")
    term = term.replace("c32", c32)
    body = {"pair": term, "d": f"({term}, 0)", "scc": f"(0, {term})"}[kind]
    words = re.findall(r"[A-Za-z_][\w.']*", body)
    names = [v if v in words else "_" for v in ("a", "b", "c")]
    return f"fun {' '.join(names)} => {body}"


def mirror_text(stem, shape, kind, term):
    e = f"RjArith.Api.{entry(stem)}"
    k = kernel(shape, kind, term)
    head = f"theorem {lemma(stem)} : MirrorS .{shape} {e}"
    if len(head) + len(k) + 9 <= 100:
        stmt = f"{head} ({k}) := by\n"
    elif len(k) + 13 <= 100:
        stmt = f"{head}\n    ({k}) := by\n"
    else:
        binder, body = k.split(" => ", 1)
        if body.endswith(", 0)") and len(body) + 13 > 100:
            body = body[:-4] + ",\n        0)"
        stmt = f"{head}\n    ({binder} =>\n      {body}) := by\n"
    return f"{stmt}  salu_mirror [{e}]\n"


def lean_text():
    body = "\n".join(mirror_text(*r) for r in ROWS)
    return f"""-- SPDX-License-Identifier: MIT
-- Generated by tools/isadiff/auto5_salu.py; do not edit.
import RjIsa.Logic.Cdna5.Auto.Salu

/-!
# Automated region proofs on gfx1250: the kernels of the SALU entries

For each rj-arith entry of a generated cdna5 SALU class whose spec has a shape of
`RjIsa.Logic.Cdna5.Auto.Salu` (`SShape`), its mirror lemma `MirrorS shape entry K`: the entry
returns the kernel `K a b c` (a term of the lean-rj-arith kernel it runs) on the shape's call
frame. All are proved by the same script (`salu_mirror`: the frame accessors and the entry
unfolded by `frame_simp`, then `rfl`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace RjIsa.Logic.Cdna5.Auto

{body}
end RjIsa.Logic.Cdna5.Auto
"""


# entry -> (shape, mirror lemma, kernel).
MIRROR_S = {entry(stem): (shape, lemma(stem), kernel(shape, kind, term))
            for stem, shape, kind, term in ROWS}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args(argv)
    text = lean_text()
    if a.check:
        if not OUT.exists() or OUT.read_text() != text:
            print(f"auto5_salu --check: {OUT.relative_to(ROOT)} differs from a regeneration")
            return 1
    else:
        OUT.write_text(text)
    print(f"auto5_salu{' --check' if a.check else ''}: {len(ROWS)} entries ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
