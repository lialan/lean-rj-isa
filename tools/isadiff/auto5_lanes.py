#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""The lane functions and mirror lemmas of the same-shape VINT entries (docs/auto.md).

One row per Wave32 rj-arith entry of a VINT class whose result is one 32-bit VGPR per lane
computed from 32-bit sources: the shape (U unary, B binary, BL binary with the lane index, T
ternary) and the entry's lane function as a term of the lean-rj-arith kernel it runs (`x`, `y`,
`z` the sources, `l` the lane). The script writes RjIsa/Logic/Cdna5/Auto/Lanes.lean: for each row
the lane function `lane_<stem>` and its mirror lemma `mirror{U,B,BL,T}_<stem>`, all proved by the
same script per shape (`mirror_unfold`: the entry, its prologue and kernel unfolded on the call
frame, then `rfl` against the lane function). tools/isadiff/auto5.py reads the tables `MIRROR_U`,
`MIRROR_B`, `MIRROR_BL` and `MIRROR_T` from here.

  auto5_lanes.py [--check]    write Lanes.lean; --check compares instead
"""

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "RjIsa/Logic/Cdna5/Auto/Lanes.lean"

I = "RjArith.Int."
NARROW = "RjArith.Amdgpu.Conversion.narrowInt"

# (stem, shape, lane term, route): route "vgpr" when the entry returns `MirrorOut.vgpr "d" .int`
# of `mapExec` (`mirror{B,BL,T}_of`), "out" for the pack conversions (`ConversionBasic.out`: the
# lane read through `outLane`), "sad" for the single SAD entries (`outD`; the SAD script of
# RjIsa.Logic.Cdna5.Auto.MirrorTac).
ROWS = [
    ("not_b32", "U", I + "BooleanOp.apply .not x 0", "vgpr"),
    ("bfrev_b32", "U", I + "bitfieldLane .reverse x 0 0", "vgpr"),
    ("clz_i32_u32", "U", I + "bitCountLane .leading x 0 0", "vgpr"),
    ("ctz_i32_b32", "U", I + "bitCountLane .trailing x 0 0", "vgpr"),
    ("cls_i32", "U", I + "bitCountLane .sign x 0 0", "vgpr"),
    ("prng_b32", "U", I + "BooleanOp.apply .prng x 0", "vgpr"),
    ("mul_i32_i24", "B", I + "integerMulLane 24 true false false x y", "vgpr"),
    ("mul_hi_i32_i24", "B", I + "integerMulLane 24 true true false x y", "vgpr"),
    ("mul_u32_u24", "B", I + "integerMulLane 24 false false false x y", "vgpr"),
    ("mul_hi_u32_u24", "B", I + "integerMulLane 24 false true false x y", "vgpr"),
    ("min_i32", "B", I + "MinMax.lane .min true false x y 0", "vgpr"),
    ("max_i32", "B", I + "MinMax.lane .max true false x y 0", "vgpr"),
    ("min_u32", "B", I + "MinMax.lane .min false false x y 0", "vgpr"),
    ("max_u32", "B", I + "MinMax.lane .max false false x y 0", "vgpr"),
    ("lshlrev_b32", "B", I + "shiftLane32 .left x y", "vgpr"),
    ("lshrrev_b32", "B", I + "shiftLane32 .logicalRight x y", "vgpr"),
    ("ashrrev_i32", "B", I + "shiftLane32 .arithmeticRight x y", "vgpr"),
    ("xnor_b32", "B", I + "BooleanOp.apply .xnor x y", "vgpr"),
    ("sub_nc_u32", "B", I + "Add.lane .sub false false x y 0", "vgpr"),
    ("subrev_nc_u32", "B", I + "Add.lane .subrev false false x y 0", "vgpr"),
    ("sub_nc_i32", "B", I + "Add.lane .sub true false x y 0", "vgpr"),
    ("add_nc_i32", "B", I + "Add.lane .add true false x y 0", "vgpr"),
    ("bfm_b32", "B", I + "bitfieldLane .mask x y 0", "vgpr"),
    ("bcnt_u32_b32", "B", I + "bitCountLane .population x y 0", "vgpr"),
    ("mbcnt_lo_u32_b32", "BL", I + "bitCountLane .maskedLow x y l", "vgpr"),
    ("mbcnt_hi_u32_b32", "BL", I + "bitCountLane .maskedHigh x y l", "vgpr"),
    ("cvt_pk_u16_u32", "B", f"{NARROW} true x ||| ({NARROW} true y <<< 16)", "out"),
    ("cvt_pk_i16_i32", "B", f"{NARROW} false x ||| ({NARROW} false y <<< 16)", "out"),
    ("mul_lo_u32", "B", I + "integerMulLane 32 false false false x y", "vgpr"),
    ("mul_hi_u32", "B", I + "integerMulLane 32 false true false x y", "vgpr"),
    ("mul_hi_i32", "B", I + "integerMulLane 32 true true false x y", "vgpr"),
    ("mad_i32_i24", "T", I + "integerMadLane 24 true false 0 0 x y z", "vgpr"),
    ("mad_u32_u24", "T", I + "integerMadLane 24 false false 0 0 x y z", "vgpr"),
    ("bfe_u32", "T", I + "bitfieldLane .extractUnsigned x y z", "vgpr"),
    ("bfe_i32", "T", I + "bitfieldLane .extractSigned x y z", "vgpr"),
    ("bfi_b32", "T", I + "bitfieldLane .insert x y z", "vgpr"),
    ("alignbit_b32", "T", I + "bitfieldLane .alignBit x y z", "vgpr"),
    ("alignbyte_b32", "T", I + "bitfieldLane .alignByte x y z", "vgpr"),
    ("perm_b32", "T", I + "bitfieldLane .permute x y z", "vgpr"),
    ("lerp_u8", "T", I + "Ternary.evaluate .lerp x y z", "vgpr"),
    ("min3_i32", "T", I + "MinMax.lane .min3 true false x y z", "vgpr"),
    ("min3_u32", "T", I + "MinMax.lane .min3 false false x y z", "vgpr"),
    ("max3_i32", "T", I + "MinMax.lane .max3 true false x y z", "vgpr"),
    ("max3_u32", "T", I + "MinMax.lane .max3 false false x y z", "vgpr"),
    ("med3_i32", "T", I + "MinMax.lane .median true false x y z", "vgpr"),
    ("med3_u32", "T", I + "MinMax.lane .median false false x y z", "vgpr"),
    ("sad_u8", "T", I + "sadLane .u8 false (0#32 ++ x) y (fun _ => z) ⟨0, by decide⟩",
     "sad"),
    ("sad_hi_u8", "T", I + "sadLane .highU8 false (0#32 ++ x) y (fun _ => z) ⟨0, by decide⟩",
     "sad"),
    ("sad_u16", "T", I + "sadLane .u16 false (0#32 ++ x) y (fun _ => z) ⟨0, by decide⟩",
     "sad"),
    ("sad_u32", "T", I + "sadLane .u32 false (0#32 ++ x) y (fun _ => z) ⟨0, by decide⟩",
     "sad"),
    ("msad_u8", "T", I + "sadLane .maskedU8 false (0#32 ++ x) y (fun _ => z) ⟨0, by decide⟩",
     "sad"),
    ("mad_u32", "T", I + "Ternary.evaluate .mad x y z", "vgpr"),
    ("xor3_b32", "T", I + "Ternary.evaluate .xor3 x y z", "vgpr"),
    ("xad_u32", "T", I + "Ternary.evaluate .xorAdd x y z", "vgpr"),
    ("lshl_add_u32", "T", I + "Ternary.evaluate .shiftAdd x y z", "vgpr"),
    ("add_lshl_u32", "T", I + "Ternary.evaluate .addShift x y z", "vgpr"),
    ("lshl_or_b32", "T", I + "Ternary.evaluate .shiftOr x y z", "vgpr"),
    ("and_or_b32", "T", I + "Ternary.evaluate .andOr x y z", "vgpr"),
    ("or3_b32", "T", I + "Ternary.evaluate .or3 x y z", "vgpr"),
    ("add3_u32", "T", I + "Add.lane .add3 false false x y z", "vgpr"),
    ("add_max_i32", "T", I + "MinMax.lane .addMax true false x y z", "vgpr"),
    ("add_max_u32", "T", I + "MinMax.lane .addMax false false x y z", "vgpr"),
    ("add_min_i32", "T", I + "MinMax.lane .addMin true false x y z", "vgpr"),
    ("add_min_u32", "T", I + "MinMax.lane .addMin false false x y z", "vgpr"),
    ("maxmin_u32", "T", I + "MinMax.lane .maxmin false false x y z", "vgpr"),
    ("minmax_u32", "T", I + "MinMax.lane .minmax false false x y z", "vgpr"),
    ("maxmin_i32", "T", I + "MinMax.lane .maxmin true false x y z", "vgpr"),
    ("minmax_i32", "T", I + "MinMax.lane .minmax true false x y z", "vgpr"),
]

# The entry whose modifier word is its truth table (`mirrorT_bitop3_b32 mv`, side conditions
# decided on the instance).
BITOP3 = "bitop3_b32"

ARGS = {"U": "(x : BitVec 32)", "B": "(x y : BitVec 32)", "BL": "(l : Nat) (x y : BitVec 32)",
        "T": "(x y z : BitVec 32)"}
KIND = {"U": "MirrorU", "B": "MirrorB", "BL": "MirrorBL", "T": "MirrorT"}
INTRO = {"U": "e d a he hne", "B": "e d a b he hne", "BL": "e d a b he hne",
         "T": "e d a b c he hne"}


def entry(stem):
    return f"rj_arith_v_{stem}_w32"


def lemma(shape, stem):
    return f"mirror{shape}_{stem}"


def mirror_text(stem, shape, term, route):
    e = f"RjArith.Api.{entry(stem)}"
    lane = f"lane_{stem}"
    mv = " 0" if shape == "T" else ""
    unfold = f"  mirror_unfold [{e}, readExec32 he, hne]\n"
    if route == "vgpr" and shape != "U":
        start = f"  refine mirror{shape}_of fun {INTRO[shape]} => ?_\n"
        end = "  rfl\n"
    elif route == "vgpr":
        start = f"  intro {INTRO[shape]}\n"
        end = "  rfl\n"
    elif route == "out":
        start = f"  intro {INTRO[shape]}\n"
        end = "  refine ⟨_, rfl, fun l hl => ?_⟩\n  mirror_lanes [hl]\n"
    else:
        op = "RjArith.Int.SadOp." + term.split("sadLane .")[1].split()[0]
        start = f"  intro {INTRO[shape]}\n"
        end = ("  refine ⟨_, rfl, fun l hl => ?_⟩\n"
               "  simp [RjIsa.Exec.outLane, RjIsa.Exec.outVgpr?, RjArith.OutOperand.exact,\n"
               "    RjArith.Vgpr.mapExec, RjArith.Vgpr.lane, RjIsa.Exec.Cdna5.vgprOf32,\n"
               f"    RjArith.Api.IntegerWide.outD, hl, (by decide : ¬ 1 < {op}.inputs),\n"
               f"    (by decide : 0 < {op}.outputs)]\n"
               "  rw [ofFn_lane a hl, ofFn_lane c hl, ofFn_lane d hl]\n"
               "  exact ite_congr rfl (fun _ => (sadLane_c _ _ _ _ _ _).trans rfl) fun _ => rfl\n")
    return (f"/-- The lane function of `{entry(stem)}`. -/\n"
            f"def {lane} {ARGS[shape]} : BitVec 32 :=\n  {term}\n\n"
            f"theorem {lemma(shape, stem)} : {KIND[shape]} {e}{mv} {lane} := by\n"
            f"{start}{unfold}{end}")


def bitop3_text():
    e = f"RjArith.Api.{entry(BITOP3)}"
    return f"""/-- The lane function of `{entry(BITOP3)}` with the truth table in the modifier word `t`. -/
def lane_{BITOP3} (t : BitVec 64) (x y z : BitVec 32) : BitVec 32 :=
  RjArith.Int.truthTableWords (RjArith.Int.tableWords (t.setWidth 8)) x y z

/-- `V_BITOP3_B32` under a modifier word that holds only its truth table (and CLAMP), without DPP
controls. -/
theorem mirrorT_{BITOP3} (t : BitVec 64)
    (ht : t &&& ~~~(RjArith.Int.bitop3TableMask ||| RjArith.aluClamp) = 0) (hd : t >>> 32 = 0) :
    MirrorT {e} t (lane_{BITOP3} t) := by
  refine mirrorT_of fun e d a b c he hne => ?_
  mirror_unfold [{e}, readExec32 he, hne, hd, ht]
  rfl
"""


def lean_text():
    body = "\n".join(mirror_text(*r) for r in ROWS)
    return f"""-- SPDX-License-Identifier: MIT
-- Generated by tools/isadiff/auto5_lanes.py; do not edit.
import RjIsa.Logic.Cdna5.Auto.MirrorTac

/-!
# Automated region proofs on gfx1250: the lane functions of the same-shape VINT entries

For each Wave32 rj-arith entry of a same-shape VINT class (one 32-bit VGPR result per lane from
32-bit sources) the lane function `lane_<stem>`, a term of the lean-rj-arith kernel the entry
runs, and its mirror lemma (`MirrorU`, `MirrorB`, `MirrorBL`, `MirrorT`), all proved by the same
script per shape (`mirror_unfold`, then `rfl`). `V_MOV_B32`, `V_AND/OR/XOR_B32` and
`V_ADD_NC_U32` keep their lemmas of `RjIsa.Logic.Cdna5.Auto.Vint`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Logic.Examples.Cdna5

{body}
{bitop3_text()}
end RjIsa.Logic.Cdna5.Auto
"""


def _tables():
    u = {"rj_arith_v_mov_b32_w32": ("mirrorU_mov", "id")}
    b = {
        "rj_arith_v_and_b32_w32": ("mirrorB_and", "(· &&& ·)"),
        "rj_arith_v_or_b32_w32": ("mirrorB_or", "(· ||| ·)"),
        "rj_arith_v_xor_b32_w32": ("mirrorB_xor", "(· ^^^ ·)"),
        "rj_arith_v_add_nc_u32_w32": ("mirrorB_add", "addNc"),
    }
    bl, t = {}, {}
    for stem, shape, _term, _route in ROWS:
        row = (lemma(shape, stem), f"lane_{stem}")
        {"U": u, "B": b, "BL": bl, "T": t}[shape][entry(stem)] = row
    t[entry(BITOP3)] = (f"mirrorT_{BITOP3}", f"lane_{BITOP3}")
    return u, b, bl, t


# entry -> (mirror lemma, lane function), per family.
MIRROR_U, MIRROR_B, MIRROR_BL, MIRROR_T = _tables()
# Entries whose mirror lemma takes the modifier word (`lemma mv (by decide) (by decide)`).
MODS_ENTRIES = {entry(BITOP3)}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args(argv)
    text = lean_text()
    if a.check:
        if not OUT.exists() or OUT.read_text() != text:
            print(f"auto5_lanes --check: {OUT.relative_to(ROOT)} differs from a regeneration")
            return 1
    else:
        OUT.write_text(text)
    print(f"auto5_lanes{' --check' if a.check else ''}: {len(ROWS) + 1} entries ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
