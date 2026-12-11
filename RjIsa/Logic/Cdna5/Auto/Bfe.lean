-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Lanes
import RjIsa.Logic.Cdna5.Auto.SaluLanes

/-!
# Automated region proofs on gfx1250: the bitfield extracts read only their field bits

`V_BFE_U32` and `V_BFE_I32` read the low five bits of their offset (and of their width), and
`S_BFE_U32`/`S_BFE_I32` read bits [4:0] (offset) and [22:16] (width) of their packed `src1`.
lean-rj-arith's kernels mask exactly these bits (`RjArith.Int.bitfieldLane`: `b &&& 31`,
`c &&& 31`; `RjArith.Scalar.extract`: `field &&& (32 - 1)`, `(field >>> 16) &&& 127`), as rocjitsu
does (`lib/arith/src/integer/bitfield.cpp:23`, `lib/arith/src/scalar/scalar_field.cpp:21-22` @
e74d2436). LLVM #251310 replaces a constant BFE offset of 32 or more by its low five bits.

The PR-level facts, for every operand value:

* lane functions: `lane_bfe_u32_offset`, `lane_bfe_i32_offset` (offset `b` and `b &&& 31` give the
  same lane);
* the arithmetic entries the class bodies call, through the mirror lemmas of `Lanes`:
  `mirrorT_bfe_u32_offset`, `mirrorT_bfe_i32_offset` (the entry computes, on each EXEC lane, the
  extract at offset `b &&& 31`);
* an instruction's writes as `instOk_ternary` states them: `wTernary_bfe_u32_offset`,
  `wTernary_bfe_i32_offset` (a constant offset `k` and `k &&& 31` write the same cells);
* SALU, result and SCC together: `bfeU_field`, `bfeI_field` (`src1` and `src1 &&& 0x7F001F`), the
  entries `mirrorS_s_bfe_u32_field`, `mirrorS_s_bfe_i32_field`, and an instruction's writes
  `wSalu_bfeU_field`, `wSalu_bfeI_field` (a constant `src1` `k` and `k &&& 0x7F001F`).

The closer facts (`lane_equiv`, `cell_equiv`):

* `lane_bfe_i32_eq`: the closed form of the signed lane function (the unsigned one is
  `lane_bfe_u32_eq` of `Closer`); a literal offset or width folds to its low five bits;
* `bfeU_eq_field`, `bfeI_eq_field`: the SALU kernels as `sbfeU`/`sbfeI` (the same functions) of
  `src1 &&& 0x7F001F`, the bits they read. A different head symbol, so the rewrite does not loop;
* `or_and_field`, `field_and_or`: the mask through `|||`, so a literal operand of an `S_OR_B32`
  that builds `src1` folds to its read bits (`59 &&& 0x7F001F = 27`).

Every proof unfolds the kernels and rewrites; no `bv_decide` (lean-rj-arith's `bfe_mask` is
proved by `bv_decide` and is not used).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Logic.Examples.Cdna5

/-! ## Vector extracts: the offset's low five bits -/

theorem lane_bfe_u32_offset (a b c : BitVec 32) :
    lane_bfe_u32 a b c = lane_bfe_u32 a (b &&& 31) c := by
  simp only [lane_bfe_u32, RjArith.Int.bitfieldLane, BitVec.and_assoc, BitVec.and_self]

theorem lane_bfe_i32_offset (a b c : BitVec 32) :
    lane_bfe_i32 a b c = lane_bfe_i32 a (b &&& 31) c := by
  simp only [lane_bfe_i32, RjArith.Int.bitfieldLane, BitVec.and_assoc, BitVec.and_self]

/-- The `V_BFE_U32` entry computes, on each EXEC lane, the extract at offset `b &&& 31`. -/
theorem mirrorT_bfe_u32_offset :
    MirrorT RjArith.Api.rj_arith_v_bfe_u32_w32 0 (fun a b c => lane_bfe_u32 a (b &&& 31) c) := by
  have h : (fun a b c => lane_bfe_u32 a (b &&& 31) c) = lane_bfe_u32 :=
    funext fun a => funext fun b => funext fun c => (lane_bfe_u32_offset a b c).symm
  rw [h]
  exact mirrorT_bfe_u32

/-- The `V_BFE_I32` entry computes, on each EXEC lane, the extract at offset `b &&& 31`. -/
theorem mirrorT_bfe_i32_offset :
    MirrorT RjArith.Api.rj_arith_v_bfe_i32_w32 0 (fun a b c => lane_bfe_i32 a (b &&& 31) c) := by
  have h : (fun a b c => lane_bfe_i32 a (b &&& 31) c) = lane_bfe_i32 :=
    funext fun a => funext fun b => funext fun c => (lane_bfe_i32_offset a b c).symm
  rw [h]
  exact mirrorT_bfe_i32

/-- A `V_BFE_U32` with the constant offset `k` writes what it writes with `k &&& 31`. -/
theorem wTernary_bfe_u32_offset (r : Nat) (a c : SrcK) (k : BitVec 32) (s : WaveState cfg) :
    wTernary r lane_bfe_u32 a (.const k) c s =
      wTernary r lane_bfe_u32 a (.const (k &&& 31)) c s := by
  simp only [wTernary, srcV_const, ← lane_bfe_u32_offset]

/-- A `V_BFE_I32` with the constant offset `k` writes what it writes with `k &&& 31`. -/
theorem wTernary_bfe_i32_offset (r : Nat) (a c : SrcK) (k : BitVec 32) (s : WaveState cfg) :
    wTernary r lane_bfe_i32 a (.const k) c s =
      wTernary r lane_bfe_i32 a (.const (k &&& 31)) c s := by
  simp only [wTernary, srcV_const, ← lane_bfe_i32_offset]

/-! ## Scalar extracts: bits [4:0] and [22:16] of `src1` -/

theorem extract32_field (sg : Bool) (a b : BitVec 32) :
    RjArith.Scalar.extract sg a b = RjArith.Scalar.extract sg a (b &&& 0x7F001F#32) := by
  simp only [RjArith.Scalar.extract, BitVec.and_assoc, BitVec.ushiftRight_and_distrib]
  rfl

/-- `S_BFE_U32`: the same result and SCC from `src1` and `src1 &&& 0x7F001F`. -/
theorem bfeU_field (a b : BitVec 32) :
    RjArith.Scalar.bfeU a b = RjArith.Scalar.bfeU a (b &&& 0x7F001F#32) := by
  unfold RjArith.Scalar.bfeU
  rw [extract32_field false a b]

/-- `S_BFE_I32`: the same result and SCC from `src1` and `src1 &&& 0x7F001F`. -/
theorem bfeI_field (a b : BitVec 32) :
    RjArith.Scalar.bfeI a b = RjArith.Scalar.bfeI a (b &&& 0x7F001F#32) := by
  unfold RjArith.Scalar.bfeI
  rw [extract32_field true a b]

/-- The `S_BFE_U32` entry returns the kernel on `src1 &&& 0x7F001F`. -/
theorem mirrorS_s_bfe_u32_field : MirrorS .s2c RjArith.Api.rj_arith_s_bfe_u32
    (fun a b _ => RjArith.Scalar.bfeU a (b &&& 0x7F001F#32)) := by
  have h : (fun (a b : BitVec 32) (_ : Bool) => RjArith.Scalar.bfeU a (b &&& 0x7F001F#32)) =
      fun a b _ => RjArith.Scalar.bfeU a b :=
    funext fun a => funext fun b => funext fun _ => (bfeU_field a b).symm
  rw [h]
  exact mirrorS_s_bfe_u32

/-- The `S_BFE_I32` entry returns the kernel on `src1 &&& 0x7F001F`. -/
theorem mirrorS_s_bfe_i32_field : MirrorS .s2c RjArith.Api.rj_arith_s_bfe_i32
    (fun a b _ => RjArith.Scalar.bfeI a (b &&& 0x7F001F#32)) := by
  have h : (fun (a b : BitVec 32) (_ : Bool) => RjArith.Scalar.bfeI a (b &&& 0x7F001F#32)) =
      fun a b _ => RjArith.Scalar.bfeI a b :=
    funext fun a => funext fun b => funext fun _ => (bfeI_field a b).symm
  rw [h]
  exact mirrorS_s_bfe_i32

/-- An `S_BFE_U32` with the constant `src1` `k` writes (SGPR and SCC) what it writes with
`k &&& 0x7F001F`. -/
theorem wSalu_bfeU_field (d : Option Nat) (c : Bool) (a : SrcK) (k : BitVec 32)
    (s : WaveState cfg) :
    wSalu d c (fun a b _ => RjArith.Scalar.bfeU a b) a (.const k) s =
      wSalu d c (fun a b _ => RjArith.Scalar.bfeU a b) a (.const (k &&& 0x7F001F#32)) s := by
  simp only [wSalu, srcV_const, ← bfeU_field]

/-- An `S_BFE_I32` with the constant `src1` `k` writes (SGPR and SCC) what it writes with
`k &&& 0x7F001F`. -/
theorem wSalu_bfeI_field (d : Option Nat) (c : Bool) (a : SrcK) (k : BitVec 32)
    (s : WaveState cfg) :
    wSalu d c (fun a b _ => RjArith.Scalar.bfeI a b) a (.const k) s =
      wSalu d c (fun a b _ => RjArith.Scalar.bfeI a b) a (.const (k &&& 0x7F001F#32)) s := by
  simp only [wSalu, srcV_const, ← bfeI_field]

/-! ## Closer facts -/

/-- The lane function of `V_BFE_I32` (`RjArith.Int.bitfieldLane .extractSigned`). -/
theorem lane_bfe_i32_eq (x y z : BitVec 32) :
    lane_bfe_i32 x y z =
      (((((x ^^^ (0 - (x >>> 31))) >>> (y &&& 31)) ^^^ (0 - (x >>> 31))) &&&
          (((1 : BitVec 32) <<< (z &&& 31)) - 1)) ^^^ (((1 : BitVec 32) <<< (z &&& 31)) >>> 1)) -
        (((1 : BitVec 32) <<< (z &&& 31)) >>> 1) := rfl

/-- `S_BFE_U32`'s kernel on a `src1` whose unread bits are clear: the closer's normal form. -/
def sbfeU (a b : BitVec 32) : BitVec 32 × BitVec 32 := RjArith.Scalar.bfeU a b

/-- `S_BFE_I32`'s kernel on a `src1` whose unread bits are clear: the closer's normal form. -/
def sbfeI (a b : BitVec 32) : BitVec 32 × BitVec 32 := RjArith.Scalar.bfeI a b

theorem bfeU_eq_field (a b : BitVec 32) :
    RjArith.Scalar.bfeU a b = sbfeU a (b &&& 0x7F001F#32) :=
  bfeU_field a b

theorem bfeI_eq_field (a b : BitVec 32) :
    RjArith.Scalar.bfeI a b = sbfeI a (b &&& 0x7F001F#32) :=
  bfeI_field a b

theorem or_and_field (x y : BitVec 32) :
    (x ||| y) &&& 0x7F001F#32 = (x &&& 0x7F001F#32) ||| (y &&& 0x7F001F#32) :=
  BitVec.and_or_distrib_right

theorem field_and_or (x y : BitVec 32) :
    0x7F001F#32 &&& (x ||| y) = (0x7F001F#32 &&& x) ||| (0x7F001F#32 &&& y) :=
  BitVec.and_or_distrib_left

end RjIsa.Logic.Cdna5.Auto
