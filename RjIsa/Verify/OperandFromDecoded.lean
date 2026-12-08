-- SPDX-License-Identifier: MIT
import RjIsa.Operand.FromDecoded
import RjIsa.Verify.Operand
import RjIsa.Verify.OperandSmoke

/-!
# Decoded operands: slice lemma and smoke tests

The source reads of a decoded instruction depend only on their slice, and executable checks of
the decoder adapter on real gfx950 encodings (SOP1/SOP2 with literals, VOP1 with SGPR, VGPR,
inline and 64-bit F64 literal sources, AccVGPR reads and writes, GPR indexing by role).
-/

namespace RjIsa.Operand

variable {c : WaveConfig}

/-- A decoded instruction's source reads for one lane depend only on `srcLaneSlice`. -/
theorem srcLaneReads_slice (s : WaveState c) (i : Decode.DecodedInst) (lane : Nat)
    (set : Nat → Setters) :
    (srcLaneReadsP c i lane set).run (srcLaneSlice s i lane set).get =
      (srcLaneReadsP c i lane set).run (readLoc s) := run_project s _

/-- A fieldless decoder operand is inert: it reads no state and writes nothing. -/
theorem ofDecoded_fieldless (o : Decode.Opnd) (x : Setters) (h : o.fieldless = true) :
    (Opnd.ofDecoded o x).readsValue = false ∧ (Opnd.ofDecoded o x).writable = false := by
  simp [Opnd.ofDecoded, h, Opnd.inert]

namespace Smoke

open WaveState

def dec (ws : Array (BitVec 32)) : Decode.DecodedInst := ((Decode.decode ws).map (·.1)).getD default

/-- `s_add_u32 s5, s1, 0x12345678`. -/
def iSAdd := dec #[0x8005FF01, 0x12345678]
#guard iSAdd.mnemonic == "s_add_u32"
#guard srcOperands iSAdd == [.reg .ssrc 32 1, .reg .simm32 32 0x12345678]
#guard (srcOperands iSAdd).map (rs s1) == [0x101, 0x12345678]
#guard (dstOperands iSAdd)[0]? == some (.reg .sdst 32 5)
-- The implicit SCC destination is fieldless, hence inert.
#guard (dstOperands iSAdd)[1]? == some (.inert .ssrcSpecialScc 1 253)

/-- `s_mov_b32 s0, 0xfffffff0`: the literal `val` is -16; `ev` is its 32-bit pattern. -/
def iSMovLit := dec #[0xBE8000FF, 0xFFFFFFF0]
#guard (iSMovLit.srcs.map (·.val)) == [-16]
#guard (srcOperands iSMovLit).map (rs s1) == [0xFFFFFFF0]
#guard ((srcLaneReadsP cfg.1 iSMovLit 0).run (readLoc s1)).1 == [0xFFFFFFF0]

-- `s_mov_b32 s0, m0`.
#guard (srcOperands (dec #[0xBE80007C])).map (rs s1) == [0x1234]

-- `v_mov_b32 v1, s2`, `v_mov_b32 v1, v2`, `v_mov_b32 v1, -1`.
#guard (srcOperands (dec #[0x7E020202])).map (rl s1 · 7) == [0x102]
#guard (srcOperands (dec #[0x7E020302])).map (rl s1 · 7) == [2007]
#guard (srcOperands (dec #[0x7E0202C1])).map (rl s1 · 7) == [0xFFFFFFFF]
#guard (dstOperands (dec #[0x7E020302])) == [.reg .vgpr 32 1]

/-- `v_cvt_f32_f64 v0, 0x40490fdb`: a 64-bit literal source with the F64 high-bits widening. -/
def iCvt := dec #[0x7E001EFF, 0x40490FDB]
def litF64 : Opnd :=
  { type := .simm32, size := 64, ev := 0x40490FDB, widening := some .f64HighBits }
#guard srcOperands iCvt == [litF64]
#guard (srcOperands iCvt).map (rl64 s1 · 3) == [0x40490FDB00000000]
#guard ((srcLaneReadsP cfg.1 iCvt 3).run (readLoc s1)).1 == [0x40490FDB00000000]

-- `v_accvgpr_read_b32 v1, a3` reads unified VGPR 259; `v_accvgpr_write_b32 a2, v1` writes
-- unified VGPR 258, which `v_accvgpr_read_b32 v1, a2` reads back.
#guard (srcOperands (dec #[0xD3D84001, 0x18000103])).map (rl s1 · 4) == [259004]
def iAccW := dec #[0xD3D94002, 0x18000101]
def iAccR := dec #[0xD3D84001, 0x18000102]
#guard (dstOperands iAccW) == [.reg .accvgpr 32 514]
#guard match (dstOperands iAccW)[0]?, (srcOperands iAccR)[0]? with
  | some d, some r => rl (writeLane32 s1 d 4 0xABCD) r 4 == 0xABCD && rl s1 r 4 == 0
  | _, _ => false

/-- GPR indexing applies by role: with M0 = (SRC0 mode, offset 3) the Src0 source of
`v_mov_b32 v1, v2` reads v5; without the role it reads v2. -/
def iVMov := dec #[0x7E020302]
#guard (srcOperands iVMov fun _ => { role := .src0 }).map (rl (sIdx 1) · 7) == [5007]
#guard (srcOperands iVMov).map (rl (sIdx 1) · 7) == [2007]

-- The slice suffices: the reads evaluated on the projection agree with the full state.
#guard ((srcLaneReadsP cfg.1 iVMov 7 fun _ => { role := .src0 }).run
  (srcLaneSlice (sIdx 1) iVMov 7 fun _ => { role := .src0 }).get).1 == [5007]
#guard ((srcLaneReadsP cfg.1 iSAdd 0).run (srcLaneSlice s1 iSAdd 0).get).1 == [0x101, 0x12345678]

end Smoke

end RjIsa.Operand
