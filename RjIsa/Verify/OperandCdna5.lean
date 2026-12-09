-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Cdna5
import RjIsa.Verify.Operand

/-!
# Lemmas and checks for the gfx1250 operand layer

* GPR indexing is the identity on gfx1250, and the bank a role reads from the state is
  `WaveState.vgprMsbForRole`;
* the V1 lane facts for cdna5 operands: a lane write touches only that lane of some VGPR inside the
  VGPR write mask, and masked lane writes leave inactive lanes unchanged;
* banking: an in-block read of a VGPR operand reads `field + 256 * bank` of its decoded role, and a
  whole-word lane write writes exactly that register (the bank of the decoded role: a `None`-role
  destination writes bank 0);
* executable checks against the native gfx1250 gate facts (bank-spanning pairs, the v1023 pair
  drop and zero read), packed 16-bit halves, 64-bit literals, BF16 inline constants and the VOPD
  fields.
-/

namespace RjIsa.Operand.Cdna5

open WaveState RjIsa.Operand

variable {c : WaveConfig}

/-! ## GPR indexing and the bank of a role -/

theorem applyGprIdxP_run_cdna5 (hf : c.family = .cdna5) (g : Loc → BitVec 64) (off : Nat)
    (role : VgprMsbRole) : (applyGprIdxP c off role).run g = off := by
  simp [applyGprIdxP, hf, IsaFamily.modeHasGprIdxEn, IsaFamily.isCdna4OrLower]

theorem vgprMsbForRoleP_run (s : WaveState c) (role : VgprMsbRole) :
    (vgprMsbForRoleP role).run (readLoc s) = s.vgprMsbForRole role := by
  simp [vgprMsbForRoleP, WaveState.vgprMsbForRole, WaveState.vgprMsbMode, vgprMsbOfMode]
  rfl

theorem resolvedVgprOffsetP_run (s : WaveState c) {t : OprType} {ev off : Nat}
    (h : staticVgprOffset t ev = some off) (role : VgprMsbRole) :
    (resolvedVgprOffsetP t ev role).run (readLoc s) = some (off + 256 * s.vgprMsbForRole role) := by
  simp [resolvedVgprOffsetP, h, vgprMsbForRoleP_run]

theorem validOperandVgprRange_cdna5 (hf : c.family = .cdna5) (reg words : Nat) :
    validOperandVgprRange c reg words = ownsVgpr c reg words := by
  simp [validOperandVgprRange, hf]

theorem readUnownedWordP_run_cdna5 (hf : c.family = .cdna5) (g : Loc → BitVec 64)
    (reg lane : Nat) : (readUnownedWordP c reg lane).run g = 0 := by
  simp [readUnownedWordP, hf]

/-- The VGPR an operand names for an access (reads: decoded role; writes: the decoded role's bank
too, GPR indexing being off). -/
theorem simdVgprBaseP_run (hf : c.family = .cdna5) (s : WaveState c) {o : Opnd} (write : Bool)
    (hr : o.readsValue = true) (hp : packedSrc o = none) (hpd : packedDst o = none) {off : Nat}
    (hoff : staticVgprOffset o.type o.ev = some off) :
    (simdVgprBaseP c o write).run (readLoc s) = some (off + 256 * s.vgprMsbForRole o.role) := by
  simp [simdVgprBaseP, resolvedVgprOffsetExecP, hr, hp, hpd, resolvedVgprOffsetP_run s hoff,
    applyGprIdxP_run_cdna5 hf]

/-! ## Banked reads and writes -/

/-- An in-block lane read of a (non-packed) VGPR operand reads its banked register. -/
theorem readLane32P_banked (hf : c.family = .cdna5) (s : WaveState c) {o : Opnd} (lane : Nat)
    (hr : o.readsValue = true) (hp : packedSrc o = none) (hpd : packedDst o = none) {off : Nat}
    (hoff : staticVgprOffset o.type o.ev = some off)
    (hin : ownsVgpr c (off + 256 * s.vgprMsbForRole o.role) 1 = true) :
    (readLane32P c o lane).run (readLoc s) =
      (s.readCell (.vgpr (off + 256 * s.vgprMsbForRole o.role) lane), []) := by
  simp [readLane32P, simdVgprBaseP_run hf s false hr hp hpd hoff, validOperandVgprRange_cdna5 hf,
    hin, readLaneExecP, hr, hp, resolvedVgprOffsetP_run s hoff, applyGprIdxP_run_cdna5 hf, noW,
    readVgprP]

/-- A VGPR operand outside the block reads 0. -/
theorem readLane32P_unowned (hf : c.family = .cdna5) (s : WaveState c) {o : Opnd} (lane : Nat)
    (hr : o.readsValue = true) (hp : packedSrc o = none) (hpd : packedDst o = none) {off : Nat}
    (hoff : staticVgprOffset o.type o.ev = some off)
    (hout : ownsVgpr c (off + 256 * s.vgprMsbForRole o.role) 1 = false) :
    (readLane32P c o lane).run (readLoc s) = (0, []) := by
  simp [readLane32P, simdVgprBaseP_run hf s false hr hp hpd hoff, validOperandVgprRange_cdna5 hf,
    hout, noW, readUnownedWordP_run_cdna5 hf]

/-- A whole-word lane write of a (non-packed) VGPR operand writes exactly its banked register:
the lane if it is in the VGPR write mask and the register in the block, nothing otherwise. -/
theorem writeLane32P_banked (hf : c.family = .cdna5) (s : WaveState c) {o : Opnd} (lane : Nat)
    (v : BitVec 32) (hr : o.readsValue = true) (hw : o.writable = true)
    (hbm : o.preserveBytes = false) (hp : packedSrc o = none) (hpd : packedDst o = none) {off : Nat}
    (hoff : staticVgprOffset o.type o.ev = some off) :
    (writeLane32P c o lane v).run (readLoc s) =
      (if s.vgprWriteMaskView.getLsbD lane && ownsVgpr c (off + 256 * s.vgprMsbForRole o.role) 1
       then [.word (.vgpr (off + 256 * s.vgprMsbForRole o.role) lane) v] else []) := by
  have hbm' : o.writeByteMask = 0xF := by simp [Opnd.writeByteMask, hbm]
  have hwm : readLoc s .vgprWriteMask = s.vgprWriteMask := rfl
  simp only [writeLane32P, hbm', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  by_cases ho : ownsVgpr c (off + 256 * s.vgprMsbForRole o.role) 1 <;>
    by_cases hm : (s.vgprWriteMask &&& c.laneMask).getLsbD lane <;>
    simp [ho, hm, simdVgprBaseP_run hf s true hr hp hpd hoff, validOperandVgprRange_cdna5 hf,
      writeLaneExecP, hw, hpd, resolvedVgprOffsetP_run s hoff, applyGprIdxP_run_cdna5 hf,
      writeVgprP, hwm, WaveState.vgprWriteMaskView]

/-! ## Lane writes touch only their lane (V1) -/

theorem writeVgprMaskedP_lane (g : Loc → BitVec 64) (reg lane : Nat) (v : BitVec 32)
    (bm : BitVec 4) : ∀ w ∈ (writeVgprMaskedP c reg lane v bm).run g, LaneW c g lane w := by
  intro w hw x hx
  simp only [writeVgprMaskedP, Rd.run_bind, vgprWriteMaskP_run, Rd.run_pure'] at hw
  split at hw
  · rename_i hc
    simp only [List.mem_singleton] at hw
    subst hw
    simp only [Write.locs, List.mem_singleton] at hx
    simp only [Bool.and_eq_true] at hc
    exact ⟨reg, hx, hc.1⟩
  · simp at hw

theorem writeLaneExecP_lane (g : Loc → BitVec 64) (o : Opnd) (lane : Nat) (v : BitVec 32) :
    ∀ w ∈ (writeLaneExecP c o lane v).run g, LaneW c g lane w := by
  intro w hw
  simp only [writeLaneExecP] at hw
  split at hw
  · simp at hw
  · split at hw
    · simp only [Rd.run_bind] at hw
      exact writeVgprMaskedP_lane g _ lane _ _ w hw
    · simp only [Rd.run_bind] at hw
      split at hw
      · simp only [Rd.run_bind] at hw
        exact writeVgprP_lane g _ lane v w hw
      · simp only [Rd.run_pure', List.mem_singleton] at hw
        subst hw; exact LaneW.error g lane _

theorem writeLaneMaskedP_lane (g : Loc → BitVec 64) (o : Opnd) (lane : Nat) (v : BitVec 32)
    (bm : BitVec 4) : ∀ w ∈ (writeLaneMaskedP c o lane v bm).run g, LaneW c g lane w := by
  intro w hw
  simp only [writeLaneMaskedP, Rd.run_bind] at hw
  split at hw
  · simp at hw
  · split at hw
    · simp at hw
    · exact writeVgprMaskedP_lane g _ lane v bm w hw

theorem writeLane32P_lane (g : Loc → BitVec 64) (o : Opnd) (lane : Nat) (v : BitVec 32) :
    ∀ w ∈ (writeLane32P c o lane v).run g, LaneW c g lane w := by
  intro w hw
  simp only [writeLane32P] at hw
  split at hw
  · exact writeLaneMaskedP_lane g o lane v _ w hw
  · simp only [Rd.run_bind] at hw
    split at hw
    · split at hw
      · simp at hw
      · simp only [Rd.run_bind, vgprWriteMaskP_run] at hw
        split at hw
        · simp at hw
        · exact writeLaneExecP_lane g o lane v w hw
    · exact writeLaneExecP_lane g o lane v w hw

theorem writeLanesAux_lane (g : Loc → BitVec 64) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) : ∀ (ls : List Nat),
      ∀ w ∈ (writeLanesAux c o lanes vals ls).run g, ∀ x ∈ w.locs,
        ∃ l ∈ ls, lanes.getLsbD l = true ∧
          ∃ r, x = .cell (.vgpr r l) ∧ (g .vgprWriteMask &&& c.laneMask).getLsbD l = true
  | [] => by intro w hw; simp [writeLanesAux] at hw
  | l :: ls => by
    intro w hw x hx
    simp only [writeLanesAux] at hw
    split at hw
    · rename_i hl
      simp only [Rd.run_bind, Rd.run_pure', List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨r, hr, hm⟩ := writeLane32P_lane g o l (vals l) w hw x hx
        exact ⟨l, List.mem_cons.2 (Or.inl rfl), hl, r, hr, hm⟩
      · obtain ⟨l', hl', h1, h2⟩ := writeLanesAux_lane g o lanes vals ls w hw x hx
        exact ⟨l', List.mem_cons.2 (Or.inr hl'), h1, h2⟩
    · simp only [Rd.run_bind, Rd.run_pure', List.nil_append] at hw
      obtain ⟨l', hl', h1, h2⟩ := writeLanesAux_lane g o lanes vals ls w hw x hx
      exact ⟨l', List.mem_cons.2 (Or.inr hl'), h1, h2⟩

/-- Masked wave32 lane writes leave inactive lanes unchanged: a lane outside the lane mask (EXEC)
or the VGPR write mask keeps its value in every VGPR. -/
theorem writeLanes32_inactive (s : WaveState c) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) {l : Nat}
    (hl : ¬ (lanes.getLsbD l = true ∧ s.vgprWriteMaskView.getLsbD l = true)) (r : Nat) :
    (exec (writeLanes32P c o lanes vals) s).readCell (.vgpr r l) = s.readCell (.vgpr r l) := by
  apply readCell_applyWrites
  intro hm
  simp only [writeSet, List.mem_flatMap] at hm
  obtain ⟨w, hw, hx⟩ := hm
  obtain ⟨l', -, h1, r', hr, h2⟩ := writeLanesAux_lane (readLoc s) o lanes vals _ w hw _ hx
  simp only [Loc.cell.injEq, Cell.vgpr.injEq] at hr
  obtain ⟨-, rfl⟩ := hr
  exact hl ⟨h1, h2⟩

/-! ## Checks (native gfx1250 gate facts and operand details) -/

namespace Smoke

def cfg : WaveConfig := WaveConfig.gfx1250Full

def s0 : WaveState cfg := WaveState.dispatchRaw cfg {} 0

/-- Lane 0 of VGPR `r` holds `v`. -/
def put (s : WaveState cfg) (r : Nat) (v : BitVec 32) : WaveState cfg := s.writeCell (.vgpr r 0) v

def lane0 (s : WaveState cfg) (r : Nat) : BitVec 32 := s.readCell (.vgpr r 0)

-- Bank selection: S_SET_VGPR_MSB 0x42 = src0 bank 2, dst bank 1.
#guard (s0.setVgprMsbMode 0x42).vgprMsbForRole .src0 == 2
#guard (s0.setVgprMsbMode 0x42).vgprMsbForRole .dst == 1
-- A src0 VGPR selector (OPR_SRC 256 + 5) under src0 bank 2 reads v517.
#guard (readLane32 ((put s0 517 7).setVgprMsbMode 0x42) (Opnd.reg .src 32 (256 + 5) .src0) 0).1 == 7
-- The same selector with role None reads bank 0 (v5).
#guard (readLane32 ((put s0 5 9).setVgprMsbMode 0x42) (Opnd.reg .src 32 (256 + 5)) 0).1 == 9
-- A dst write (OPR_VGPR 5, role Dst) under dst bank 1 lands in v261; role None lands in v5.
#guard lane0 (writeLane32 (s0.setVgprMsbMode 0x42) (Opnd.reg .vgpr 32 5 .dst) 0 3) 261 == 3
#guard lane0 (writeLane32 (s0.setVgprMsbMode 0x42) (Opnd.reg .vgpr 32 5) 0 3) 5 == 3
-- Native gate: with dst bank 1 a 64-bit write of field 255 writes v511 and v512 ...
#guard let t := writeLane64 (s0.setVgprMsbMode 0x40) (Opnd.reg .vgpr 64 255 .dst) 0 0x200000001
  lane0 t 511 == 1 && lane0 t 512 == 2
-- ... and a 64-bit source of field 255 in bank 0 reads v255 and v256.
#guard (readLane64 (put (put s0 255 1) 256 2) (Opnd.reg .src 64 (256 + 255) .src0) 0).1 ==
  0x0000000200000001
-- Native gate: a 64-bit destination at v1023 (dst bank 3) is dropped, no execution error.
#guard let t := writeLane64 (s0.setVgprMsbMode 0xC0) (Opnd.reg .vgpr 64 255 .dst) 0 0x1234
  lane0 t 1023 == 0 && t.execError.isNone
#guard (writeLane64P cfg (Opnd.reg .vgpr 64 255 .dst) 0 0x1234).run
  (readLoc (s0.setVgprMsbMode 0xC0)) == []
-- Native gate: a 64-bit source at v1023 (src0 bank 3) reads 0 in both words.
#guard (readLane64 ((put s0 1023 5).setVgprMsbMode 0x03) (Opnd.reg .src 64 (256 + 255) .src0) 0).1
  == 0
-- The 32-bit read of v1023 is in the block.
#guard (readLane32 ((put s0 1023 5).setVgprMsbMode 0x03) (Opnd.reg .src 32 (256 + 255) .src0) 0).1
  == 5
-- Wave32: lanes 32-63 are outside the storage; a write there is dropped.
#guard ((writeLane32 s0 (Opnd.reg .vgpr 32 5 .dst) 40 3).readCell (.vgpr 5 40)) == 0
-- Packed 16-bit source: OPR_SRC 256 + 128 + 5 is the high half of v5.
#guard (readLane32 (put s0 5 0xBEEF1234) { Opnd.reg .src 16 (256 + 128 + 5) .src0 with
  packedSrc16 := true } 0).1 == 0xBEEF
#guard (readLane32 (put s0 5 0xBEEF1234) { Opnd.reg .src 16 (256 + 5) .src0 with
  packedSrc16 := true } 0).1 == 0x1234
-- Packed 16-bit destination: the high half of v5 merges, the low half is kept.
#guard lane0 (writeLane32 (put s0 5 0xBEEF1234) { Opnd.reg .vgpr 16 (128 + 5) .dst with
  packedDst16 := true } 0 0xFFFFCAFE) 5 == 0xCAFE1234
-- 64-bit literal: 32-bit reads see the low word, 64-bit reads the full value.
#guard (readLane32 s0 (Opnd.literal64 64 0x123456789ABCDEF0) 0).1 == 0x9ABCDEF0
#guard (readLane64 s0 (Opnd.literal64 64 0x123456789ABCDEF0) 0).1 == 0x123456789ABCDEF0
#guard (readScalar32 s0 (Opnd.literal64 32 0x123456789ABCDEF0)).1 == 0x9ABCDEF0
-- Inline 1.0 (selector 242) in a 16-bit BF16 lane read is the high half of the F32 constant.
#guard (readLane32 s0 (Opnd.reg .src 16 242 .src0 .bf16) 0).1 == 0x3F80
#guard (readLane32 s0 (Opnd.reg .src 16 242 .src0 .f16) 0).1 == 0x3C00
#guard (readLane32 s0 (Opnd.reg .src 32 242 .src0) 0).1 == 0x3F800000
-- M0 is selector 125 on gfx1250; 124 (NULL) reads 0.
#guard (readScalar32 (s0.setM0 77) (Opnd.reg .ssrc 32 125)).1 == 77
#guard (readScalar32 (s0.setM0 77) (Opnd.reg .ssrc 32 124)).1 == 0
-- VOPDXY fields: v_dual_mov_b32 v1, v2 :: v_dual_add_nc_u32 v6, v3, v4
-- (opx 8, opy 16, srcx0 258, srcy0 259, vsrcy1 4, vdstx 1, vdsty 6).
#guard VopdXy.ofWords ((0xC8#32 <<< 24) ||| (8#32 <<< 22) ||| (16#32 <<< 17) ||| 258#32)
    ((1#32 <<< 24) ||| (3#32 <<< 17) ||| (4#32 <<< 9) ||| 259#32) 0 ==
  { opx := 8, opy := 16, srcx0 := 258, vsrcx1 := 0, srcy0 := 259, vsrcy1 := 4, vdstx := 1,
    vdsty := 6, literal := none }

end Smoke

end RjIsa.Operand.Cdna5
