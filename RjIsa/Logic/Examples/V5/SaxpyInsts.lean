-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.LoopCount

/-!
# The O2 region `kernel_saxpy`: the instructions of the loop

The first sixteen words of the O2 region corpus `kernel_saxpy` (`tools/region/regions.py`,
`inventory/isa/cdna4/o2_regions.json`), gfx950 encodings as the corpus assembles them; the loop
region is `[b, b + 64)`, left at `b + 64` (the corpus continues with `ds_write_b32`,
`s_waitcnt` and `s_endpgm`):

    b+0:   v_lshlrev_b32_e32 v1, 2, v0                ; class 568
    b+4:   s_mov_b32 s6, 0                            ; class 0
    loop:
    b+8:   global_load_dword v2, v1, s[0:1]           ; class 1448
    b+16:  global_load_dword v3, v1, s[2:3]           ; class 1448
    b+24:  s_waitcnt vmcnt(0)                         ; class 86, SIMM16 = 0xF70
    b+28:  v_mad_u32_u24 v4, v2, s4, v3               ; class 857
    b+36:  global_store_dword v1, v4, s[2:3]          ; class 1456
    b+44:  v_add_u32_e32 v1, 0x100, v1                ; class 602, literal
    b+52:  s_add_u32 s6, s6, 1                        ; class 127
    b+56:  s_cmp_lt_u32 s6, s5                        ; class 64
    b+60:  s_cbranch_scc1 loop                        ; class 79, SIMM16 = -14
    b+64:  (exit)

This file has the decodings of every instruction and, for each ALU instruction (`k` = 0, 1, 6, 7,
11, 13, 14, 15, the word index), its issue on the plain ALU issue machine
(`WaveAlu.aluMachine`) from a `Ready` state at `b + 4k`, with the cells the post-state reads
back:

* `v_lshlrev_b32`: `v1 := v0 * 4` (the shift by `2 & 31`) on the lanes of
  `EXEC & vgpr_write_mask` (`act`), from the lean-rj-arith entry
  `rj_arith_v_lshlrev_b32_w64` (`Int.shift32Wave64 .left`);
* `v_mad_u32_u24`: `v4 := (v2 & 0xffffff) * (s4 & 0xffffff) + v3` (modulo `2^32`) on `act`, from
  `rj_arith_v_mad_u32_u24_w64` (`Int.integerMadWave64 24 false`, `integerMadLane` without CLAMP:
  `madLane_u24`);
* `v_add_u32`: `v1 := 0x100 + v1` on `act`, from `rj_arith_v_add_nc_u32_w64`;
* `s_mov_b32 s6, 0`; `s_add_u32 s6, s6, 1` (SCC the carry); `s_cmp_lt_u32 s6, s5`
  (SCC `s6 <u s5`, from `rj_arith_s_cmp_lt_u32`);
* `s_cbranch_scc1`: to `b + 8` when SCC is set, to `b + 64` otherwise;
* `s_waitcnt vmcnt(0)`: the body reports `.waitFor (waitcntTarget 0xF70)` (VM_CNT 0, EXP_CNT 7,
  LGKM_CNT 15, the other counters at their defaults). On a wave whose counters satisfy it the
  event only records the target: every cell, the counters and the run state are kept and the PC
  advances (`waitPost`). The issue is still plain (no memory class, no clock read).

The memory instructions (`k` = 2, 4, 9) are the machine's memory path
(`RjIsa.Verify.MachineMem`); here only their decodings.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5.Saxpy

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5
open RjIsa.Logic.WaveAlu RjIsa.Logic.WaveSctrl RjIsa.Logic.Examples.V5
open RjIsa.Glue.Sctrl RjIsa.Exec.Hand.Cdna4.Sctrl

/-- The loop's sixteen words. -/
def code : Array (BitVec 32) :=
  #[0x24020082#32, 0xbe860080#32, 0xdc508000#32, 0x02000001#32, 0xdc508000#32, 0x03020001#32,
    0xbf8c0f70#32, 0xd1c30004#32, 0x040c0902#32, 0xdc708000#32, 0x00020401#32, 0x680202ff#32,
    0x00000100#32, 0x80068106#32, 0xbf0a0506#32, 0xbf85fff2#32]

theorem code_size : code.size = 16 := rfl

theorem code_size_lt : code.size < 2 ^ 32 := by decide

/-! ## The instructions -/

/-- `v_lshlrev_b32_e32 v1, 2, v0`. -/
def iShl : Decode.DecodedInst := { cls := 568, words := #[0x24020082#32] }
/-- `s_mov_b32 s6, 0`. -/
def iMovS6 : Decode.DecodedInst := { cls := 0, words := #[0xbe860080#32] }
/-- `global_load_dword v2, v1, s[0:1]` (SADDR, offset 0). -/
def iLoadX : Decode.DecodedInst := { cls := 1448, words := #[0xdc508000#32, 0x02000001#32] }
/-- `global_load_dword v3, v1, s[2:3]` (SADDR, offset 0). -/
def iLoadY : Decode.DecodedInst := { cls := 1448, words := #[0xdc508000#32, 0x03020001#32] }
/-- `s_waitcnt vmcnt(0)` (SIMM16 0xF70: EXP_CNT 7, LGKM_CNT 15). -/
def iWait : Decode.DecodedInst := { cls := 86, words := #[0xbf8c0f70#32] }
/-- `v_mad_u32_u24 v4, v2, s4, v3`. -/
def iMad : Decode.DecodedInst := { cls := 857, words := #[0xd1c30004#32, 0x040c0902#32] }
/-- `global_store_dword v1, v4, s[2:3]` (SADDR, offset 0). -/
def iStore : Decode.DecodedInst := { cls := 1456, words := #[0xdc708000#32, 0x00020401#32] }
/-- `v_add_u32_e32 v1, 0x100, v1` (literal). -/
def iAddV : Decode.DecodedInst := { cls := 602, words := #[0x680202ff#32, 0x00000100#32] }
/-- `s_add_u32 s6, s6, 1`. -/
def iAddS : Decode.DecodedInst := { cls := 127, words := #[0x80068106#32] }
/-- `s_cmp_lt_u32 s6, s5`. -/
def iCmp : Decode.DecodedInst := { cls := 64, words := #[0xbf0a0506#32] }
/-- `s_cbranch_scc1 loop` (SIMM16 0xFFF2 = -14). -/
def iBr : Decode.DecodedInst := { cls := 79, words := #[0xbf85fff2#32] }

theorem dec0 : Decode.decodeWindow (code.extract 0 code.size) = .ok (iShl, 1) := by rfl
theorem dec1 : Decode.decodeWindow (code.extract 1 code.size) = .ok (iMovS6, 1) := by rfl
theorem dec2 : Decode.decodeWindow (code.extract 2 code.size) = .ok (iLoadX, 2) := by rfl
theorem dec4 : Decode.decodeWindow (code.extract 4 code.size) = .ok (iLoadY, 2) := by rfl
theorem dec6 : Decode.decodeWindow (code.extract 6 code.size) = .ok (iWait, 1) := by rfl
theorem dec7 : Decode.decodeWindow (code.extract 7 code.size) = .ok (iMad, 2) := by rfl
theorem dec9 : Decode.decodeWindow (code.extract 9 code.size) = .ok (iStore, 2) := by rfl
theorem dec11 : Decode.decodeWindow (code.extract 11 code.size) = .ok (iAddV, 2) := by rfl
theorem dec13 : Decode.decodeWindow (code.extract 13 code.size) = .ok (iAddS, 1) := by rfl
theorem dec14 : Decode.decodeWindow (code.extract 14 code.size) = .ok (iCmp, 1) := by rfl
theorem dec15 : Decode.decodeWindow (code.extract 15 code.size) = .ok (iBr, 1) := by rfl

/-- The memory instructions are memory classes; the others are not. -/
theorem mem_classes : RjIsa.Machine.isMemClass 1448 = true ∧ RjIsa.Machine.isMemClass 1456 = true ∧
    RjIsa.Machine.isMemClass 86 = false := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## Forms and bodies -/

/-- A 24-bit VOP3 source (the factors of `v_mad_u32_u24`). -/
def m24 (t : OprType) (ev : Nat) (role : VgprMsbRole) : Opnd :=
  { type := t, size := 24, ev, role }

open Gen.Cdna4.Salu in
/-- `s_cmp_lt_u32`. -/
abbrev fCmpLt : Cdna4.Form := salu 64 "s_cmp_lt_u32" sCmpLtU32Sopc [.src 0, .src 1]
/-- `s_waitcnt`. -/
abbrev fWait : Cdna4.Form := Families.Sctrl.sopp "s_waitcnt" fun s _ => sWaitcntSopp s

open Gen.Cdna4.VintAlu in
theorem forms_568 : Table.forms 568 = some (vint 568 c568) := forms_vint (by decide) rfl
open Gen.Cdna4.VintAlu in
theorem forms_857 : Table.forms 857 = some (vint 857 c857) := forms_vint (by decide) rfl
theorem forms_cmpLt : Table.forms 64 = some fCmpLt := Salu.forms_of_salu (by rfl)
theorem forms_wait : Table.forms 86 = some fWait := Sctrl.forms_of_sctrl rfl

open Gen.Cdna4.VintAlu in
theorem cb_shl : (vint 568 c568).callback cfg iShl =
    Glue.executeBinary32 cfg "rj_arith_v_lshlrev_b32_w64" RjArith.Api.rj_arith_v_lshlrev_b32_w64
      cfg.arithmeticFlags 0 (vD 1) (vS0 130 .srcNolds) (vV1 0) := by rfl
open Gen.Cdna4.Salu in
theorem cb_mov : LoopCount.fMov.callback cfg iMovS6 =
    Glue.Salu.run cfg sMovB32Sop1 [sS 128, sD 6] := by rfl
theorem cb_wait : fWait.callback cfg iWait = sWaitcntSopp 3952 := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_mad : (vint 857 c857).callback cfg iMad =
    Glue.executeTernary32 cfg "rj_arith_v_mad_u32_u24_w64" RjArith.Api.rj_arith_v_mad_u32_u24_w64
      cfg.arithmeticFlags 0 (vD 4) (m24 .srcNolit 258 .src0) (m24 .srcSimple 4 .src1)
      (v3 .srcSimple 259 .src2) 0xF 0xF 0 := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_addV : (vint 602 c602).callback cfg iAddV =
    Glue.executeBinary32 cfg "rj_arith_v_add_nc_u32_w64" RjArith.Api.rj_arith_v_add_nc_u32_w64
      cfg.arithmeticFlags 0 (vD 1) (vS0 256 .simm32) (vV1 1) := by rfl
theorem cb_addS :
    Pilot.fAdd.callback cfg iAddS = Hand.Cdna4.sAddU32Sop2 cfg (sS 6) (sS 129) (sD 6) := by
  rfl
open Gen.Cdna4.Salu in
theorem cb_cmp : fCmpLt.callback cfg iCmp = Glue.Salu.run cfg sCmpLtU32Sopc [sS 6, sS 5] := by
  rfl
theorem cb_br : LoopCount.fBr.callback cfg iBr =
    condBranch sccP (Cdna4.fieldOf iBr "simm16") iBr.size := by rfl

theorem ds_shl : dstOperandsMeta iShl = [vD 1] := by rfl
theorem ds_mad : dstOperandsMeta iMad = [vD 4] := by rfl
theorem ds_addV : dstOperandsMeta iAddV = [vD 1] := by rfl
theorem ds_wait : dstOperandsMeta iWait = [] := by rfl
theorem ds_br : dstOperandsMeta iBr = [] := by rfl
theorem simm_br : Cdna4.fieldOf iBr "simm16" = 0xFFF2 := by rfl

theorem nt_mov : NoTtmp iMovS6 := by rfl
theorem nt_addS : NoTtmp iAddS := by rfl
theorem nt_cmp : NoTtmp iCmp := by rfl

theorem vD4 : VDst (vD 4) 4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem m24_v2 : VSrc (m24 .srcNolit 258 .src0) 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem v3_c_v3 : VSrc (v3 .srcSimple 259 .src2) 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Operand reads -/

theorem rd_sgprK (s : WaveState cfg) (k : Nat) (hk : k = 4 ∨ k = 5 ∨ k = 6) :
    (readScalar32P cfg (sS k)).run (readLoc s) = (s.readCell (.sgpr k), []) := by
  have h : (readScalar32P cfg (sS k)).run (readLoc s) =
      ((readLoc s (.cell (.sgpr k))).setWidth 32, []) := by
    rcases hk with rfl | rfl | rfl <;> rfl
  rw [h, readLoc_cell, setWidth_64_32]

theorem wr_s6 (g : Loc → BitVec 64) (v : BitVec 32) :
    (writeScalar32P cfg (sD 6) v).run g = [.word (.sgpr 6) v] := by rfl

/-- The inline constant 2 (`src0` 130) on every lane. -/
theorem lane_2 (g : Loc → BitVec 64) (l : Nat) :
    (readLane32P cfg (vS0 130 .srcNolds) l).run g = (2, []) := by rfl

/-- The literal 0x100 on every lane. -/
theorem lane_lit (g : Loc → BitVec 64) (l : Nat) :
    (readLane32P cfg (vS0 256 .simm32) l).run g = (0x100, []) := by rfl

/-- `s4` as the 24-bit `src1` of `v_mad_u32_u24`, on every lane. -/
theorem lane_s4 (s : WaveState cfg) (l : Nat) :
    (readLane32P cfg (m24 .srcSimple 4 .src1) l).run (readLoc s) = (s.readCell (.sgpr 4), []) := by
  have h : (readLane32P cfg (m24 .srcSimple 4 .src1) l).run (readLoc s) =
      ((readLoc s (.cell (.sgpr 4))).setWidth 32, []) := rfl
  rw [h, readLoc_cell, setWidth_64_32]

/-! ## Arithmetic from the lean-rj-arith entries -/

section Arith

open RjArith

theorem lshlrev_frame (flags mods exec : BitVec 64) (a b : Vgpr 64) :
    Api.rj_arith_v_lshlrev_b32_w64 (Exec.kernelFrame flags mods exec
      [("d", .ofVgprs (Exec.zeroVgprs 1)), ("a", .ofVgpr a), ("b", .ofVgpr b)]) =
      MirrorOut.vgpr "d" .int <$> (resolveAndValidate flags semStrict >>= fun flags =>
        Int.shift32Wave64 .left flags mods exec (vgprOf fun _ => 0) a b) := by
  frame_simp [Api.rj_arith_v_lshlrev_b32_w64, Exec.kernelFrame, zeroVgprs_one]

/-- `V_LSHLREV_B32`: B shifted left by `A & 31`. -/
theorem lshlrev_lanes (fa fb : Nat → BitVec 32) :
    LanesSpec2 Api.rj_arith_v_lshlrev_b32_w64 0 fa fb fun k => fb k <<< (fa k &&& 31) := by
  intro e va vb h
  refine ⟨Vgpr.mapExec e (vgprOf fun _ => 0) fun i =>
    Int.shiftLane32 .left ((vgprOf va).lane i.val) ((vgprOf vb).lane i.val), ?_,
    fun k hk hek => ?_⟩
  · rw [lshlrev_frame, flags_cfg]
    show MirrorOut.vgpr "d" .int <$> Int.shift32Wave64 .left 0x20000#64 0 e _ _ _ = _
    rw [shift32Wave64_lift _ _ _ _ _ _ _ (by exact BitVec.zero_ushiftRight)
      (fun h => Exec.halfWaveFlags_zero h) (by rw [zero_and64]; exact validate_zero)]
    rfl
  · rw [lane_mapExec _ _ _ hk]
    simp only [hek, ↓reduceIte, lane_vgprOf _ hk, (h k hk hek).1, (h k hk hek).2,
      Int.shiftLane32]

/-- A left shift by `2 & 31` is a multiplication by 4. -/
theorem shl2 (x : BitVec 32) : x <<< ((2 : BitVec 32) &&& 31) = x * 4 := by
  have h : (2 : BitVec 32) &&& 31 = 2 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [h, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_mul]
  simp [Nat.shiftLeft_eq]

/-- `v_lshlrev_b32 _, 2, b`: B times 4 on every active lane. -/
theorem shl2_lanes (fb : Nat → BitVec 32) :
    LanesSpec2 Api.rj_arith_v_lshlrev_b32_w64 0 (fun _ => 2) fb fun k => fb k * 4 := by
  have h := lshlrev_lanes (fun _ => 2) fb
  simp only [shl2] at h
  exact h

theorem mad_frame (flags mods exec : BitVec 64) (a b c : Vgpr 64) :
    Api.rj_arith_v_mad_u32_u24_w64 (Exec.kernelFrame flags mods exec
      [("d", .ofVgprs (Exec.zeroVgprs 1)), ("a", .ofVgpr a), ("b", .ofVgpr b), ("c", .ofVgpr c)]) =
      MirrorOut.vgpr "d" .int <$> (resolveAndValidate flags semStrict >>= fun flags =>
        Int.integerMadWave64 24 false flags mods exec (vgprOf fun _ => 0) a b c) := by
  frame_simp [Api.rj_arith_v_mad_u32_u24_w64, Exec.kernelFrame, zeroVgprs_one]

/-- `mad<24, unsigned>` on one Wave32 without modifiers: `integerMadLane` without CLAMP on
`exec`. -/
theorem mad_lift (flags : BitVec 64) (exec : BitVec 32) (d a b c : Vgpr 32)
    (hv : validate flags 0 = .ok ()) :
    Int.integerMad 24 false flags 0 exec d a b c =
      .ok (Vgpr.mapExec exec d fun i => Int.integerMadLane 24 false false 0 0 a[i] b[i] c[i]) := by
  unfold Int.integerMad
  dsimp only
  rw [Dpp.dispatch_noDpp _ _ _ _ (by decide)]
  simp only [zero_and64, hv, bne_self_eq_false]
  by_cases he : exec = 0
  · subst he
    simp only [beq_self_eq_true, ↓reduceIte, Vgpr.mapExec_zero]
    rfl
  · simp only [he, beq_iff_eq, ↓reduceIte]
    rfl

/-- `mad_wave64<24, unsigned>` without modifiers: the EXEC lifting of `integerMadLane`. -/
theorem madWave64_lift (flags exec : BitVec 64) (d a b c : Vgpr 64)
    (hv : validate flags 0 = .ok ()) :
    Int.integerMadWave64 24 false flags 0 exec d a b c =
      .ok (Vgpr.mapExec exec d fun i =>
        Int.integerMadLane 24 false false 0 0 (a.lane i.val) (b.lane i.val) (c.lane i.val)) := by
  unfold Int.integerMadWave64
  exact wave64Halves_lift exec 0 d
    (fun l => Int.integerMadLane 24 false false 0 0 (a.lane l) (b.lane l) (c.lane l)) _
    (fun h => Exec.halfWaveFlags_zero h) fun h e _ => by
      rw [mad_lift _ _ _ _ _ _ hv]
      simp only [half_getElem]

/-- One lane of `V_MAD_U32_U24` without CLAMP: the low word of
`zext(a[23:0]) * zext(b[23:0]) + zext(c)`, i.e. the wrapping
`(a & 0xffffff) * (b & 0xffffff) + c`. -/
theorem madLane_u24 (a b c : BitVec 32) :
    Int.integerMadLane 24 false false 0 0 a b c = (a &&& 0xffffff) * (b &&& 0xffffff) + c := by
  have hm : BitVec.allOnes 32 >>> 8 = 0xffffff#32 := by decide
  have hm' : BitVec.allOnes 32 >>> 0 = BitVec.allOnes 32 := BitVec.ushiftRight_zero _
  apply BitVec.eq_of_toNat_eq
  simp only [Int.integerMadLane, Int.Wide.extendInteger, Bool.false_eq_true, ↓reduceIte,
    BitVec.ushiftRight_zero, Nat.reduceSub, hm, hm', BitVec.and_allOnes, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth]
  have ha := (a &&& 0xffffff#32).isLt
  have hb := (b &&& 0xffffff#32).isLt
  have hc := c.isLt
  generalize (a &&& 0xffffff#32).toNat = x at *
  generalize (b &&& 0xffffff#32).toNat = y at *
  generalize c.toNat = z at *
  have hx : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  have hy : y % 2 ^ 64 = y := Nat.mod_eq_of_lt (by omega)
  have hz : z % 2 ^ 64 = z := Nat.mod_eq_of_lt (by omega)
  rw [hx, hy, hz]
  generalize x * y = p
  omega

/-- `V_MAD_U32_U24` Wave64 without modifiers: `(A & 0xffffff) * (B & 0xffffff) + C` on every
active lane. -/
theorem mad_lanes (fa fb fc : Nat → BitVec 32) :
    LanesSpec3 Api.rj_arith_v_mad_u32_u24_w64 0 fa fb fc
      fun k => (fa k &&& 0xffffff) * (fb k &&& 0xffffff) + fc k := by
  intro e va vb vc h
  refine ⟨Vgpr.mapExec e (vgprOf fun _ => 0) fun i =>
    Int.integerMadLane 24 false false 0 0 ((vgprOf va).lane i.val) ((vgprOf vb).lane i.val)
      ((vgprOf vc).lane i.val), ?_, fun k hk hek => ?_⟩
  · rw [mad_frame, flags_cfg]
    show MirrorOut.vgpr "d" .int <$> Int.integerMadWave64 24 false 0x20000#64 0 e _ _ _ _ = _
    rw [madWave64_lift _ _ _ _ _ _ validate_zero]
    rfl
  · rw [lane_mapExec _ _ _ hk]
    simp only [hek, ↓reduceIte, lane_vgprOf _ hk, (h k hk hek).1, (h k hk hek).2.1,
      (h k hk hek).2.2, madLane_u24]

theorem cmp_lt_frame (flags inst : BitVec 64) (x a b : BitVec 32) :
    Api.rj_arith_s_cmp_lt_u32 (.complete flags (some inst) none
      [("scc", .ofWord x), ("a", .ofWord a), ("b", .ofWord b)]) =
    (fun scc => Scalar.out [.mask "scc" scc]) <$>
      Scalar.FpCompare.integerEntry flags inst (Scalar.FpCompare.integerScc false .less a b) := by
  frame_simp [Api.rj_arith_s_cmp_lt_u32]

theorem scc_lt (a b : BitVec 32) :
    (Scalar.FpCompare.integerScc false .less a b != 0#32) = decide (a < b) := by
  by_cases h : a < b <;>
    simp [Scalar.FpCompare.integerScc, integerCompareResult, h]

end Arith

open Gen.Cdna4.Salu in
/-- `s_cmp_lt_u32` (class 64) on sources read without reports: SCC is `a <u b`. -/
theorem sCmpLtU32_spec (o0 o1 : Opnd) (g : Loc → BitVec 64) {a b : BitVec 32}
    (ha : (readScalar32P cfg o0).run g = (a, [])) (hb : (readScalar32P cfg o1).run g = (b, [])) :
    (ExceptT.run (Glue.Salu.run cfg sCmpLtU32Sopc [o0, o1])).run g =
      .ok { writes := writeSccW (decide (a < b)) } := by
  rw [sCmpU32_run _ .less ⟨rfl, rfl, rfl, rfl, rfl⟩ cmp_lt_frame o0 o1 g ha hb, scc_lt]

/-! ## `s_waitcnt vmcnt(0)` -/

/-- The `s_waitcnt` target of SIMM16 0xF70. -/
abbrev tgt : WaitTarget := waitcntTarget 3952

/-- VM_CNT 0, EXP_CNT 7, LGKM_CNT 15; the other thresholds at their defaults. -/
theorem tgt_eq : tgt = { vmcnt := 0, expcnt := 7, lgkmcnt := 15 } := by decide

/-- The counters of a dispatched wave satisfy it. -/
theorem tgt_sat_empty : tgt.satisfied {} = true := by decide

/-- The locked body's result: the error clear and the wait-target event. -/
def waitRes : Result := { writes := [.clearError], events := [.waitFor tgt] }

theorem wait_body (g : Loc → BitVec 64) :
    (ExceptT.run (Step.lockedBody cfg fWait iWait)).run g = .ok waitRes := by
  have hp : (preserveSccP true (dstOperandsMeta iWait)).run g = false := by rw [ds_wait]; rfl
  have hb : (ExceptT.run (sWaitcntSopp 3952)).run g =
      .ok { writes := [], events := [.waitFor tgt] } := rfl
  rw [Step.lockedBody, show fWait.isValu = false from rfl, show fWait.isSalu = true from rfl,
    cb_wait, lockedX_run _ _ _ _ _ _ (WaveSctrl.discard_salu cfg _ _) hp hb]
  rfl

/-- The state after a satisfied `s_waitcnt`: the pre-issue state with the target recorded, at the
next instruction. -/
def waitPost (s : WaveState cfg) : WaveState cfg :=
  { issuePre s with waitTarget := tgt, pc := s.pc + BitVec.ofNat 64 (4 * 1) }

theorem bodyPost_wait (s : WaveState cfg) (hsat : tgt.satisfied s.wait = true) :
    bodyPost s waitRes 1 = waitPost s := by
  have hsat' : tgt.satisfied (issuePre s).wait = true := hsat
  simp only [bodyPost, Step.afterBody, waitRes, applyEvents_cons, applyEvents_nil,
    raiseAluCauses_zero, applyWrites_cons, applyWrites_nil, applyWrite_clearError_issuePre,
    Event.apply, hsat', ↓reduceIte]
  rfl

theorem readCell_waitPost (s : WaveState cfg) {x : Cell} (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (waitPost s).readCell x = s.readCell x := by
  cases x <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

theorem issuable_waitPost (s : WaveState cfg) : Step.issuable (waitPost s) = Step.issuable s :=
  rfl

/-! ## The issues -/

/-- What the loop reads back of an issue from `s` to `t`: `Ready`, the active lanes and the EXEC
lanes kept, the wait counters kept, the PC at `pc`, and every cell outside `W` but the PC words
kept. -/
structure StepOk (s t : WaveState cfg) (W : Cell → Prop) (pc : BitVec 64) : Prop where
  ready : Ready t
  act : act t = act s
  wait : t.wait = s.wait
  pc : t.pc = pc
  keep : ∀ x, ¬ W x → x ≠ .pcLo → x ≠ .pcHi → t.readCell x = s.readCell x
  exec : t.execMask = s.execMask

theorem StepOk.trans {s t u : WaveState cfg} {W : Cell → Prop} {p p' : BitVec 64}
    (h₁ : StepOk s t W p) (h₂ : StepOk t u W p') : StepOk s u W p' :=
  ⟨h₂.ready, h₂.act.trans h₁.act, h₂.wait.trans h₁.wait, h₂.pc,
    fun x hx e1 e2 => (h₂.keep x hx e1 e2).trans (h₁.keep x hx e1 e2), h₂.exec.trans h₁.exec⟩

theorem StepOk.mono {s t : WaveState cfg} {W W' : Cell → Prop} {p : BitVec 64}
    (h : StepOk s t W p) (hW : ∀ x, W x → W' x) : StepOk s t W' p :=
  ⟨h.ready, h.act, h.wait, h.pc, fun x hx e1 e2 => h.keep x (fun h' => hx (hW x h')) e1 e2,
    h.exec⟩

theorem wait_issuePost (s : WaveState cfg) (ws : List Write) (n : Nat) :
    (issuePost s ws n).wait = s.wait :=
  (applyWrites_frame (issuePre s) ws).2.2.2.2.1

/-- `StepOk` of a data-cell issue. -/
theorem stepOk_post {s : WaveState cfg} {ws : List Write} (n : Nat) (h : DataW ws)
    (hr : Ready s) (W : Cell → Prop) (hW : ∀ x, ¬ W x → Loc.cell x ∉ writeSet ws) :
    StepOk s (issuePost s (.clearError :: ws) n) W (s.pc + BitVec.ofNat 64 (4 * n)) :=
  ⟨post_ready n h hr, act_post n h, wait_issuePost _ _ _, rfl,
    fun x hx h1 h2 => post_cell (hW x hx) h1 h2, post_execMask n h⟩

/-- The cells of VGPR `r`. -/
def VgprCells (r : Nat) (x : Cell) : Prop := ∃ l, x = .vgpr r l

theorem nw_vgprCells {r : Nat} (m : BitVec 64) (F : Nat → BitVec 32) (x : Cell)
    (hx : ¬ VgprCells r x) : Loc.cell x ∉ writeSet (vWrites r m F (List.range 64)) :=
  nw_vWrites m F _ fun l he => hx ⟨l, he⟩

theorem fetch_k (b : BitVec 64) (k : Nat) (hk : k < 16) :
    Wave.fetch b code (b + BitVec.ofNat 64 (4 * k)) = some (code.extract k code.size) :=
  fetch_at b code k hk code_size_lt

section Steps

variable {b : BitVec 64} {s : WaveState cfg}

/-! ### `b+0`: `v_lshlrev_b32_e32 v1, 2, v0` -/

/-- The state after `v_lshlrev_b32_e32 v1, 2, v0`. -/
abbrev shlPost (s : WaveState cfg) : WaveState cfg :=
  issuePost s (.clearError ::
    vWrites 1 (act s) (fun l => s.readCell (.vgpr 0 l) * 4) (List.range 64)) 1

theorem step_shl (hr : Ready s) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    (aluMachine cfg).step b code s = .next (shlPost s) :=
  step_binary hr (by rw [hpc]; exact fetch_k b 0 (by decide)) dec0 forms_568 rfl rfl _
    RjArith.Api.rj_arith_v_lshlrev_b32_w64 (vD 1) (vS0 130 .srcNolds) (vV1 0) cb_shl ds_shl vD1
    _ _ _ (lane_2 _) (vv1_v0.read hr.2) (shl2_lanes _)

theorem shl_ok (hr : Ready s) :
    StepOk s (shlPost s) (VgprCells 1) (s.pc + BitVec.ofNat 64 (4 * 1)) :=
  stepOk_post 1 (dataW_vWrites _ _ _ _) hr _ (nw_vgprCells _ _)

theorem shl_v1 (s : WaveState cfg) {l : Nat} (hl : l < 64) :
    (shlPost s).readCell (.vgpr 1 l) =
      if (act s).getLsbD l then s.readCell (.vgpr 0 l) * 4 else s.readCell (.vgpr 1 l) :=
  post_vgpr 1 _ _ 1 (by decide) hl

/-! ### `b+4`: `s_mov_b32 s6, 0` -/

/-- The state after `s_mov_b32 s6, 0`. -/
abbrev movPost (s : WaveState cfg) : WaveState cfg :=
  issuePost s (.clearError :: [.word (.sgpr 6) 0]) 1

theorem step_mov (hr : Ready s) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 1)) :
    (aluMachine cfg).step b code s = .next (movPost s) :=
  step_salu hr (by rw [hpc]; exact fetch_k b 1 (by decide)) dec1 LoopCount.forms_mov rfl rfl rfl
    nt_mov (by rw [cb_mov, sMovB32_spec _ _ _ (LoopCount.rd_c0 _), wr_s6])
    (by simp [failed, Write.word, Write.isError]) (dataW_sgpr 6 _)

theorem mov_ok (hr : Ready s) :
    StepOk s (movPost s) (· = .sgpr 6) (s.pc + BitVec.ofNat 64 (4 * 1)) :=
  stepOk_post 1 (dataW_sgpr 6 _) hr _ fun _ hx => nw_word _ hx

theorem mov_s6 (s : WaveState cfg) : (movPost s).readCell (.sgpr 6) = 0 :=
  sgpr_post s 6 (by decide) 0 1

/-! ### `b+24`: `s_waitcnt vmcnt(0)` -/

theorem step_wait (hr : Ready s) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 6))
    (hsat : tgt.satisfied s.wait = true) :
    (aluMachine cfg).step b code s = .next (waitPost s) := by
  rw [Wave.machine_step (by rw [hpc]; exact fetch_k b 6 (by decide))]
  have hb := wait_body (readLoc s)
  have hpost := bodyPost_wait s hsat
  have hskip : (s.mode.getLsbD Step.vskipBit && fWait.vskip) = false := by simp [hr.1]
  have hn : issueStep cfg Table.forms (code.extract 6 code.size) s = .next (waitPost s) := by
    rw [← hpost]
    exact issue_body dec6 forms_wait rfl rfl hskip hb rfl rfl
      (by rw [hpost, issuable_waitPost]; exact hr.3)
  have hk : ∀ u fx al, Step.issue cfg (code.extract 6 code.size) s Table.forms = .done u fx al →
      Step.clockReads fx.events = (0, 0) := by
    intro u fx al h
    rw [issue_eq_execute dec6 forms_wait rfl rfl hskip, Step.execute] at h
    have hrun : runBody (Step.lockedBody cfg fWait iWait) (issuePre s) =
        .ok (applyWrites (issuePre s) waitRes.writes, waitRes) := by
      simp only [runBody, readLoc_issuePre, hb]
    rw [hrun] at h
    obtain ⟨fx', h', hev'⟩ := withStatic_done_events h
    rw [hev', clockReads_staticUb, finish_clockReads h']
    rfl
  obtain ⟨fx, al, hi, -, -⟩ := issueStep_next hn
  have hm : RjIsa.Machine.isMemClass iWait.cls = false := rfl
  have hsl : (waitPost s).sleep = s.sleep := rfl
  have hcu : (waitPost s).cu = s.cu := rfl
  have hp : plainIssue cfg Table.forms (code.extract 6 code.size) s (waitPost s) = true := by
    unfold plainIssue
    rw [dec6, hi]
    simp [hm, hk _ _ _ hi, hsl, hcu]
  unfold aluStep
  rw [hn]
  simp [hp]

theorem wait_ok (hr : Ready s) :
    StepOk s (waitPost s) (fun _ => False) (s.pc + BitVec.ofNat 64 (4 * 1)) :=
  ⟨⟨hr.1, hr.2, by rw [issuable_waitPost]; exact hr.3⟩, rfl, rfl, rfl,
    fun _ _ h1 h2 => readCell_waitPost s h1 h2, rfl⟩

theorem run_waitPost (s : WaveState cfg) : (waitPost s).run = s.run := rfl

/-! ### `b+28`: `v_mad_u32_u24 v4, v2, s4, v3` -/

/-- The lane value of `v_mad_u32_u24 v4, v2, s4, v3`. -/
abbrev madVal (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  (s.readCell (.vgpr 2 l) &&& 0xffffff) * (s.readCell (.sgpr 4) &&& 0xffffff) +
    s.readCell (.vgpr 3 l)

/-- The state after `v_mad_u32_u24 v4, v2, s4, v3`. -/
abbrev madPost (s : WaveState cfg) : WaveState cfg :=
  issuePost s (.clearError :: vWrites 4 (act s) (madVal s) (List.range 64)) 2

theorem step_mad (hr : Ready s) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 7)) :
    (aluMachine cfg).step b code s = .next (madPost s) :=
  step_ternary hr (by rw [hpc]; exact fetch_k b 7 (by decide)) dec7 forms_857 rfl rfl _
    RjArith.Api.rj_arith_v_mad_u32_u24_w64 0 (vD 4) (m24 .srcNolit 258 .src0)
    (m24 .srcSimple 4 .src1) (v3 .srcSimple 259 .src2) cb_mad ds_mad vD4 _ _ _ _
    (m24_v2.read hr.2) (lane_s4 s) (v3_c_v3.read hr.2) (mad_lanes _ _ _)

theorem mad_ok (hr : Ready s) :
    StepOk s (madPost s) (VgprCells 4) (s.pc + BitVec.ofNat 64 (4 * 2)) :=
  stepOk_post 2 (dataW_vWrites _ _ _ _) hr _ (nw_vgprCells _ _)

theorem mad_v4 (s : WaveState cfg) {l : Nat} (hl : l < 64) :
    (madPost s).readCell (.vgpr 4 l) =
      if (act s).getLsbD l then madVal s l else s.readCell (.vgpr 4 l) :=
  post_vgpr 4 _ _ 2 (by decide) hl

/-! ### `b+44`: `v_add_u32_e32 v1, 0x100, v1` -/

/-- The state after `v_add_u32_e32 v1, 0x100, v1`. -/
abbrev addVPost (s : WaveState cfg) : WaveState cfg :=
  issuePost s (.clearError ::
    vWrites 1 (act s) (fun l => 0x100 + s.readCell (.vgpr 1 l)) (List.range 64)) 2

theorem step_addV (hr : Ready s) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 11)) :
    (aluMachine cfg).step b code s = .next (addVPost s) :=
  step_binary hr (by rw [hpc]; exact fetch_k b 11 (by decide)) dec11 LoopCount.forms_602 rfl rfl _
    RjArith.Api.rj_arith_v_add_nc_u32_w64 (vD 1) (vS0 256 .simm32) (vV1 1) cb_addV ds_addV vD1
    _ _ _ (lane_lit _) (vv1_v1.read hr.2) (add_lanes _ _)

theorem addV_ok (hr : Ready s) :
    StepOk s (addVPost s) (VgprCells 1) (s.pc + BitVec.ofNat 64 (4 * 2)) :=
  stepOk_post 2 (dataW_vWrites _ _ _ _) hr _ (nw_vgprCells _ _)

theorem addV_v1 (s : WaveState cfg) {l : Nat} (hl : l < 64) :
    (addVPost s).readCell (.vgpr 1 l) =
      if (act s).getLsbD l then 0x100 + s.readCell (.vgpr 1 l) else s.readCell (.vgpr 1 l) :=
  post_vgpr 1 _ _ 2 (by decide) hl

/-! ### `b+52`: `s_add_u32 s6, s6, 1` -/

/-- The state after `s_add_u32 s6, s6, 1`. -/
abbrev addSPost (s : WaveState cfg) : WaveState cfg :=
  issuePost s (.clearError :: ([.word (.sgpr 6) (s.readCell (.sgpr 6) + 1)] ++
    writeSccW (BitVec.uaddOverflow (s.readCell (.sgpr 6)) 1))) 1

theorem step_addS (hr : Ready s) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 13)) :
    (aluMachine cfg).step b code s = .next (addSPost s) :=
  step_salu hr (by rw [hpc]; exact fetch_k b 13 (by decide)) dec13 LoopCount.forms_addS rfl rfl
    rfl nt_addS
    (by rw [cb_addS, sAddU32Sop2_spec cfg _ _ _ _ (rd_sgprK s 6 (by simp)) (LoopCount.rd_c1 _)
          rfl prologue_zero, wr_s6]
        rfl)
    (by simp [failed, writeSccW, Write.word, Write.isError])
    (DataW.append (dataW_sgpr 6 _) (dataW_scc _))

theorem addS_ok (hr : Ready s) :
    StepOk s (addSPost s) (fun x => x = .sgpr 6 ∨ x = .status)
      (s.pc + BitVec.ofNat 64 (4 * 1)) :=
  stepOk_post 1 (DataW.append (dataW_sgpr 6 _) (dataW_scc _)) hr _ fun _ hx =>
    nw_append (nw_word _ fun h => hx (.inl h)) (nw_scc _ fun h => hx (.inr h))

theorem addS_s6 (s : WaveState cfg) : (addSPost s).readCell (.sgpr 6) = s.readCell (.sgpr 6) + 1 :=
  sgpr_post_scc s 6 (by decide) _ _ 1

theorem addS_scc (s : WaveState cfg) :
    (addSPost s).readScc = BitVec.uaddOverflow (s.readCell (.sgpr 6)) 1 :=
  post_scc _ _ 1

/-! ### `b+56`: `s_cmp_lt_u32 s6, s5` -/

/-- The state after `s_cmp_lt_u32 s6, s5`. -/
abbrev cmpPost (s : WaveState cfg) : WaveState cfg :=
  issuePost s (.clearError :: writeSccW (decide (s.readCell (.sgpr 6) < s.readCell (.sgpr 5)))) 1

theorem step_cmp (hr : Ready s) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 14)) :
    (aluMachine cfg).step b code s = .next (cmpPost s) :=
  step_salu hr (by rw [hpc]; exact fetch_k b 14 (by decide)) dec14 forms_cmpLt rfl rfl rfl nt_cmp
    (by rw [cb_cmp]
        exact sCmpLtU32_spec _ _ _ (rd_sgprK s 6 (by simp)) (rd_sgprK s 5 (by simp)))
    (by simp [failed, writeSccW, Write.isError]) (dataW_scc _)

theorem cmp_ok (hr : Ready s) :
    StepOk s (cmpPost s) (· = .status) (s.pc + BitVec.ofNat 64 (4 * 1)) :=
  stepOk_post 1 (dataW_scc _) hr _ fun _ hx => nw_scc _ hx

theorem cmp_scc (s : WaveState cfg) :
    (cmpPost s).readScc = decide (s.readCell (.sgpr 6) < s.readCell (.sgpr 5)) :=
  scc_post s _ 1

/-! ### `b+60`: `s_cbranch_scc1 loop` -/

theorem step_br (hr : Ready s) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 15)) :
    (aluMachine cfg).step b code s = .next (branchPost s s.readScc 0xFFF2 1) := by
  have hd := dec15
  rw [Wave.machine_step (by rw [hpc]; exact fetch_k b 15 (by decide))]
  have hp : (preserveSccP true (dstOperandsMeta iBr)).run (readLoc s) = false := by
    rw [ds_br]; rfl
  have hn := issue_scc1 (c := cfg) hd rfl hp hr.3
  rw [simm_br] at hn
  have hb : (ExceptT.run (Step.lockedBody cfg LoopCount.fBr iBr)).run (readLoc s) =
      .ok { writes := branchWrites s.readScc s.pc 0xFFF2 iBr.size } := by
    rw [Step.lockedBody, LoopCount.fBr_isValu, LoopCount.fBr_isSalu, cb_br,
      lockedX_run _ _ _ _ _ _ (WaveSctrl.discard_salu cfg _ _) hp (condBranch_run sccP _ _ _),
      pcP_run, sccP_run, simm_br]
    rfl
  exact aluStep_of_issueStep hd rfl LoopCount.forms_br rfl rfl (by simp [hr.1]) hb rfl hn rfl rfl

/-- The branch target: `b + 60 + 4 - 56 = b + 8`. -/
theorem target_br (b : BitVec 64) :
    branchTarget (b + BitVec.ofNat 64 (4 * 15)) 0xFFF2 = b + BitVec.ofNat 64 (4 * 2) := by
  have h : (BitVec.ofNat 16 0xFFF2).signExtend 64 * 4 = 0xFFFFFFFFFFFFFFC8#64 := by decide
  simp only [branchTarget, h]
  bv_omega

theorem br_ok (hr : Ready s) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 15)) :
    StepOk s (branchPost s s.readScc 0xFFF2 1) (fun _ => False)
      (if s.readScc then b + BitVec.ofNat 64 (4 * 2) else b + BitVec.ofNat 64 (4 * 16)) := by
  refine ⟨LoopCount.ready_branchPost hr _ _ _, rfl, rfl, ?_,
    fun _ _ h1 h2 => readCell_branchPost s _ _ _ h1 h2, rfl⟩
  rw [branchPost_pc, hpc, target_br, pc_add]

end Steps

end RjIsa.Logic.Examples.V5.Saxpy
