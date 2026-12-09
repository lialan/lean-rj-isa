-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.Run
import RjIsa.Logic.WaveSctrl
import RjIsa.Verify.V5Loop
import RjIsa.Verify.ExecSctrl

/-!
# The O2 region `loop_count`: total correctness of a counted loop

The loop of the O2 region corpus `loop_count` (`tools/region/regions.py`,
`inventory/isa/cdna4/o2_regions.json`), gfx950 encodings as the corpus assembles them:

    b+0:   s_mov_b32 s3, 0              ; class 0
    loop:
    b+4:   v_add_u32_e32 v1, v1, v2     ; class 602
    b+8:   s_add_u32 s3, s3, s2         ; class 127
    b+12:  s_sub_u32 s4, s4, 1          ; class 128
    b+16:  s_cmp_lg_u32 s4, 0           ; class 61
    b+20:  s_cbranch_scc1 loop          ; class 79, SIMM16 = -5
    b+24:  (exit; the corpus has s_endpgm here)

The region is the six words at any base `b` (`V5.region`, precondition `Ready`), run on the
production issue step restricted to plain ALU issues (`WaveAlu.aluMachine`); the branch is a
plain issue (`WaveAlu.aluStep_of_issueStep`).

`loop_spec`: from every `Ready` state `s₀` the region reaches its exit with (`Post`)

* `s3 = s2 * s4` and `s4 = 0`, SCC clear (all words of `s₀`, arithmetic modulo `2^32`);
* `v1 = v1 + s4 * v2` on the lanes of `EXEC & vgpr_write_mask`, `v1` unchanged on the others;
* every other cell but STATUS and the PC unchanged (`Kept`), `EXEC & vgpr_write_mask` unchanged,
  and the wave `Ready`.

The trip count is `s4` when `s4 ≠ 0` and `2^32` when `s4 = 0` (`s_sub_u32` wraps first); in both
cases it is `s4` modulo `2^32` (`trip`). The proof is the loop rule `total_loop` at the head
`b + 4`: the invariant `Inv s₀ k` (after `k` iterations, `s3 = s2 * k`, `s4 = s4₀ - k`,
`v1 = v1₀ + k * v2`, the rest kept) and the measure `(s4 - 1).toNat`, which one iteration
(five steps) decreases by one while it returns to the head, and which is 0 in the iteration that
leaves. It covers every trip count, not a fuel-bounded unrolling.

`RjIsa.Logic.Examples.Machine.LoopCount` lifts `loop_spec` to the wave machine with the memory
system.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5.LoopCount

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5
open RjIsa.Logic.WaveAlu RjIsa.Logic.WaveSctrl RjIsa.Logic.Examples.V5
open RjIsa.Glue.Sctrl RjIsa.Exec.Hand.Cdna4.Sctrl

/-- The loop's six words. -/
def code : Array (BitVec 32) :=
  #[0xbe830080#32, 0x68020501#32, 0x80030203#32, 0x80848104#32, 0xbf078004#32, 0xbf85fffb#32]

/-! ## The instructions -/

/-- `s_mov_b32 s3, 0`. -/
def iMovS3 : Decode.DecodedInst := { cls := 0, words := #[0xbe830080#32] }
/-- `v_add_u32_e32 v1, v1, v2`. -/
def iAddV : Decode.DecodedInst := { cls := 602, words := #[0x68020501#32] }
/-- `s_add_u32 s3, s3, s2`. -/
def iAddS : Decode.DecodedInst := { cls := 127, words := #[0x80030203#32] }
/-- `s_sub_u32 s4, s4, 1`. -/
def iSubS4 : Decode.DecodedInst := { cls := 128, words := #[0x80848104#32] }
/-- `s_cmp_lg_u32 s4, 0`. -/
def iCmpS4 : Decode.DecodedInst := { cls := 61, words := #[0xbf078004#32] }
/-- `s_cbranch_scc1 loop`. -/
def iBr : Decode.DecodedInst := { cls := 79, words := #[0xbf85fffb#32] }

theorem dec0 : Decode.decodeWindow (code.extract 0 code.size) = .ok (iMovS3, 1) := by rfl
theorem dec1 : Decode.decodeWindow (code.extract 1 code.size) = .ok (iAddV, 1) := by rfl
theorem dec2 : Decode.decodeWindow (code.extract 2 code.size) = .ok (iAddS, 1) := by rfl
theorem dec3 : Decode.decodeWindow (code.extract 3 code.size) = .ok (iSubS4, 1) := by rfl
theorem dec4 : Decode.decodeWindow (code.extract 4 code.size) = .ok (iCmpS4, 1) := by rfl
theorem dec5 : Decode.decodeWindow (code.extract 5 code.size) = .ok (iBr, 1) := by rfl

open Gen.Cdna4.Salu in
/-- `s_mov_b32`. -/
abbrev fMov : Cdna4.Form := salu 0 "s_mov_b32" sMovB32Sop1 [.src 0, .dst 0]
open Gen.Cdna4.Salu in
/-- `s_sub_u32`. -/
abbrev fSub : Cdna4.Form := salu 128 "s_sub_u32" sSubU32Sop2 [.src 0, .src 1, .dst 0]
/-- `s_cbranch_scc1`. -/
abbrev fBr : Cdna4.Form := Families.Sctrl.sopp "s_cbranch_scc1" sCbranchScc1Sopp

theorem fBr_isValu : fBr.isValu = false := rfl
theorem fBr_isSalu : fBr.isSalu = true := rfl

theorem forms_mov : Table.forms 0 = some fMov := Salu.forms_of_salu (by rfl)
theorem forms_sub : Table.forms 128 = some fSub := Salu.forms_of_salu (by rfl)
theorem forms_addS : Table.forms 127 = some Pilot.fAdd := Table.forms_of_pilot rfl
open Gen.Cdna4.VintAlu in
theorem forms_602 : Table.forms 602 = some (vint 602 c602) := forms_vint (by decide) rfl
theorem forms_br : Table.forms 79 = some fBr := Sctrl.forms_of_sctrl rfl

open Gen.Cdna4.Salu in
theorem cb_mov : fMov.callback cfg iMovS3 = Glue.Salu.run cfg sMovB32Sop1 [sS 128, sD 3] := by
  rfl
open Gen.Cdna4.Salu in
theorem cb_sub : fSub.callback cfg iSubS4 =
    Glue.Salu.run cfg sSubU32Sop2 [sS 4, sS 129, sD 4] := by rfl
theorem cb_addS :
    Pilot.fAdd.callback cfg iAddS = Hand.Cdna4.sAddU32Sop2 cfg (sS 3) (sS 2) (sD 3) := by
  rfl
open Gen.Cdna4.VintAlu in
theorem cb_addV : (vint 602 c602).callback cfg iAddV =
    Glue.executeBinary32 cfg "rj_arith_v_add_nc_u32_w64" RjArith.Api.rj_arith_v_add_nc_u32_w64
      cfg.arithmeticFlags 0 (vD 1) (vS0 257) (vV1 2) := by rfl
open Gen.Cdna4.Salu in
theorem cb_cmp : fCmpLg.callback cfg iCmpS4 = Glue.Salu.run cfg sCmpLgU32Sopc [sS 4, sS 128] := by
  rfl
theorem cb_br : fBr.callback cfg iBr = condBranch sccP (Cdna4.fieldOf iBr "simm16") iBr.size := by
  rfl

theorem ds_addV : dstOperandsMeta iAddV = [vD 1] := by rfl
theorem ds_br : dstOperandsMeta iBr = [] := by rfl
theorem simm_br : Cdna4.fieldOf iBr "simm16" = 0xFFFB := by rfl

theorem nt_mov : NoTtmp iMovS3 := by rfl
theorem nt_addS : NoTtmp iAddS := by rfl
theorem nt_sub : NoTtmp iSubS4 := by rfl
theorem nt_cmp : NoTtmp iCmpS4 := by rfl

theorem rd_s4 (s : WaveState cfg) :
    (readScalar32P cfg (sS 4)).run (readLoc s) = (s.readCell (.sgpr 4), []) := by
  have h : (readScalar32P cfg (sS 4)).run (readLoc s) =
      ((readLoc s (.cell (.sgpr 4))).setWidth 32, []) := rfl
  rw [h, readLoc_cell, setWidth_64_32]

theorem rd_c0 (g : Loc → BitVec 64) : (readScalar32P cfg (sS 128)).run g = (0, []) := by rfl
theorem rd_c1 (g : Loc → BitVec 64) : (readScalar32P cfg (sS 129)).run g = (1, []) := by rfl

theorem wr_s4 (g : Loc → BitVec 64) (v : BitVec 32) :
    (writeScalar32P cfg (sD 4) v).run g = [.word (.sgpr 4) v] := by rfl

section Steps

variable {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}

theorem step_mov (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iMovS3, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError :: [.word (.sgpr 3) 0]) 1) :=
  step_salu hr hfetch hd forms_mov rfl rfl rfl nt_mov
    (by rw [cb_mov, sMovB32_spec _ _ _ (rd_c0 _), wr_sgpr _ 3 (by decide)])
    (by simp [failed, Write.word, Write.isError]) (dataW_sgpr 3 _)

theorem step_addV (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iAddV, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 1 (act s) (fun l => s.readCell (.vgpr 1 l) + s.readCell (.vgpr 2 l))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd forms_602 rfl rfl _ RjArith.Api.rj_arith_v_add_nc_u32_w64 (vD 1)
    (vS0 257) (vV1 2) cb_addV ds_addV vD1 _ _ _ (vs0_v1.read hr.2) (vv1_v2.read hr.2)
    (add_lanes _ _)

theorem step_addS (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iAddS, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      ([.word (.sgpr 3) (s.readCell (.sgpr 3) + s.readCell (.sgpr 2))] ++
        writeSccW (BitVec.uaddOverflow (s.readCell (.sgpr 3)) (s.readCell (.sgpr 2))))) 1) :=
  step_salu hr hfetch hd forms_addS rfl rfl rfl nt_addS
    (by rw [cb_addS, sAddU32Sop2_spec cfg _ _ _ _ (rd_sgpr s 3 (by decide))
          (rd_sgpr s 2 (by decide)) rfl prologue_zero, wr_sgpr _ 3 (by decide)]
        rfl)
    (by simp [failed, writeSccW, Write.word, Write.isError])
    (DataW.append (dataW_sgpr 3 _) (dataW_scc _))

theorem step_sub (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iSubS4, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      ([.word (.sgpr 4) (s.readCell (.sgpr 4) - 1)] ++
        writeSccW ((RjArith.Scalar.subCoU32 (s.readCell (.sgpr 4)) 1).2 != 0#32))) 1) :=
  step_salu hr hfetch hd forms_sub rfl rfl rfl nt_sub
    (by rw [cb_sub, sSubU32_spec _ _ _ _ (rd_s4 s) (rd_c1 _), wr_s4])
    (by simp [failed, writeSccW, Write.word, Write.isError])
    (DataW.append (dataW_sgpr 4 _) (dataW_scc _))

theorem step_cmp (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCmpS4, 1)) :
    (aluMachine cfg).step b code s =
      .next (issuePost s (.clearError :: writeSccW (s.readCell (.sgpr 4) != 0)) 1) :=
  step_salu hr hfetch hd forms_cmpLg rfl rfl rfl nt_cmp
    (by rw [cb_cmp]; exact sCmpLgU32_spec _ _ _ (rd_s4 s) (b := 0) rfl)
    (by simp [failed, writeSccW, Write.isError]) (dataW_scc _)

/-- `s_cbranch_scc1 loop`: a plain issue (no memory class, no events, sleep and CU view kept),
taken iff SCC is set. -/
theorem step_br (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iBr, 1)) :
    (aluMachine cfg).step b code s = .next (branchPost s s.readScc 0xFFFB 1) := by
  rw [Wave.machine_step hfetch]
  have hp : (preserveSccP true (dstOperandsMeta iBr)).run (readLoc s) = false := by
    rw [ds_br]; rfl
  have hn := issue_scc1 (c := cfg) hd rfl hp hr.3
  rw [simm_br] at hn
  have hb : (ExceptT.run (Step.lockedBody cfg fBr iBr)).run (readLoc s) =
      .ok { writes := branchWrites s.readScc s.pc 0xFFFB iBr.size } := by
    rw [Step.lockedBody, fBr_isValu, fBr_isSalu, cb_br,
      lockedX_run _ _ _ _ _ _ (WaveSctrl.discard_salu cfg _ _) hp (condBranch_run sccP _ _ _),
      pcP_run, sccP_run, simm_br]
    rfl
  exact aluStep_of_issueStep hd rfl forms_br rfl rfl (by simp [hr.1]) hb rfl hn rfl rfl

end Steps

/-! ## Branch, head and exit -/

theorem target_br (b : BitVec 64) :
    branchTarget (b + BitVec.ofNat 64 (4 * 5)) 0xFFFB = b + BitVec.ofNat 64 (4 * 1) := by
  have h : (BitVec.ofNat 16 0xFFFB).signExtend 64 * 4 = 0xFFFFFFFFFFFFFFEC#64 := by decide
  simp only [branchTarget, h]
  bv_omega

theorem ready_branchPost {s : WaveState cfg} (h : Ready s) (c : Bool) (simm16 n : Nat) :
    Ready (branchPost s c simm16 n) :=
  ⟨h.1, h.2, by rw [issuable_branchPost]; exact h.3⟩

theorem act_branchPost (s : WaveState cfg) (c : Bool) (simm16 n : Nat) :
    act (branchPost s c simm16 n) = act s := rfl

theorem code_size : code.size < 2 ^ 32 := by decide

/-- The loop head `b + 4`. -/
def head (b : BitVec 64) (s : WaveState cfg) : Bool := decide (s.pc = b + BitVec.ofNat 64 (4 * 1))

theorem head_at {b : BitVec 64} {s : WaveState cfg} (k : Nat)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) (hk : k ≤ code.size) :
    head b s = decide (k = 1) := by
  unfold head
  rw [hpc]
  simp only [BitVec.add_right_inj]
  have hs : code.size = 6 := rfl
  congr 1
  apply propext
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  · rintro rfl; rfl

/-- Neither the loop exit nor the head: words 2 to 5. -/
theorem mid_at {b : BitVec 64} {s : WaveState cfg} (k : Nat)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) (h2 : 2 ≤ k) (h5 : k ≤ 5) :
    ((region b code).exitTest (aluMachine cfg) s || head b s) = false := by
  have hs : code.size = 6 := rfl
  rw [exitTest_at b code k hpc (by omega) code_size, head_at k hpc (by omega)]
  simp only [hs, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

/-! ## Arithmetic -/

theorem ofNat_succ (k : Nat) : BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k + 1 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : BitVec 32).toNat = 1 := rfl
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, h1, Nat.reducePow]
  omega

/-- The trip count is `s4` modulo `2^32`. -/
theorem trip (x : BitVec 32) : BitVec.ofNat 32 ((x - 1).toNat + 1) = x := by
  rw [ofNat_succ, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_add_cancel]

/-- The measure after `k` iterations. -/
theorem meas_at {x : BitVec 32} {k : Nat} (hk : k ≤ (x - 1).toNat) :
    (x - BitVec.ofNat 32 k - 1).toNat = (x - 1).toNat - k := by
  have h1 : (x - 1).toNat < 4294967296 := (x - 1).isLt
  have e : x - BitVec.ofNat 32 k - 1 = x - 1 - BitVec.ofNat 32 k := by
    rw [BitVec.sub_sub, BitVec.sub_sub, BitVec.add_comm]
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [Nat.reducePow]
  omega

theorem s4_succ (x : BitVec 32) (k : Nat) :
    x - BitVec.ofNat 32 k - 1 = x - BitVec.ofNat 32 (k + 1) := by
  rw [ofNat_succ, BitVec.sub_sub]

theorem s3_succ (a : BitVec 32) (k : Nat) :
    a * BitVec.ofNat 32 k + a = a * BitVec.ofNat 32 (k + 1) := by
  have h1 : a * (1 : BitVec 32) = a := BitVec.mul_one a
  rw [ofNat_succ, BitVec.mul_add, h1]

theorem v1_succ (v u : BitVec 32) (k : Nat) :
    v + BitVec.ofNat 32 k * u + u = v + BitVec.ofNat 32 (k + 1) * u := by
  have h1 : (1 : BitVec 32) * u = u := BitVec.one_mul u
  rw [ofNat_succ, BitVec.add_mul, h1, BitVec.add_assoc]

/-! ## Specification and invariant -/

/-- The cells the loop does not write: all but `s3`, `s4`, `v1`, STATUS and the PC. -/
abbrev Kept (x : Cell) : Prop :=
  x ≠ .sgpr 3 ∧ x ≠ .sgpr 4 ∧ (∀ l, x ≠ .vgpr 1 l) ∧ x ≠ .status ∧ x ≠ .pcLo ∧ x ≠ .pcHi

/-- `v1` lane `l` after `v1 += k * v2` on the lanes of `act s₀`. -/
def v1At (s₀ : WaveState cfg) (k : BitVec 32) (l : Nat) : BitVec 32 :=
  if (act s₀).getLsbD l then s₀.readCell (.vgpr 1 l) + k * s₀.readCell (.vgpr 2 l)
  else s₀.readCell (.vgpr 1 l)

/-- The loop's post-condition, from the entry state `s₀`. -/
structure Post (s₀ t : WaveState cfg) : Prop where
  ready : Ready t
  act : act t = act s₀
  s3 : t.readCell (.sgpr 3) = s₀.readCell (.sgpr 2) * s₀.readCell (.sgpr 4)
  s4 : t.readCell (.sgpr 4) = 0
  scc : t.readScc = false
  v1 : ∀ l < 64, t.readCell (.vgpr 1 l) = v1At s₀ (s₀.readCell (.sgpr 4)) l
  kept : ∀ x, Kept x → t.readCell x = s₀.readCell x

/-- The loop invariant at the head after `k` iterations, from the entry state `s₀`. -/
structure Inv (s₀ : WaveState cfg) (k : Nat) (s : WaveState cfg) : Prop where
  ready : Ready s
  le : k ≤ (s₀.readCell (.sgpr 4) - 1).toNat
  act : act s = act s₀
  s3 : s.readCell (.sgpr 3) = s₀.readCell (.sgpr 2) * BitVec.ofNat 32 k
  s4 : s.readCell (.sgpr 4) = s₀.readCell (.sgpr 4) - BitVec.ofNat 32 k
  v1 : ∀ l < 64, s.readCell (.vgpr 1 l) = v1At s₀ (BitVec.ofNat 32 k) l
  kept : ∀ x, Kept x → s.readCell x = s₀.readCell x

/-- The measure: `s4 - 1` (the iterations left after this one). -/
def meas (s : WaveState cfg) : Nat := (s.readCell (.sgpr 4) - 1).toNat

/-! ## One iteration -/

theorem kept_vgpr2 (l : Nat) : Kept (.vgpr 2 l) := by
  refine ⟨by simp, by simp, fun l' => by simp, by simp, by simp, by simp⟩

theorem kept_sgpr2 : Kept (.sgpr 2) := by
  refine ⟨by simp, by simp, fun l' => by simp, by simp, by simp, by simp⟩

/-- One iteration from the head: five steps, back to the head with `k + 1` iterations done and a
smaller measure, or out of the loop in `Post`. -/
theorem loop_body (b : BitVec 64) (s₀ : WaveState cfg) (m : Nat) :
    TotalPlus ((region b code).sys (aluMachine cfg))
      (fun s => (region b code).exitTest (aluMachine cfg) s || head b s)
      (fun s => (∃ k, Inv s₀ k s) ∧ head b s = true ∧
        (region b code).exitTest (aluMachine cfg) s = false ∧ meas s = m)
      (fun t => ((∃ k, Inv s₀ k t) ∧ head b t = true ∧
          (region b code).exitTest (aluMachine cfg) t = false ∧ meas t < m) ∨
        ((region b code).exitTest (aluMachine cfg) t = true ∧ Post s₀ t)) := by
  rintro s ⟨⟨k, hI⟩, hh, -, hm⟩
  have hpc : s.pc = b + BitVec.ofNat 64 (4 * 1) := by simpa [head] using hh
  -- v_add_u32_e32 v1, v1, v2
  have h1 := step_addV (code := code) hI.ready
    (by rw [hpc]; exact fetch_at b code 1 (by decide) code_size) dec1
  have dw1 := dataW_vWrites 1 (act s) (fun l => s.readCell (.vgpr 1 l) + s.readCell (.vgpr 2 l))
    (List.range 64)
  have p1 := post_pc b (.clearError :: vWrites 1 (act s)
    (fun l => s.readCell (.vgpr 1 l) + s.readCell (.vgpr 2 l)) (List.range 64)) 1 hpc
  have r1 := post_ready 1 dw1 hI.ready
  have a1 := act_post (s := s) 1 dw1
  have v1 : ∀ l < 64, (issuePost s (.clearError :: vWrites 1 (act s)
      (fun l => s.readCell (.vgpr 1 l) + s.readCell (.vgpr 2 l)) (List.range 64)) 1).readCell
      (.vgpr 1 l) = if (act s).getLsbD l then s.readCell (.vgpr 1 l) + s.readCell (.vgpr 2 l)
        else s.readCell (.vgpr 1 l) :=
    fun l hl => post_vgpr 1 _ _ 1 (by decide) hl
  have k1 : ∀ x, (∀ l, x ≠ .vgpr 1 l) → x ≠ .pcLo → x ≠ .pcHi →
      (issuePost s (.clearError :: vWrites 1 (act s)
        (fun l => s.readCell (.vgpr 1 l) + s.readCell (.vgpr 2 l)) (List.range 64)) 1).readCell x =
        s.readCell x := fun x hx h1 h2 => post_vgpr_other hx h1 h2
  generalize issuePost s (.clearError :: vWrites 1 (act s)
    (fun l => s.readCell (.vgpr 1 l) + s.readCell (.vgpr 2 l)) (List.range 64)) 1 = t₁
    at h1 p1 r1 a1 v1 k1
  -- s_add_u32 s3, s3, s2
  have h2 := step_addS (code := code) r1
    (by rw [p1]; exact fetch_at b code 2 (by decide) code_size) dec2
  have dw2 := DataW.append (dataW_sgpr 3 (t₁.readCell (.sgpr 3) + t₁.readCell (.sgpr 2)))
    (dataW_scc (BitVec.uaddOverflow (t₁.readCell (.sgpr 3)) (t₁.readCell (.sgpr 2))))
  have p2 := post_pc b (.clearError :: ([.word (.sgpr 3)
    (t₁.readCell (.sgpr 3) + t₁.readCell (.sgpr 2))] ++
      writeSccW (BitVec.uaddOverflow (t₁.readCell (.sgpr 3)) (t₁.readCell (.sgpr 2))))) 1 p1
  have r2 := post_ready 1 dw2 r1
  have a2 := act_post (s := t₁) 1 dw2
  have s32 := sgpr_post_scc t₁ 3 (by decide) (t₁.readCell (.sgpr 3) + t₁.readCell (.sgpr 2))
    (BitVec.uaddOverflow (t₁.readCell (.sgpr 3)) (t₁.readCell (.sgpr 2))) 1
  have k2 : ∀ x, x ≠ .sgpr 3 → x ≠ .status → x ≠ .pcLo → x ≠ .pcHi →
      (issuePost t₁ (.clearError :: ([.word (.sgpr 3)
        (t₁.readCell (.sgpr 3) + t₁.readCell (.sgpr 2))] ++
          writeSccW (BitVec.uaddOverflow (t₁.readCell (.sgpr 3))
            (t₁.readCell (.sgpr 2))))) 1).readCell x = t₁.readCell x :=
    fun x hx hs h1 h2 => post_cell (nw_append (nw_word _ hx) (nw_scc _ hs)) h1 h2
  generalize issuePost t₁ (.clearError :: ([.word (.sgpr 3)
    (t₁.readCell (.sgpr 3) + t₁.readCell (.sgpr 2))] ++
      writeSccW (BitVec.uaddOverflow (t₁.readCell (.sgpr 3)) (t₁.readCell (.sgpr 2))))) 1 = t₂
    at h2 p2 r2 a2 s32 k2
  -- s_sub_u32 s4, s4, 1
  have h3 := step_sub (code := code) r2
    (by rw [p2]; exact fetch_at b code 3 (by decide) code_size) dec3
  have dw3 := DataW.append (dataW_sgpr 4 (t₂.readCell (.sgpr 4) - 1))
    (dataW_scc ((RjArith.Scalar.subCoU32 (t₂.readCell (.sgpr 4)) 1).2 != 0#32))
  have p3 := post_pc b (.clearError :: ([.word (.sgpr 4) (t₂.readCell (.sgpr 4) - 1)] ++
    writeSccW ((RjArith.Scalar.subCoU32 (t₂.readCell (.sgpr 4)) 1).2 != 0#32))) 1 p2
  have r3 := post_ready 1 dw3 r2
  have a3 := act_post (s := t₂) 1 dw3
  have s43 := sgpr_post_scc t₂ 4 (by decide) (t₂.readCell (.sgpr 4) - 1)
    ((RjArith.Scalar.subCoU32 (t₂.readCell (.sgpr 4)) 1).2 != 0#32) 1
  have k3 : ∀ x, x ≠ .sgpr 4 → x ≠ .status → x ≠ .pcLo → x ≠ .pcHi →
      (issuePost t₂ (.clearError :: ([.word (.sgpr 4) (t₂.readCell (.sgpr 4) - 1)] ++
        writeSccW ((RjArith.Scalar.subCoU32 (t₂.readCell (.sgpr 4)) 1).2 != 0#32))) 1).readCell
        x = t₂.readCell x :=
    fun x hx hs h1 h2 => post_cell (nw_append (nw_word _ hx) (nw_scc _ hs)) h1 h2
  generalize issuePost t₂ (.clearError :: ([.word (.sgpr 4) (t₂.readCell (.sgpr 4) - 1)] ++
    writeSccW ((RjArith.Scalar.subCoU32 (t₂.readCell (.sgpr 4)) 1).2 != 0#32))) 1 = t₃
    at h3 p3 r3 a3 s43 k3
  -- s_cmp_lg_u32 s4, 0
  have h4 := step_cmp (code := code) r3
    (by rw [p3]; exact fetch_at b code 4 (by decide) code_size) dec4
  have p4 := post_pc b (.clearError :: writeSccW (t₃.readCell (.sgpr 4) != 0)) 1 p3
  have r4 := post_ready 1 (dataW_scc (t₃.readCell (.sgpr 4) != 0)) r3
  have a4 := act_post (s := t₃) 1 (dataW_scc (t₃.readCell (.sgpr 4) != 0))
  have c4 := scc_post t₃ (t₃.readCell (.sgpr 4) != 0) 1
  have k4 : ∀ x, x ≠ .status → x ≠ .pcLo → x ≠ .pcHi →
      (issuePost t₃ (.clearError :: writeSccW (t₃.readCell (.sgpr 4) != 0)) 1).readCell x =
        t₃.readCell x := fun x hs h1 h2 => post_cell (nw_scc _ hs) h1 h2
  generalize issuePost t₃ (.clearError :: writeSccW (t₃.readCell (.sgpr 4) != 0)) 1 = t₄
    at h4 p4 r4 a4 c4 k4
  -- s_cbranch_scc1 loop
  have h5 := step_br (code := code) r4
    (by rw [p4]; exact fetch_at b code 5 (by decide) code_size) dec5
  -- the values after the iteration
  have hx : (s₀.readCell (.sgpr 4) - 1).toNat = (s₀.readCell (.sgpr 4) - 1).toNat := rfl
  have e4 : t₃.readCell (.sgpr 4) = s₀.readCell (.sgpr 4) - BitVec.ofNat 32 k - 1 := by
    rw [s43, k2 (.sgpr 4) (by simp) (by simp) (by simp) (by simp),
      k1 (.sgpr 4) (fun _ => by simp) (by simp) (by simp), hI.s4]
  have e3 : t₄.readCell (.sgpr 3) = s₀.readCell (.sgpr 2) * BitVec.ofNat 32 (k + 1) := by
    rw [k4 (.sgpr 3) (by simp) (by simp) (by simp),
      k3 (.sgpr 3) (by simp) (by simp) (by simp) (by simp), s32,
      k1 (.sgpr 3) (fun _ => by simp) (by simp) (by simp),
      k1 (.sgpr 2) (fun _ => by simp) (by simp) (by simp),
      hI.s3, hI.kept _ kept_sgpr2, s3_succ]
  have ev : ∀ l < 64, t₄.readCell (.vgpr 1 l) = v1At s₀ (BitVec.ofNat 32 (k + 1)) l := by
    intro l hl
    rw [k4 (.vgpr 1 l) (by simp) (by simp) (by simp),
      k3 (.vgpr 1 l) (by simp) (by simp) (by simp) (by simp),
      k2 (.vgpr 1 l) (by simp) (by simp) (by simp) (by simp), v1 l hl, hI.v1 l hl,
      hI.kept _ (kept_vgpr2 l), hI.act]
    unfold v1At
    cases (act s₀).getLsbD l
    · rfl
    · simp only [↓reduceIte]
      exact v1_succ _ _ _
  have ek : ∀ x, Kept x → t₄.readCell x = s₀.readCell x := by
    intro x hk
    obtain ⟨n3, n4, n1, ns, nl, nh⟩ := hk
    rw [k4 _ ns nl nh, k3 _ n4 ns nl nh, k2 _ n3 ns nl nh, k1 _ n1 nl nh]
    exact hI.kept x ⟨n3, n4, n1, ns, nl, nh⟩
  have ea : act t₄ = act s₀ := by rw [a4, a3, a2, a1, hI.act]
  have hle := hI.le
  have hmk : m = (s₀.readCell (.sgpr 4) - 1).toNat - k := by
    rw [← hm, meas, hI.s4, meas_at hle]
  refine totalPlus_step (P := (· = s)) (R := (· = t₁)) (fun _ h => by subst h; exact ⟨t₁, h1, rfl⟩)
    (total_step (R := (· = t₂)) (fun _ h => by subst h; exact ⟨mid_at 2 p1 (by decide) (by decide),
      t₂, h2, rfl⟩)
    (total_step (R := (· = t₃)) (fun _ h => by subst h; exact ⟨mid_at 3 p2 (by decide) (by decide),
      t₃, h3, rfl⟩)
    (total_step (R := (· = t₄)) (fun _ h => by subst h; exact ⟨mid_at 4 p3 (by decide) (by decide),
      t₄, h4, rfl⟩)
    (total_step (R := (· = branchPost t₄ t₄.readScc 0xFFFB 1))
      (fun _ h => by subst h; exact ⟨mid_at 5 p4 (by decide) (by decide), _, h5, rfl⟩)
    (total_exit fun _ h => ?_))))) s rfl
  subst h
  have r5 := ready_branchPost r4 t₄.readScc 0xFFFB 1
  have k5 : ∀ x, x ≠ .pcLo → x ≠ .pcHi →
      (branchPost t₄ t₄.readScc 0xFFFB 1).readCell x = t₄.readCell x :=
    fun x h1 h2 => readCell_branchPost _ _ _ _ h1 h2
  by_cases hlt : k < (s₀.readCell (.sgpr 4) - 1).toNat
  · -- another iteration: SCC set, back to the head
    have hc : t₄.readScc = true := by
      rw [c4, e4]
      have hne : s₀.readCell (.sgpr 4) - BitVec.ofNat 32 k - 1 ≠ 0 := by
        intro h0
        have := meas_at hle
        rw [h0] at this
        have h00 : (0 : BitVec 32).toNat = 0 := rfl
        rw [h00] at this
        omega
      simpa using hne
    have hp5 : (branchPost t₄ t₄.readScc 0xFFFB 1).pc = b + BitVec.ofNat 64 (4 * 1) := by
      rw [branchPost_pc, hc, p4]
      exact target_br b
    have hh5 := head_at 1 hp5 (by decide)
    have hx5 := exitTest_at b code 1 hp5 (by decide) code_size
    have hs : code.size = 6 := rfl
    refine ⟨by simp [hh5], .inl ⟨⟨k + 1, ⟨r5, by omega, by rw [act_branchPost, ea], ?_, ?_,
      fun l hl => by rw [k5 (.vgpr 1 l) (by simp) (by simp), ev l hl], fun x hk => ?_⟩⟩,
      by simp [hh5], by simp [hx5, hs], ?_⟩⟩
    · rw [k5 (.sgpr 3) (by simp) (by simp), e3]
    · rw [k5 (.sgpr 4) (by simp) (by simp), k4 (.sgpr 4) (by simp) (by simp) (by simp), e4,
        s4_succ]
    · rw [k5 _ hk.2.2.2.2.1 hk.2.2.2.2.2, ek x hk]
    · show (((branchPost t₄ t₄.readScc 0xFFFB 1).readCell (.sgpr 4)) - 1).toNat < m
      rw [k5 (.sgpr 4) (by simp) (by simp), k4 (.sgpr 4) (by simp) (by simp) (by simp), e4,
        s4_succ, meas_at (x := s₀.readCell (.sgpr 4)) (k := k + 1) (by omega), hmk]
      omega
  · -- the last iteration: SCC clear, out of the loop
    have hk : k = (s₀.readCell (.sgpr 4) - 1).toNat := by omega
    have h0 : s₀.readCell (.sgpr 4) - BitVec.ofNat 32 k - 1 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [meas_at hle, ← hk]
      simp
    have hc : t₄.readScc = false := by
      rw [c4, e4, h0] <;> rfl
    have hp5 : (branchPost t₄ t₄.readScc 0xFFFB 1).pc = b + BitVec.ofNat 64 (4 * code.size) := by
      rw [branchPost_pc, hc, p4]
      exact pc_add b 5 1
    have hx5 := exitTest_at b code code.size hp5 (Nat.le_refl _) code_size
    have et : BitVec.ofNat 32 (k + 1) = s₀.readCell (.sgpr 4) := by rw [hk, trip]
    refine ⟨by simp [hx5], .inr ⟨by simp [hx5], ⟨r5, by rw [act_branchPost, ea], ?_, ?_,
      by rw [readScc_branchPost, hc], fun l hl => ?_, fun x hx => ?_⟩⟩⟩
    · rw [k5 (.sgpr 3) (by simp) (by simp), e3, et]
    · rw [k5 (.sgpr 4) (by simp) (by simp), k4 (.sgpr 4) (by simp) (by simp) (by simp), e4, h0]
    · rw [k5 (.vgpr 1 l) (by simp) (by simp), ev l hl, et]
    · rw [k5 _ hx.2.2.2.2.1 hx.2.2.2.2.2, ek x hx]

/-! ## The loop -/

theorem init_read {b : BitVec 64} (s : WaveState cfg) {x : Cell} (h1 : x ≠ .pcLo)
    (h2 : x ≠ .pcHi) : ((region b code).init (aluMachine cfg) s).readCell x = s.readCell x := by
  cases x <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

theorem init_act {b : BitVec 64} (s : WaveState cfg) :
    act ((region b code).init (aluMachine cfg) s) = act s := rfl

/-- **Total correctness of `loop_count`.** From every `Ready` state `s₀`, for every trip count,
the region placed at `b` reaches its exit `b + 24` in `Post s₀`: `s3 = s2 * s4`, `s4 = 0`, SCC
clear, `v1 = v1 + s4 * v2` on the lanes of `EXEC & vgpr_write_mask`, every other cell but
STATUS and the PC kept, and the wave `Ready`. -/
theorem loop_spec (b : BitVec 64) (s₀ : WaveState cfg) (h₀ : Ready s₀) :
    ∃ t, (region b code).Reach (aluMachine cfg) s₀ (.exit t) ∧ Post s₀ t := by
  have hpc := init_pc b code s₀
  have hr := ready_init (b := b) (code := code) h₀
  -- s_mov_b32 s3, 0
  have h1 := step_mov (code := code) hr
    (by rw [hpc]; exact fetch_at b code 0 (by decide) code_size) dec0
  have p1 := post_pc b (.clearError :: [.word (.sgpr 3) 0]) 1 hpc
  have hI : Inv s₀ 0 (issuePost ((region b code).init (aluMachine cfg) s₀)
      (.clearError :: [.word (.sgpr 3) 0]) 1) := by
    refine ⟨post_ready 1 (dataW_sgpr 3 0) hr, Nat.zero_le _,
      by rw [act_post 1 (dataW_sgpr 3 0), init_act], ?_, ?_, fun l hl => ?_, fun x hx => ?_⟩
    · rw [sgpr_post _ 3 (by decide)]
      simp
    · rw [sgpr_keep 1 (nw_word _ (by simp)), init_read _ (by simp) (by simp)]
      simp
    · rw [lane_post 1 (nw_word _ (by simp)), init_read _ (by simp) (by simp)]
      unfold v1At
      cases (act s₀).getLsbD l <;> simp
    · rw [post_cell (nw_word _ hx.1) hx.2.2.2.2.1 hx.2.2.2.2.2,
        init_read _ hx.2.2.2.2.1 hx.2.2.2.2.2]
  have hh := head_at 1 p1 (by decide)
  have hdone : ∀ s, (∃ k, Inv s₀ k s) → head b s = true →
      (region b code).exitTest (aluMachine cfg) s = true → Post s₀ s := by
    intro s _ hh hx
    have hpc : s.pc = b + BitVec.ofNat 64 (4 * 1) := by simpa [head] using hh
    rw [exitTest_at b code 1 hpc (by decide) code_size] at hx
    exact absurd hx (by decide)
  obtain ⟨t, ht, hpost⟩ := total_loop (head b) (fun s => ∃ k, Inv s₀ k s) meas hdone
    (loop_body b s₀) _ ⟨⟨0, hI⟩, hh⟩
  exact ⟨t, reach_next 0 hpc (by decide) code_size h1 ht, hpost⟩

end RjIsa.Logic.Examples.V5.LoopCount
