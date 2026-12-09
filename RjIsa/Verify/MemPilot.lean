-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Table
import RjIsa.Verify.ExecPilot

/-!
# Lemmas about the memory forms (`docs/memory.md`)

* EXEC cleared: `withEmptyExec p` runs `p` against the valuation with both EXEC words 0
  (`withEmptyExec_run`), so EXEC reads 0 under it (`execMaskP_emptyExec`).
* Register writes: every memory form's body writes no register at the callback (`NoRegWrites`;
  `sLoadDword_noRegWrites`, `flatLoad_noRegWrites`, `flatStore_noRegWrites`,
  `dsStore_noRegWrites`, `mubufLoad_noRegWrites`, and per family `memForm_of_mem*`), so its
  writes are within the ExecSpec write set, which is empty for the memory classes (results
  arrive at completion, `execspec.jsonl` lists no operand writes). Every form of `memFamilies`
  is neither VALU nor SALU and writes no register (`memFamilies_memForm`).
* No other register changes: at the callback boundary a memory form leaves every register cell
  as it was (`executeInstruction_memForm_regs`): `execute_instruction_locked` adds no write for a
  non-SALU form (`lockedX_noRegWrites`).
* Request lane masks: a vector request's `lane_mask` is within its `exec_mask`, which is the
  wave's EXEC or 0 (`MasksOk`): 0 when the destination is out of range
  (`execute_with_empty_memory_mask`) or the cdna4 qualification nullifies the request. Per
  body: `flatLoad_masks`, `flatStore_masks`, `dsStore_masks`, `mubufLoad_masks`; per address
  phase:
  `flatAddresses_masks`, `dsAddresses_masks`, `mubufAddresses_masks`,
  `prepareLdsDestination_masks`; the compute unit's qualification after the body
  (`Step.executeInstruction`): `qualify_masks`, `qualifyMemRequest_masks`.
-/

namespace RjIsa.Verify.Mem

open RjIsa.Operand RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem RjIsa.Exec.Hand.Cdna4.Mem

variable {c : WaveConfig}

/-! ## EXEC cleared -/

/-- The valuation `withEmptyExec` runs against: both EXEC words read 0. -/
def emptyExec (g : Loc → BitVec 64) (x : Loc) : BitVec 64 := if isExecLoc x then 0 else g x

theorem withEmptyExec_run {α : Type} (g : Loc → BitVec 64) (p : Rd α) :
    (withEmptyExec p).run g = p.run (emptyExec g) := by
  induction p with
  | pure a => rfl
  | get x k ih =>
    by_cases h : isExecLoc x = true
    · simp [withEmptyExec, emptyExec, h, ih]
    · simp [withEmptyExec, emptyExec, h, ih]

theorem execMaskP_emptyExec (g : Loc → BitVec 64) : (execMaskP c).run (emptyExec g) = 0 := by
  simp [execMaskP, execRawP, getCell, emptyExec, isExecLoc, pack]

/-! ## Register writes -/

/-- A body whose results write no register (only execution errors and their clearing). -/
def NoRegWrites (b : Body) : Prop :=
  ∀ g r, (ExceptT.run b).run g = .ok r → writeSet r.writes = []

theorem NoRegWrites.bind {α : Type} (x : BodyM α) {f : α → Body}
    (h : ∀ a, NoRegWrites (f a)) : NoRegWrites (x >>= f) := by
  intro g r hr
  rw [run_bindX] at hr
  split at hr
  · exact h _ g r hr
  · cases hr

theorem NoRegWrites.pure {r : Result} (h : writeSet r.writes = []) : NoRegWrites (pure r) := by
  intro g r' hr
  simp only [run_pureX, Except.ok.injEq] at hr
  subst hr
  exact h

theorem NoRegWrites.done : NoRegWrites (done []) := NoRegWrites.pure rfl

theorem NoRegWrites.ite (p : Prop) [Decidable p] {a b : Body} (ha : NoRegWrites a)
    (hb : NoRegWrites b) : NoRegWrites (if p then a else b) := by
  by_cases h : p <;> simp [h, ha, hb]

theorem NoRegWrites.emptyMask (dsts : List (Nat × Nat)) {b : Body} (h : NoRegWrites b) :
    NoRegWrites (emptyMaskIfOutOfRange c dsts b) := by
  intro g r hr
  unfold emptyMaskIfOutOfRange at hr
  split at hr
  · exact h (emptyExec g) r (by rw [← withEmptyExec_run]; exact hr)
  · exact h g r hr

/-- Close a `NoRegWrites` goal of a memory body: binds, branches, the empty-mask guard, and
results with no register write. -/
macro "no_reg_writes" : tactic => `(tactic| repeat (first
  | exact NoRegWrites.pure rfl
  | exact NoRegWrites.done
  | refine NoRegWrites.emptyMask _ ?_
  | refine NoRegWrites.bind _ fun _ => ?_
  | refine NoRegWrites.ite _ ?_ ?_
  | split))

theorem sLoadDword_noRegWrites (i : SmemFields) : NoRegWrites (sLoadDword c i) := by
  unfold sLoadDword smemLoad; no_reg_writes

theorem flatLoad_noRegWrites (n : Nat) (i : FlatFields) : NoRegWrites (flatLoad c n i) := by
  unfold flatLoad; no_reg_writes

theorem flatStore_noRegWrites (n : Nat) (i : FlatFields) : NoRegWrites (flatStore c n i) := by
  unfold flatStore; no_reg_writes

theorem dsStore_noRegWrites (n : Nat) (i : DsFields) : NoRegWrites (dsStore c n i) := by
  unfold dsStore; no_reg_writes

theorem mubufLoad_noRegWrites (n payload stride : Nat) (i : MubufFields) :
    NoRegWrites (mubufLoad c n payload stride i) := by
  unfold mubufLoad; no_reg_writes

/-! The pilot forms. -/

theorem flatLoadDword_noRegWrites (i : FlatFields) : NoRegWrites (flatLoadDword c i) :=
  flatLoad_noRegWrites 1 i

theorem flatStoreDword_noRegWrites (i : FlatFields) : NoRegWrites (flatStoreDword c i) :=
  flatStore_noRegWrites 1 i

theorem dsWriteB32_noRegWrites (i : DsFields) : NoRegWrites (dsWriteB32 c i) :=
  dsStore_noRegWrites 1 i

theorem bufferLoadDword_noRegWrites (i : MubufFields) : NoRegWrites (bufferLoadDword c i) :=
  mubufLoad_noRegWrites 1 4 4 i

/-- A memory form: neither VALU nor SALU, and its body writes no register. -/
def MemForm (f : Cdna4.Form) : Prop :=
  f.isValu = false ∧ f.isSalu = false ∧ ∀ c i srcs dsts, NoRegWrites (f.body c i srcs dsts)

-- Every SMEM class body is one of three shape bodies; sealing them keeps a wrong shape's
-- unification cheap. The per-class lemmas are in `RjIsa.Verify.MemSmem`.
set_option maxRecDepth 8192 in
attribute [local irreducible] smemLoad smemStore smemAtomic in
theorem memForm_of_memSmem {cls : Nat} {f : Cdna4.Form} (h : Families.MemSmem.table cls = some f) :
    MemForm f := by
  have hl : ∀ c n i, NoRegWrites (smemLoad c n i) := by
    intro c n i; unfold smemLoad; no_reg_writes
  have hs : ∀ c n i, NoRegWrites (smemStore c n i) := by
    intro c n i; unfold smemStore; no_reg_writes
  have ha : ∀ c op n w i, NoRegWrites (smemAtomic c op n w i) := by
    intro c op n w i; unfold smemAtomic; no_reg_writes
  unfold Families.MemSmem.table at h
  split at h <;> cases h <;> first
    | exact ⟨rfl, rfl, fun c i _ _ => ha c _ _ _ (smemFields i)⟩
    | exact ⟨rfl, rfl, fun c i _ _ => hl c _ (smemFields i)⟩
    | exact ⟨rfl, rfl, fun c i _ _ => hs c _ (smemFields i)⟩

set_option maxRecDepth 8192 in
theorem memForm_of_memDs {cls : Nat} {f : Cdna4.Form} (h : Families.MemDs.table cls = some f) :
    MemForm f := by
  have hb : ∀ (c : WaveConfig) dsts i req, NoRegWrites (dsBody c dsts i req) := by
    intro c dsts i req; unfold dsBody; no_reg_writes
  unfold Families.MemDs.table at h
  split at h <;> cases h
  all_goals first
    | exact ⟨rfl, rfl, fun _ i _ _ => hb _ _ _ _⟩
    | exact ⟨rfl, rfl, fun _ i _ _ => dsStore_noRegWrites _ (dsFields i)⟩

set_option maxRecDepth 8192 in
theorem memForm_of_memFlat {cls : Nat} {f : Cdna4.Form} (h : Families.MemFlat.table cls = some f) :
    MemForm f := by
  have hsub (c : WaveConfig) (e : Nat) (s hi lo : Bool) (i : FlatFields) :
      NoRegWrites (flatLoadSub c e s hi lo i) := by
    unfold flatLoadSub; no_reg_writes
  have hssub (c : WaveConfig) (e sh : Nat) (i : FlatFields) :
      NoRegWrites (flatStoreSub c e sh i) := by
    unfold flatStoreSub; no_reg_writes
  have hatom (c : WaveConfig) (op : AtomicOp) (e k : Nat) (fp : Rd (VectorReq → VectorReq))
      (i : FlatFields) : NoRegWrites (flatAtomic c op e k fp i) := by
    unfold flatAtomic; no_reg_writes
  have hlds (c : WaveConfig) (e n : Nat) (s : Bool) (p st : Nat) (i : FlatFields) :
      NoRegWrites (flatLoadLds c e n s p st i) := by
    unfold flatLoadLds; no_reg_writes
  unfold Families.MemFlat.table at h
  split at h <;> cases h
  · exact ⟨rfl, rfl, fun c i _ _ => hsub c 1 false false false (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hsub c 1 true false false (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hsub c 2 false false false (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hsub c 2 true false false (flatFields i)⟩
  · exact ⟨rfl, rfl, fun _ i _ _ => flatLoadDword_noRegWrites (flatFields i)⟩
  · exact ⟨rfl, rfl, fun _ i _ _ => flatLoad_noRegWrites 2 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun _ i _ _ => flatLoad_noRegWrites 3 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun _ i _ _ => flatLoad_noRegWrites 4 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hssub c 1 0 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hssub c 1 16 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hssub c 2 0 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hssub c 2 16 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun _ i _ _ => flatStoreDword_noRegWrites (flatFields i)⟩
  · exact ⟨rfl, rfl, fun _ i _ _ => flatStore_noRegWrites 2 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun _ i _ _ => flatStore_noRegWrites 3 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun _ i _ _ => flatStore_noRegWrites 4 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hsub c 1 false false true (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hsub c 1 false true false (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hsub c 1 true false true (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hsub c 1 true true false (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hsub c 2 false false true (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hsub c 2 false true false (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .swap 4 1 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .cmpswap 4 2 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .add 4 1 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .sub 4 1 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .smin 4 1 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .umin 4 1 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .smax 4 1 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .umax 4 1 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .and 4 1 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .or 4 1 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .xor 4 1 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .inc 4 1 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .dec 4 1 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .fadd 4 1 atomicAddF32Fields (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .pkAddF16 4 1 atomicPkAddFields (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .fadd 8 2 atomicAddF64Fields (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .fmin 8 2 atomicMinMaxF64Fields (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .fmax 8 2 atomicMinMaxF64Fields (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .pkAddBf16 4 1 atomicPkAddFields (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .swap 8 2 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .cmpswap 8 4 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .add 8 2 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .sub 8 2 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .smin 8 2 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .umin 8 2 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .smax 8 2 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .umax 8 2 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .and 8 2 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .or 8 2 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .xor 8 2 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .inc 8 2 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hatom c .dec 8 2 (pure id) (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hlds c 1 1 false 4 4 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hlds c 1 1 true 4 4 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hlds c 2 1 false 4 4 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hlds c 2 1 true 4 4 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hlds c 4 1 false 4 4 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hlds c 4 4 false 16 16 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hlds c 4 3 false 12 16 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hlds c 1 1 false 4 4 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hlds c 1 1 true 4 4 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hlds c 2 1 false 4 4 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hlds c 2 1 true 4 4 (flatFields i)⟩
  · exact ⟨rfl, rfl, fun c i _ _ => hlds c 4 1 false 4 4 (flatFields i)⟩

set_option maxRecDepth 8192 in
theorem memForm_of_memBuf {cls : Nat} {f : Cdna4.Form} (h : Families.MemBuf.table cls = some f) :
    MemForm f := by
  have hl : ∀ c e n r s lo hi p t i, NoRegWrites (mubufLoadRaw c e n r s lo hi p t i) := by
    intros; unfold mubufLoadRaw mubufLdsDestination; no_reg_writes
  have hs : ∀ c n i, NoRegWrites (mubufStoreDwords c n i) := by
    intros; unfold mubufStoreDwords; no_reg_writes
  have hp : ∀ c n o i, NoRegWrites (mubufStorePart c n o i) := by
    intros; unfold mubufStorePart; no_reg_writes
  have ha : ∀ c e n r o fl i, NoRegWrites (mubufAtomic c e n r o fl i) := by
    intros; unfold mubufAtomic; no_reg_writes
  have hfl : ∀ c a fm n r d h p t i, NoRegWrites (bufFormatLoad c a fm n r d h p t i) := by
    intros; unfold bufFormatLoad bufFormatLoadReq mubufLdsDestination; no_reg_writes
  have hfs : ∀ c a fm n d h i, NoRegWrites (bufFormatStore c a fm n d h i) := by
    intros; unfold bufFormatStore; no_reg_writes
  have hml : ∀ c n r d i, NoRegWrites (mtbufLoad c n r d i) := by
    intros; unfold mtbufLoad; exact hfl _ _ _ _ _ _ _ _ _ _
  have hms : ∀ c n d i, NoRegWrites (mtbufStore c n d i) := by
    intros; unfold mtbufStore; exact hfs _ _ _ _ _ _ _
  unfold Families.MemBuf.table at h
  split at h <;> cases h
  · exact ⟨rfl, rfl, fun _ i _ _ => bufferLoadDword_noRegWrites (mubufFields i)⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfs _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfs _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfs _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfs _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfs _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfs _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfs _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfs _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hp _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hp _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hp _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hp _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hs _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hs _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hs _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hs _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfl _ _ _ _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hfs _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => ha _ _ _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hml _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hml _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hml _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hml _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hms _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hms _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hms _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hms _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hml _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hml _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hml _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hml _ _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hms _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hms _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hms _ _ _ _⟩
  · exact ⟨rfl, rfl, fun _ _ _ _ => hms _ _ _ _⟩

/-- Every form of the memory families is a `MemForm`. -/
theorem memFamilies_memForm {t : (Nat → Option Cdna4.Form) × List Nat} (ht : t ∈ Table.memFamilies)
    {cls : Nat} {f : Cdna4.Form} (h : t.1 cls = some f) : MemForm f := by
  simp only [Table.memFamilies, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact memForm_of_memSmem h
  · exact memForm_of_memDs h
  · exact memForm_of_memFlat h
  · exact memForm_of_memBuf h

/-! ## No other register changes -/

/-- `execute_instruction_locked` around a body without register writes adds none for a non-SALU
form (no SCC to preserve; clearing the error is not a register write). -/
theorem lockedX_noRegWrites (isValu : Bool) (dsts : List Opnd) {body : Body}
    (hb : NoRegWrites body) : NoRegWrites (Step.lockedX c isValu false dsts body) := by
  intro g r h
  simp only [Step.lockedX, run_bindX, run_liftRd, runX_ite, run_pureX] at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; simp [Write.locs]
  · split at h
    · rename_i r' hr'
      simp only [Except.ok.injEq] at h; subst h
      have hp : (preserveSccP false dsts).run g = false := by
        unfold preserveSccP; split <;> simp
      simp [hp, Write.locs, hb g r' hr']
    · cases h

/-- At the callback boundary, a memory form leaves every register cell unchanged: its writes are
within the (empty) ExecSpec write set and `execute_instruction_locked` adds none. -/
theorem executeInstruction_memForm_regs {table : Nat → Option Cdna4.Form}
    {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects} {al : List Allow}
    {f : Cdna4.Form} (hf : table i.cls = some f) (hm : MemForm f)
    (h : Step.executeInstruction c i s table = .done t e al) (x : Cell) :
    t.readCell x = s.readCell x := by
  unfold Step.executeInstruction at h
  rw [hf] at h
  dsimp only at h
  split at h
  · cases h
  · rename_i t' r hrun
    simp only [Outcome.done.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    obtain ⟨hr, rfl⟩ := runBody_ok_iff.1 hrun
    rw [Step.afterBody, readCell_applyEvents, readCell_raiseAluCauses]
    apply readCell_applyWrites
    have hw : NoRegWrites (Step.lockedBody c f i) := by
      unfold Step.lockedBody
      rw [hm.2.1]
      exact lockedX_noRegWrites _ _ (hm.2.2 c i _ _)
    rw [hw _ r hr]
    simp

/-! ## Request lane masks -/

/-- The masks of a vector request: `lane_mask` within `exec_mask`, which is `exec` (the wave's
EXEC) or empty. -/
def MasksOk (exec : BitVec 64) (d : VectorReq) : Prop :=
  (∀ l, d.laneMask.getLsbD l = true → d.execMask.getLsbD l = true) ∧
    (d.execMask = exec ∨ d.execMask = 0)

/-- A body's vector requests satisfy `MasksOk` for the wave's EXEC. -/
def ReqMasks (c : WaveConfig) (b : Body) : Prop :=
  ∀ g r, (ExceptT.run b).run g = .ok r → ∀ m d, r.mem = some m → m.vector? = some d →
    MasksOk ((execMaskP c).run g) d

theorem MasksOk.zero {d : VectorReq} (e : BitVec 64) (h : MasksOk 0 d) : MasksOk e d :=
  ⟨h.1, .inr (h.2.elim id id)⟩

theorem ReqMasks.emptyMask (dsts : List (Nat × Nat)) {b : Body} (h : ReqMasks c b) :
    ReqMasks c (emptyMaskIfOutOfRange c dsts b) := by
  intro g r hr m d hm hv
  unfold emptyMaskIfOutOfRange at hr
  split at hr
  · have := h (emptyExec g) r (by rw [← withEmptyExec_run]; exact hr) m d hm hv
    rw [execMaskP_emptyExec] at this
    exact this.zero _
  · exact h g r hr m d hm hv

theorem masksOk_ite_zero {e : BitVec 64} {d : VectorReq} (h : MasksOk e d) (b : Bool) :
    MasksOk e
      (if b then d else { d with execMask := 0, laneMask := 0, elementLaneMasks := #[] }) := by
  cases b
  · exact ⟨by simp, .inr rfl⟩
  · exact h

theorem qualify_masks {e : BitVec 64} {d : VectorReq} (h : MasksOk e d) :
    MasksOk e (qualifyCdna4MemoryDestination c d) := by
  unfold qualifyCdna4MemoryDestination
  split
  · exact h
  · exact masksOk_ite_zero h _

theorem vectorResult_masks {e : BitVec 64} {q : Pipeline} {d : VectorReq} (h : MasksOk e d)
    {m : MemRequest} {d' : VectorReq} (hm : (vectorResult q d).mem = some m)
    (hv : m.vector? = some d') : MasksOk e d' := by
  simp only [vectorResult, Option.some.injEq] at hm
  subst hm
  cases q <;> simp only [MemRequest.vector, MemRequest.vector?, Option.some.injEq] at hv <;>
    (subst hv; exact h)

/-- The compute unit's destination qualification after the callback keeps the masks. -/
theorem qualifyMemRequest_masks {e : BitVec 64} {m : MemRequest} {d : VectorReq}
    (h : ∀ d, m.vector? = some d → MasksOk e d)
    (hd : (qualifyMemRequest c m).vector? = some d) : MasksOk e d := by
  rcases m with r | r | r
  · simp only [qualifyMemRequest, MemRequest.vector?, reduceCtorEq] at hd
  · simp only [qualifyMemRequest, MemRequest.vector?, Option.some.injEq] at hd
    subst hd; exact qualify_masks (h r rfl)
  · simp only [qualifyMemRequest, MemRequest.vector?, Option.some.injEq] at hd
    subst hd; exact qualify_masks (h r rfl)

theorem rejectVectorMemoryAccess_masks {e : BitVec 64} {d : VectorReq}
    (h : d.execMask = e) : MasksOk e (rejectVectorMemoryAccess d) :=
  ⟨by simp [rejectVectorMemoryAccess], .inl h⟩

theorem MasksOk.perLaneAddr {e : BitVec 64} {d : VectorReq} (h : MasksOk e d)
    (v : Vector (BitVec 64) 64) : MasksOk e { d with perLaneAddr := v } := h

theorem masksOk_ite_scratch {e : BitVec 64} {d : VectorReq} (h : MasksOk e d) (b : Bool)
    (n : Nat) (m : BitVec 64) : MasksOk e (if b then addPrivateScratchLanes d n m else d) := by
  cases b
  · exact h
  · exact h

theorem flatAddresses_masks (i : FlatFields) (inp : FlatInputs) (d : VectorReq) :
    MasksOk inp.exec (flatAddresses i inp d) := by
  unfold flatAddresses
  split
  · exact rejectVectorMemoryAccess_masks rfl
  · have h0 : MasksOk inp.exec
        { d with laneMask := inp.exec, execMask := inp.exec, wfSize := inp.lanes } :=
      ⟨fun _ h => h, .inl rfl⟩
    dsimp only
    exact MasksOk.perLaneAddr (masksOk_ite_scratch h0 _ _ _) _

theorem dsAddresses_masks (i : DsFields) (inp : DsInputs) (d : VectorReq) :
    MasksOk inp.exec (dsAddresses i inp d) :=
  ⟨fun _ h => h, .inl rfl⟩

theorem mubufAddresses_masks (f : IsaFamily) (i : MubufFields) (inp : MubufInputs)
    (d : VectorReq) : MasksOk inp.exec (mubufAddresses f i inp d) := by
  unfold mubufAddresses
  split
  · dsimp only
    split
    · exact rejectVectorMemoryAccess_masks rfl
    · constructor
      · intro l hl
        simp only [BitVec.getLsbD_and, apply_ite VectorReq.execMask, ite_self] at hl ⊢
        exact (Bool.and_eq_true_iff.1 hl).1
      · left
        simp only [apply_ite VectorReq.execMask, ite_self]
  · exact rejectVectorMemoryAccess_masks rfl

theorem prepareLdsDestination_masks {e : BitVec 64} {d : VectorReq} (h : MasksOk e d)
    (base size : BitVec 32) (offset : Int) (payload stride : Nat) :
    MasksOk e (prepareLdsDestination d base size offset payload stride) := by
  refine ⟨fun l hl => ?_, h.2⟩
  simp only [prepareLdsDestination, BitVec.getLsbD_and] at hl
  exact h.1 l (Bool.and_eq_true_iff.1 hl).1

/-- Unfold a read phase down to its result: binds, branches and matches. -/
macro "rd_unfold" : tactic => `(tactic| repeat' (first
  | (simp only [Rd.run_bind, Rd.run_map, Rd.run_pure, Rd.run_pure'])
  | split))

theorem flatInputsP_exec (i : FlatFields) (g : Loc → BitVec 64) :
    ((flatInputsP c i).run g).exec = (execMaskP c).run g := by
  unfold flatInputsP
  rd_unfold

theorem dsInputsP_exec (i : DsFields) (g : Loc → BitVec 64) :
    ((dsInputsP c i).run g).exec = (execMaskP c).run g := by
  simp [dsInputsP, Rd.run_bind]

theorem mubufInputsP_exec (i : MubufFields) (g : Loc → BitVec 64) :
    ((mubufInputsP c i).run g).exec = (execMaskP c).run g := by
  unfold mubufInputsP
  rd_unfold

theorem MasksOk.storeData {e : BitVec 64} {d : VectorReq} (h : MasksOk e d)
    (v : Array (BitVec 8)) : MasksOk e { d with storeData := v } := h

theorem flatCalculateAddressesP_masks (i : FlatFields) (d : VectorReq) (g : Loc → BitVec 64) :
    MasksOk ((execMaskP c).run g) ((flatCalculateAddressesP c i d).run g) := by
  simp only [flatCalculateAddressesP, Rd.run_map]
  rw [← flatInputsP_exec i g]
  exact flatAddresses_masks _ _ _

theorem dsCalculateAddressesP_masks (i : DsFields) (d : VectorReq) (g : Loc → BitVec 64) :
    MasksOk ((execMaskP c).run g) ((dsCalculateAddressesP c i d).run g) := by
  simp only [dsCalculateAddressesP, Rd.run_map]
  rw [← dsInputsP_exec i g]
  exact dsAddresses_masks _ _ _

theorem mubufCalculateAddressesP_masks (i : MubufFields) (d : VectorReq) (g : Loc → BitVec 64) :
    MasksOk ((execMaskP c).run g) ((mubufCalculateAddressesP c i d).run g) := by
  simp only [mubufCalculateAddressesP, Rd.run_map]
  rw [← mubufInputsP_exec i g]
  exact mubufAddresses_masks _ _ _ _

theorem flatLoad_masks (n : Nat) (i : FlatFields) : ReqMasks c (flatLoad c n i) := by
  unfold flatLoad
  apply ReqMasks.emptyMask
  intro g r h m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact vectorResult_masks (flatCalculateAddressesP_masks i _ g) hm hv
  · cases h

theorem flatStore_masks (n : Nat) (i : FlatFields) : ReqMasks c (flatStore c n i) := by
  unfold flatStore
  intro g r h m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact vectorResult_masks ((flatCalculateAddressesP_masks i _ g).storeData _) hm hv
  · cases h

theorem dsStore_masks (n : Nat) (i : DsFields) : ReqMasks c (dsStore c n i) := by
  unfold dsStore
  intro g r h m d hm hv
  simp only [run_bindX, run_liftRd, run_pureX, runX_ite] at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; simp at hm
  · simp only [Except.ok.injEq] at h
    subst h
    exact vectorResult_masks ((dsCalculateAddressesP_masks i _ g).storeData _) hm hv

theorem mubufLoad_masks (n payload stride : Nat) (i : MubufFields) :
    ReqMasks c (mubufLoad c n payload stride i) := by
  by_cases hlds : (i.lds != 0) = true
  · intro g r h m d hm hv
    unfold mubufLoad at h
    simp only [hlds, ↓reduceIte] at h
    simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at h
    subst h
    exact vectorResult_masks
      (prepareLdsDestination_masks (mubufCalculateAddressesP_masks i _ g) _ _ _ _ _) hm hv
  · have hb : mubufLoad c n payload stride i =
        emptyMaskIfOutOfRange c [(unifiedVgpr i.acc i.vdata, n)] (do
          let d := mubufCache i { VectorReq.init .global with
            dstRegBase := some (unifiedVgpr i.acc i.vdata), elemSize := 4, numElems := n,
            isLoad := true, waitCounterType := .vmcnt }
          let d ← liftRd (mubufCalculateAddressesP c i d)
          pure (vectorResult .global d)) := by
      unfold mubufLoad
      simp only [hlds, Bool.false_eq_true, ↓reduceIte]
    rw [hb]
    apply ReqMasks.emptyMask
    intro g r h m d hm hv
    simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at h
    subst h
    exact vectorResult_masks (mubufCalculateAddressesP_masks i _ g) hm hv

end RjIsa.Verify.Mem
