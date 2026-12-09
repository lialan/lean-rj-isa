-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Issue
import RjIsa.Verify.State

/-!
# Lemmas about the memory system (`docs/memory.md`, "Completion")

* Writeback frame: completion writes only the request's result registers on the request's lanes.
  A VGPR completion (`writeVgprResult`) changes only the destination tuple on the lanes of the
  request's EXEC or its result lanes (`writeVgprResult_readCell`); a scalar completion only its
  destination SGPRs (`completeScalar_readCell`); a vector completion without a buffer format, the
  destination tuple and, for a dual DS load, the second tuple (`completeVector_readCell`); the
  pipeline dispatcher `Issue.complete` combines them (`complete_readCell`). With
  `Verify.Mem.executeInstruction_memForm_regs` (the class body writes no register) this confines
  a memory instruction's register effect to its result registers.
* Store then load: a completed backing write followed by a completed read of the same bytes
  returns the written bytes (`read_write`), whatever lies between in the access log; the backing
  holds exactly what was written last over its pre-image (`Backing.get_setN`).
* Accesses stay inside the request: a translated transfer of `total` bytes at `addr` logs only
  backing accesses inside `[addr, addr + total)` (`transfer_log`), an atomic load or
  compare-exchange of `w` bytes at `a` only inside `[a, a + w)` (`atomicLoadAt_log`,
  `compareExchangeAt_log`); a scalar request, through every path of the scalar pipeline, only
  inside its `elem_size` bytes (atomics, sub-dword loads) or its `num_dwords` dwords at its
  address (`initiateScalar_log`).
-/

namespace RjIsa.Verify.MemSys

open RjIsa.Mem RjIsa.Glue.Mem RjIsa.Operand

variable {c : WaveConfig}

/-! ## Writeback frame -/

theorem foldl_readCell {β : Type} (L : List β) (f : WaveState c → β → WaveState c)
    (s : WaveState c) (x : Cell) (h : ∀ t b, b ∈ L → (f t b).readCell x = t.readCell x) :
    (L.foldl f s).readCell x = s.readCell x := by
  induction L generalizing s with
  | nil => rfl
  | cons b L ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun t b' hb => h t b' (List.mem_cons_of_mem _ hb)), h s b List.mem_cons_self]

theorem getLsbD_of_mem_lanesOf {m : BitVec 64} {wf l : Nat} (h : l ∈ lanesOf m wf) :
    m.getLsbD l = true ∧ l < wf := by
  simp only [lanesOf, Lanes.lanesOf, List.mem_filter, List.mem_range] at h
  exact ⟨by rw [← BitVec.testBit_toNat]; exact h.2, h.1⟩

/-- A VGPR completion changes only the destination tuple on the lanes of the request's EXEC or
its result lanes. -/
theorem writeVgprResult_readCell (s : WaveState c) (d : VectorReq) (resp : Array (BitVec 8))
    (result : BitVec 64) (x : Cell)
    (hx : ∀ i l, i < destinationVgprCount d → l < d.wfSize →
      (d.execMask ||| result).getLsbD l = true → x ≠ .vgpr (d.dstRegBase.getD 0 + i) l) :
    (writeVgprResult s d resp result).readCell x = s.readCell x := by
  unfold writeVgprResult
  dsimp only
  split
  · rfl
  · rw [foldl_readCell, foldl_readCell]
    all_goals
      intro t l hl
      obtain ⟨hb, hw⟩ := getLsbD_of_mem_lanesOf hl
      apply foldl_readCell
      intro u i hi
      apply WaveState.readCell_writeCell_ne
      refine (hx i l (List.mem_range.1 hi) hw ?_).symm
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, Bool.and_eq_true,
        Bool.or_eq_true] at hb ⊢
      first | exact Or.inl hb.1 | exact Or.inr hb

/-- A scalar completion changes only its destination SGPRs. -/
theorem completeScalar_readCell {s t : WaveState c} {st : SState}
    (h : completeScalar s st = some t) (x : Cell)
    (hx : ∀ i, i < st.req.numDwords → x ≠ .sgpr (st.req.dstRegister.index + i)) :
    t.readCell x = s.readCell x := by
  unfold completeScalar at h
  dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h
        apply foldl_readCell
        intro u i hi
        apply WaveState.readCell_writeCell_ne
        have := List.mem_range.1 hi
        exact (hx i (by omega)).symm
      · cases h; rfl
    · cases h

/-- A vector completion without a buffer format changes only the destination tuple on the
request's EXEC and lanes and, for a dual DS load, the second tuple on the request's lanes. -/
theorem completeVector_readCell {s t : WaveState c} {st : VState} {lds lds' : Array (BitVec 8)}
    (h : completeVector s st lds = some (t, lds')) (hf : st.req.bufferComponents = 0) (x : Cell)
    (hx : ∀ i l, i < destinationVgprCount st.req → l < st.req.wfSize →
      (st.req.execMask ||| st.req.laneMask).getLsbD l = true →
      x ≠ .vgpr (st.req.dstRegBase.getD 0 + i) l ∧ x ≠ .vgpr (st.req.ds2DstRegBase.getD 0 + i) l) :
    t.readCell x = s.readCell x := by
  unfold completeVector at h
  dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · split at h
      · cases h; rfl
      · simp only [hf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases h; rfl
        · split at h
          · cases h
            exact writeVgprResult_readCell _ _ _ _ _ fun i l hi hl hb => (hx i l hi hl hb).1
          · cases h
            rw [foldl_readCell]
            · exact writeVgprResult_readCell _ _ _ _ _ fun i l hi hl hb => (hx i l hi hl hb).1
            · intro u l hl
              obtain ⟨hb, hw⟩ := getLsbD_of_mem_lanesOf hl
              apply foldl_readCell
              intro v i hi
              apply WaveState.readCell_writeCell_ne
              exact (hx i l (List.mem_range.1 hi) hw (by simp [hb])).2.symm

/-- The pipeline completion (`Issue.complete`) changes only the result registers of the
request: the scalar destination SGPRs, or the vector destination tuples on the request's lanes
(a vector request without a buffer format). -/
theorem complete_readCell {s t : WaveState c} {p : Pending} {m m' : MemSys}
    (h : Issue.complete s p m = some (t, m')) (x : Cell)
    (hs : ∀ st, p = .scalar st → ∀ i, i < st.req.numDwords →
      x ≠ .sgpr (st.req.dstRegister.index + i))
    (hv : ∀ st, p = .vector st → st.req.bufferComponents = 0 ∧
      ∀ i l, i < destinationVgprCount st.req → l < st.req.wfSize →
        (st.req.execMask ||| st.req.laneMask).getLsbD l = true →
        x ≠ .vgpr (st.req.dstRegBase.getD 0 + i) l ∧
        x ≠ .vgpr (st.req.ds2DstRegBase.getD 0 + i) l) :
    t.readCell x = s.readCell x := by
  unfold Issue.complete at h
  cases p with
  | scalar st =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨u, hu, rfl, -⟩ := h
    exact completeScalar_readCell hu x (hs st rfl)
  | vector st =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨u, l⟩, hu, rfl, -⟩ := h
    obtain ⟨hf, hx⟩ := hv st rfl
    exact completeVector_readCell hu hf x hx

/-! ## Store then load -/

theorem Backing.get_set (b : Backing) (a x : Nat) (v : BitVec 8) :
    (b.set a v).get x = if x = a then v else b.get x := by
  unfold Backing.set Backing.get
  rw [Std.HashMap.getD_insert]
  by_cases h : x = a
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The backing after writing `l` at `a`: `l` over `[a, a + l.length)`, the old bytes elsewhere. -/
theorem Backing.get_setN (b : Backing) (a : Nat) (l : List (BitVec 8)) (x : Nat) :
    (b.setN a l).get x = if a ≤ x ∧ x < a + l.length then l.getD (x - a) 0 else b.get x := by
  induction l generalizing a b with
  | nil =>
    simp only [Backing.setN, List.length_nil, Nat.add_zero]
    split
    · omega
    · rfl
  | cons v l ih =>
    simp only [Backing.setN, ih, Backing.get_set, List.length_cons]
    split
    · rename_i h2
      have h3 : a ≤ x ∧ x < a + (l.length + 1) := by omega
      simp only [h3, and_self, ↓reduceIte]
      rw [show x - a = (x - (a + 1)) + 1 by omega, List.getD_cons_succ]
    · rename_i h2
      split
      · rename_i h1
        subst h1
        have h3 : x ≤ x ∧ x < x + (l.length + 1) := by omega
        simp only [h3, and_self, ↓reduceIte, Nat.sub_self, List.getD_cons_zero]
      · rename_i h1
        have h3 : ¬ (a ≤ x ∧ x < a + (l.length + 1)) := by omega
        simp only [h3, ↓reduceIte]

theorem Backing.getN_setN (b : Backing) (a : Nat) (bs : Array (BitVec 8)) :
    (b.setN a bs.toList).getN a bs.size = bs := by
  unfold Backing.getN
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_map, Array.getElem_range, Backing.get_setN, Array.length_toList]
    have h3 : a ≤ a + i ∧ a + i < a + bs.size := by omega
    simp [h3, show a + i - a = i by omega, h2]

theorem Vm.push_mem (v : Vm) (e : Access) : (v.push e).mem = v.mem := rfl

theorem Vm.touch_mem (v : Vm) (a n : Nat) : (v.touch a n).mem = v.mem := by
  unfold Vm.touch
  generalize v = w
  induction List.range n generalizing w with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split <;> rfl

theorem Vm.admit_mem (v : Vm) (a n : Nat) : (v.admit a n).2.2.mem = v.mem := by
  unfold Vm.admit
  have hn : v.next.2.mem = v.mem := rfl
  generalize v.next = p at hn ⊢
  obtain ⟨o, w⟩ := p
  split
  · rfl
  · cases o <;> exact hn

/-- The bytes a completed read returns are the backing's. -/
theorem Vm.read_data (v : Vm) (a n : Nat) (k : AccessKind) (h : (v.read a n k).1 = .complete) :
    (v.read a n k).2.1 = v.mem.getN a n := by
  unfold Vm.read at *
  by_cases hc : (n != 0 && v.layout.isCode a && v.layout.isCode (a + n - 1)) = true
  · simp only [hc, ↓reduceIte]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    simp [h, Vm.admit_mem]

theorem Vm.write_fst (v : Vm) (a : Nat) (bs : Array (BitVec 8)) :
    (v.write a bs).1 = (v.admit a bs.size).1 := by
  unfold Vm.write; rfl

/-- A completed write puts its bytes in the backing. -/
theorem Vm.write_mem (v : Vm) (a : Nat) (bs : Array (BitVec 8))
    (h : (v.write a bs).1 = .complete) :
    (v.write a bs).2.mem = ((v.admit a bs.size).2.2.mem.setN a bs.toList) := by
  rw [Vm.write_fst] at h
  unfold Vm.write
  simp [h, Vm.push]

/-- Store then load: a completed backing write of `bs` at `a` followed by a completed read of
`bs.size` bytes at `a` returns `bs`. -/
theorem read_write (v : Vm) (a : Nat) (bs : Array (BitVec 8)) (k : AccessKind)
    (hw : (v.write a bs).1 = .complete) (hr : ((v.write a bs).2.read a bs.size k).1 = .complete) :
    ((v.write a bs).2.read a bs.size k).2.1 = bs := by
  rw [Vm.read_data _ _ _ _ hr, Vm.write_mem _ _ _ hw, Backing.getN_setN]

/-! ## Accesses stay inside the request -/

/-- The log entries `v'` added to `v`'s log lie in `[lo, hi)`. -/
def LogWithin (v v' : Vm) (lo hi : Nat) : Prop :=
  ∃ new : Array Access, v'.log = v.log ++ new ∧ ∀ e ∈ new, lo ≤ e.addr ∧ e.addr + e.size ≤ hi

theorem LogWithin.refl (v : Vm) (lo hi : Nat) : LogWithin v v lo hi := ⟨#[], by simp, by simp⟩

theorem LogWithin.trans {u v w : Vm} {lo hi : Nat} (h1 : LogWithin u v lo hi)
    (h2 : LogWithin v w lo hi) : LogWithin u w lo hi := by
  obtain ⟨n1, e1, b1⟩ := h1
  obtain ⟨n2, e2, b2⟩ := h2
  refine ⟨n1 ++ n2, by rw [e2, e1, Array.append_assoc], fun e he => ?_⟩
  rcases Array.mem_append.1 he with h | h
  · exact b1 e h
  · exact b2 e h

theorem LogWithin.of_log_eq {v v' : Vm} (h : v'.log = v.log) (lo hi : Nat) : LogWithin v v' lo hi :=
  ⟨#[], by simp [h], by simp⟩

theorem Vm.touch_log (v : Vm) (a n : Nat) : (v.touch a n).log = v.log := by
  unfold Vm.touch
  generalize v = w
  induction List.range n generalizing w with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split <;> rfl

theorem Vm.admit_log (v : Vm) (a n : Nat) : (v.admit a n).2.2.log = v.log := by
  unfold Vm.admit
  have hn : v.next.2.log = v.log := rfl
  generalize v.next = p at hn ⊢
  obtain ⟨o, w⟩ := p
  split
  · rfl
  · cases o <;> exact hn

theorem Vm.report_log (v : Vm) (a : Nat) (k : AccessKind) (o : VmOutcome) :
    (v.report a k o).log = v.log := by
  unfold Vm.report; split <;> rfl

theorem Vm.translationFault_log (v : Vm) (a : Nat) (k : AccessKind) :
    (v.translationFault a k).log = v.log := by
  unfold Vm.translationFault; rw [Vm.report_log]

theorem Vm.push_within (v : Vm) (e : Access) {lo hi : Nat} (h1 : lo ≤ e.addr)
    (h2 : e.addr + e.size ≤ hi) : LogWithin v (v.push e) lo hi :=
  ⟨#[{ e with vmcnt := v.counters.1, lgkmcnt := v.counters.2 }], rfl, by
    intro x hx
    simp only [Array.mem_singleton] at hx
    subst hx
    exact ⟨h1, h2⟩⟩

theorem Vm.read_within (v : Vm) (a n : Nat) (k : AccessKind) {lo hi : Nat} (h1 : lo ≤ a)
    (h2 : a + n ≤ hi) : LogWithin v (v.read a n k).2.2 lo hi := by
  unfold Vm.read
  split
  · exact LogWithin.of_log_eq rfl lo hi
  · dsimp only
    refine LogWithin.trans (LogWithin.of_log_eq ?_ lo hi) (Vm.push_within _ _ h1 h2)
    split <;> simp [Vm.touch_log, Vm.admit_log]

theorem Vm.write_within (v : Vm) (a : Nat) (bs : Array (BitVec 8)) {lo hi : Nat} (h1 : lo ≤ a)
    (h2 : a + bs.size ≤ hi) : LogWithin v (v.write a bs).2 lo hi := by
  unfold Vm.write
  dsimp only
  refine LogWithin.trans (LogWithin.of_log_eq ?_ lo hi) (Vm.push_within _ _ h1 h2)
  split <;> simp [Vm.touch_log, Vm.admit_log]

theorem transferLoop_log (fuel : Nat) (v : Vm) (k : AccessKind) (addr total off done : Nat)
    (buf : Array (BitVec 8)) :
    LogWithin v (Vm.transferLoop fuel v k addr total off done buf).2.2.2 addr (addr + total) := by
  induction fuel generalizing v done buf with
  | zero => exact LogWithin.refl _ _ _
  | succ fuel ih =>
    unfold Vm.transferLoop
    split
    · exact LogWithin.refl _ _ _
    · rename_i hd
      dsimp only
      split
      · exact LogWithin.of_log_eq (Vm.translationFault_log _ _ _) _ _
      · rename_i contig _
        split
        · have hw := Vm.write_within v (addr + done)
            (buf.extract (off + done) (off + done + min (total - done) contig))
            (lo := addr) (hi := addr + total) (by omega)
            (by simp only [Array.size_extract]; omega)
          split
          · exact hw
          · exact hw.trans (ih _ _ _)
        · have hr := Vm.read_within v (addr + done) (min (total - done) contig) k
            (lo := addr) (hi := addr + total) (by omega) (by omega)
          split
          · exact hr
          · exact hr.trans (ih _ _ _)

/-- A translated transfer of `total` bytes at `addr` logs only accesses inside
`[addr, addr + total)`. -/
theorem transfer_log (v : Vm) (k : AccessKind) (addr total off done : Nat)
    (buf : Array (BitVec 8)) :
    LogWithin v (v.transfer k addr total off done buf).2.2.2 addr (addr + total) := by
  unfold Vm.transfer
  split
  · exact LogWithin.of_log_eq (Vm.report_log _ _ _ _) _ _
  · exact transferLoop_log _ _ _ _ _ _ _ _

theorem Vm.atomicLoad_within (v : Vm) (a w : Nat) : LogWithin v (v.atomicLoad a w).2.2 a (a + w) := by
  unfold Vm.atomicLoad
  dsimp only
  refine LogWithin.trans (LogWithin.of_log_eq ?_ _ _) (Vm.push_within _ _ (Nat.le_refl _) (by simp))
  unfold Vm.admitAtomic
  split
  · rfl
  · split <;> simp [Vm.touch_log, Vm.admit_log]

theorem Vm.compareExchange_within (v : Vm) (a w e d : Nat) :
    LogWithin v (v.compareExchange a w e d).2.2.2 a (a + w) := by
  unfold Vm.compareExchange
  dsimp only
  refine LogWithin.trans (LogWithin.of_log_eq ?_ _ _) (Vm.push_within _ _ (Nat.le_refl _) (by simp))
  unfold Vm.admitAtomic
  split
  · split <;> simp_all
  · split <;> split <;> simp [Vm.touch_log, Vm.admit_log]

/-- An atomic load of `w` bytes at `a` logs only accesses inside `[a, a + w)`. -/
theorem atomicLoadAt_log (v : Vm) (a w : Nat) : LogWithin v (v.atomicLoadAt a w).2.2 a (a + w) := by
  unfold Vm.atomicLoadAt
  split
  · exact LogWithin.of_log_eq (Vm.report_log _ _ _ _) _ _
  · split
    · exact LogWithin.of_log_eq (Vm.translationFault_log _ _ _) _ _
    · split
      · exact LogWithin.of_log_eq (Vm.report_log _ _ _ _) _ _
      · exact Vm.atomicLoad_within _ _ _

/-- A compare-exchange of `w` bytes at `a` logs only accesses inside `[a, a + w)`. -/
theorem compareExchangeAt_log (v : Vm) (a w e d : Nat) :
    LogWithin v (v.compareExchangeAt a w e d).2.2.2 a (a + w) := by
  unfold Vm.compareExchangeAt
  split
  · exact LogWithin.of_log_eq (Vm.report_log _ _ _ _) _ _
  · split
    · exact LogWithin.of_log_eq (Vm.translationFault_log _ _ _) _ _
    · split
      · exact LogWithin.of_log_eq (Vm.report_log _ _ _ _) _ _
      · exact Vm.compareExchange_within _ _ _ _ _

/-! ## The scalar pipeline touches only the request's bytes -/

theorem LogWithin.mono {v v' : Vm} {lo hi lo' hi' : Nat} (h : LogWithin v v' lo hi)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : LogWithin v v' lo' hi' := by
  obtain ⟨n, e, b⟩ := h
  exact ⟨n, e, fun x hx => ⟨Nat.le_trans h1 (b x hx).1, Nat.le_trans (b x hx).2 h2⟩⟩

theorem SState.transfer_log (st : SState) (m : MemSys) (k : AccessKind) (addr total off : Nat)
    (src : Array (BitVec 8)) :
    LogWithin m.vm (st.transfer m k addr total off src).2.2.vm addr (addr + total) := by
  unfold SState.transfer
  dsimp only
  first
    | exact RjIsa.Verify.MemSys.transfer_log _ _ _ _ _ _ _
    | split <;> exact RjIsa.Verify.MemSys.transfer_log _ _ _ _ _ _ _

/-- A scalar atomic logs only accesses inside its `elem_size` bytes. -/
theorem scalarAtomic_log (st : SState) (m : MemSys) :
    LogWithin m.vm (scalarAtomic st m).2.2.2.vm st.req.addr.toNat
      (st.req.addr.toNat + st.req.elemSize) := by
  unfold scalarAtomic
  dsimp only
  cases st.atomicLoaded <;> dsimp only <;> repeat' split
  all_goals first
    | exact compareExchangeAt_log _ _ _ _ _
    | exact (atomicLoadAt_log _ _ _).trans (compareExchangeAt_log _ _ _ _ _)
    | exact atomicLoadAt_log _ _ _
    | exact LogWithin.refl _ _ _

theorem initiateScalar_go_log (d : ScalarReq) (a : Nat) (k : AccessKind)
    (src : Array (BitVec 8)) (fuel : Nat) (st : SState) (m : MemSys) :
    LogWithin m.vm (initiateScalar.go d a k src fuel st m).2.2.2.vm a (a + 4 * d.numDwords) := by
  induction fuel generalizing st m with
  | zero => exact LogWithin.refl _ _ _
  | succ fuel ih =>
    unfold initiateScalar.go
    dsimp only
    split
    · exact LogWithin.refl _ _ _
    · rename_i hlt
      have h := (SState.transfer_log st m k (a + 4 * st.index) 4 (4 * st.index) src).mono
        (lo' := a) (hi' := a + 4 * d.numDwords) (by omega) (by omega)
      split
      · split
        · exact h
        · exact h.trans (ih _ _)
      · exact ih _ _

/-- The scalar pipeline logs only backing accesses inside the request's bytes: `elem_size`
bytes for an atomic or a sub-dword load, `num_dwords` dwords otherwise, at its address. -/
theorem initiateScalar_log (st : SState) (m : MemSys) :
    LogWithin m.vm (initiateScalar st m).2.2.2.vm st.req.addr.toNat
      (st.req.addr.toNat + max st.req.elemSize (4 * st.req.numDwords)) := by
  have hl : st.req.addr.toNat + st.req.elemSize ≤
      st.req.addr.toNat + max st.req.elemSize (4 * st.req.numDwords) :=
    Nat.add_le_add_left (Nat.le_max_left _ _) _
  have hr : st.req.addr.toNat + 4 * st.req.numDwords ≤
      st.req.addr.toNat + max st.req.elemSize (4 * st.req.numDwords) :=
    Nat.add_le_add_left (Nat.le_max_right _ _) _
  unfold initiateScalar
  dsimp only
  split
  · exact LogWithin.refl _ _ _
  split
  · exact LogWithin.refl _ _ _
  split
  · exact LogWithin.refl _ _ _
  split
  · exact (scalarAtomic_log st m).mono (Nat.le_refl _) hl
  split
  · split
    · exact (SState.transfer_log _ _ _ _ _ _ _).mono (Nat.le_refl _) hl
    · exact (SState.transfer_log _ _ _ _ _ _ _).mono (Nat.le_refl _) hl
  split
  · exact (initiateScalar_go_log _ _ _ _ _ st m).mono (Nat.le_refl _) hr
  · exact (SState.transfer_log _ _ _ _ _ _ _).mono (Nat.le_refl _) hr

end RjIsa.Verify.MemSys
