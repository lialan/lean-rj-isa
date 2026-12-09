-- SPDX-License-Identifier: MIT
import RjIsa.Logic.MachineLift

/-!
# Plain ALU issues next to memory instructions

`MachineLift.machine_step_region` keeps the page layout and the memory image across a plain ALU
issue. A region with memory instructions also needs the address space's script (`Vm.script`, the
outcome of each data access) kept, because the memory path's functional spec
(`RjIsa.Verify.MachineMem`) assumes that every data access completes. A fetch changes the address
space only by its fetch count, its translation-fault count, its fault reports and its log; no
`Vm` operation writes the script.

`machine_step_alu_region`: one issue-level step of a loaded region is one machine step that keeps
the layout, the memory image, the script and the LDS.
-/

namespace RjIsa.Logic.MachineLift

open RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic.WaveAlu

variable {c : WaveConfig}

/-! ## The address space's script -/

theorem push_script (v : Vm) (e : Access) : (v.push e).script = v.script := rfl

theorem touch_script (v : Vm) (a n : Nat) : (v.touch a n).script = v.script := by
  unfold Vm.touch
  generalize v = w
  induction List.range n generalizing w with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split <;> rfl

theorem admit_script (v : Vm) (a n : Nat) : (v.admit a n).2.2.script = v.script := by
  unfold Vm.admit
  have hn : v.next.2.script = v.script := rfl
  generalize v.next = p at hn ⊢
  obtain ⟨o, w⟩ := p
  split
  · rfl
  · cases o <;> exact hn

theorem read_script (v : Vm) (a n : Nat) (k : AccessKind) :
    (v.read a n k).2.2.script = v.script := by
  unfold Vm.read
  split
  · rfl
  · simp only [push_script]
    split <;> simp [touch_script, admit_script]

theorem translationFault_script (v : Vm) (a : Nat) (k : AccessKind) :
    (v.translationFault a k).script = v.script := by
  simp only [Vm.translationFault, Vm.report]
  split <;> rfl

/-- A transfer that is not a write keeps the script. -/
theorem transferLoop_script (fuel : Nat) (v : Vm) {k : AccessKind} (hk : k ≠ .write)
    (addr total off done : Nat) (buf : Array (BitVec 8)) :
    (Vm.transferLoop fuel v k addr total off done buf).2.2.2.script = v.script := by
  induction fuel generalizing v done buf with
  | zero => rfl
  | succ fuel ih =>
    unfold Vm.transferLoop
    split
    · rfl
    · dsimp only
      split
      · exact translationFault_script _ _ _
      · have hw : (k == .write) = false := by simpa using hk
        simp only [hw, Bool.false_eq_true, ↓reduceIte]
        split
        · exact read_script _ _ _ _
        · rw [ih]; exact read_script _ _ _ _

theorem transfer_script (v : Vm) {k : AccessKind} (hk : k ≠ .write) (addr total off done : Nat)
    (buf : Array (BitVec 8)) : (v.transfer k addr total off done buf).2.2.2.script = v.script := by
  unfold Vm.transfer
  split
  · simp only [Vm.report]; split <;> rfl
  · exact transferLoop_script _ _ hk _ _ _ _ _

theorem fetchChunk_script {ic ic' : ICache} {vm vm' : Vm} {a n : Nat}
    (h : fetchChunk ic vm a n = .ok (ic', vm')) : vm'.script = vm.script := by
  unfold fetchChunk at h
  dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · split at h
      · cases h; exact transfer_script _ (by decide) _ _ _ _ _
      · cases h
    · split at h
      · cases h
        exact transfer_script { vm with translationFaults := vm.translationFaults + 1 }
          (by decide) _ _ _ _ _
      · cases h

theorem foldChunks_script : ∀ (L : List (Nat × Nat)) {ic ic' : ICache} {vm vm' : Vm},
    L.foldlM (fun (acc : ICache × Vm) (ch : Nat × Nat) => fetchChunk acc.1 acc.2 ch.1 ch.2)
      (ic, vm) = .ok (ic', vm') → vm'.script = vm.script
  | [], _, _, _, _, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | x :: L, ic, ic', vm, vm', h => by
    simp only [List.foldlM_cons] at h
    cases hx : fetchChunk ic vm x.1 x.2 with
    | error e => rw [hx] at h; cases h
    | ok p =>
      rw [hx] at h
      obtain ⟨ic2, vm2⟩ := p
      exact (foldChunks_script L h).trans (fetchChunk_script hx)

/-- A fetch keeps the address space's script. -/
theorem fetch_script {ic ic' : ICache} {vm vm' : Vm} {pc : Nat} {w : Array (BitVec 32)}
    (h : fetch ic vm pc = .ok (w, ic', vm')) : vm'.script = vm.script := by
  unfold fetch at h
  split at h
  · rename_i ic2 vm2 hf
    cases h
    exact foldChunks_script _ hf
  · cases h

/-! ## One ALU step -/

variable {table : Nat → Option Cdna4.Form} {inp : Inputs}

/-- The machine step of `machine_step_region` keeps the address space's script. -/
theorem machine_step_region_script (hrel : ∀ k, inp.releases k = [])
    {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState c} {st : State c}
    (hst : (aluMachine c table).step b code s = .next t)
    (hs : withClocks inp st.cu.cursor st.slot.wave = s) (hiss : RjIsa.Step.issuable s = true)
    (hidle : Idle st) (hl : Loaded b code st) {u : State c}
    (hu : (MachineWave.machine c table inp).step b () st = .next u) :
    u.cu.mem.vm.script = st.cu.mem.vm.script := by
  change (match Wave.fetch b code s.pc with
    | some w => aluStep c table w s
    | none => .gap s) = _ at hst
  split at hst
  · rename_i w hw
    obtain ⟨k, hk, hpc, rfl⟩ := fetch_pc hl.fit hw
    obtain ⟨-, hpl⟩ := aluStep_next hst
    obtain ⟨⟨i, n, hd, -⟩, -⟩ := plainIssue_iff hpl
    have hpc' : st.slot.wave.pc.toNat = b.toNat + 4 * k := by
      rw [← withClocks_pc (inp := inp) st.cu.cursor, hs]; exact hpc
    obtain ⟨ic', vm', hf, -, -⟩ := fetch_loaded hl hk
    rw [← hpc'] at hf
    have hdc := Decode.decode_consumed (Decode.decode_eq_some.mpr hd)
    have hsz : (code.extract k code.size).size = code.size - k := by simp
    have hw' := window_take (b := b.toNat) (k := k) (n := n) rfl hl.words
      (by have := hdc.2.1; simp only [Decode.maxWords] at this; omega) (by omega)
    rw [← hpc'] at hw'
    rw [machine_step_alu_mem b hs hiss (hrel _) hidle hf hd hw' hst hu]
    exact fetch_script hf
  · cases hst

/-- **One ALU step next to memory instructions.** One issue-level step of a loaded region is one
machine step that keeps the page layout, the memory image, the address space's script and the
LDS. -/
theorem machine_step_alu_region (hrel : ∀ k, inp.releases k = [])
    {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState c} {st : State c}
    (hst : (aluMachine c table).step b code s = .next t)
    (hs : withClocks inp st.cu.cursor st.slot.wave = s) (hiss : RjIsa.Step.issuable s = true)
    (hidle : Idle st) (hl : Loaded b code st) :
    ∃ u, (MachineWave.machine c table inp).step b () st = .next u ∧
      withClocks inp u.cu.cursor u.slot.wave = t ∧ Idle u ∧ Loaded b code u ∧
      u.cu.mem.vm.layout = st.cu.mem.vm.layout ∧ u.cu.mem.vm.mem = st.cu.mem.vm.mem ∧
      u.cu.mem.vm.script = st.cu.mem.vm.script ∧ u.cu.mem.lds = st.cu.mem.lds := by
  obtain ⟨u, h1, h2, h3, h4, -, h6, h7⟩ := machine_step_region hrel hst hs hiss hidle hl
  exact ⟨u, h1, h2, h3, h4, h6, h7, machine_step_region_script hrel hst hs hiss hidle hl h1,
    machine_step_region_lds hrel hst hs hiss hidle hl h1⟩

end RjIsa.Logic.MachineLift
