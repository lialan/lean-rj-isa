-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Machine
import RjIsa.Verify.MachineCdna5Step

/-!
# The cdna5 machine's memory issue is `Mem.Cdna5.Issue`

`issue_eq`: `Mem.Cdna5.Issue.issue` (without the gfx1250 fields of its routed observations, `Ext`)
is the fetch, the machine's first memory step `Machine.Cdna5.memIssue` on the fetched window,
and the retry of a kept request (`finish`: `Mem.Cdna5.Issue.retry`, which `Machine.Cdna5.retryStep`
takes one step at a time). `tensor_issue_eq`: `Mem.Cdna5.TensorIssue.issue` is the fetch,
`Machine.Cdna5.tensorIssue` and the resumption of a kept transfer (`Mem.Cdna5.TensorIssue.retry`).
`boundary_eq`: the O1 issue boundary of a cdna5 memory instruction (`TensorIssue.issue` when the
instruction hands a tensor DMA request over, `Mem.Cdna5.Issue.handsOverTensor`, else
`Issue.issue`) is the fetch, the machine's memory issue `Machine.Cdna5.memIssueAll` and `finish`.
On the machine, a wave that can issue at a memory class steps to the first memory step's result
(`step_mem_done`, `step_mem_retained`).
-/

namespace RjIsa.Verify.MachineCdna5Mem

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem

variable {c : WaveConfig}

/-- The retry of a kept request (`Mem.Cdna5.Issue.retry`) or tensor DMA transfer
(`Mem.Cdna5.TensorIssue.retry`), `fuel` steps at most. -/
def retryOf (table : Nat → Option Exec.Cdna5.Form) (fuel : Nat) (s : WaveState c)
    (r : RetainedOf Machine.Cdna5.Pend) (m : MemSys) (t : Mem.Issue.Trace) :
    Except Gap (Mem.Issue.Done c) :=
  match r.pending with
  | .pipe f => Mem.Cdna5.Issue.retry table r.tokens r.issuePc fuel s f m t { step := true }
  | .tensor d => Mem.Cdna5.TensorIssue.retry table r.issuePc fuel s d m t

/-- What `Mem.Cdna5.Issue` and `Mem.Cdna5.TensorIssue` make of the machine's first memory step: a
finished issue, or the retry of the kept request (`Issue.retry`) or transfer
(`TensorIssue.retry`) with the body's allowances in front (`maxSteps` bounds the steps). -/
def finish (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat) :
    MemStepOf Machine.Cdna5.Pend c → Except Gap (Mem.Issue.Done c)
  | .done d => .ok d
  | .retained s r m t al =>
    (retryOf table (max 1 maxSteps - 1) s r m t).map fun d => { d with allow := al ++ d.allow }

theorem map_fst_pair {α β : Type} (x : Except Gap α) (e : β) :
    (x.map fun a => (a, e)).map Prod.fst = x := by
  cases x <;> rfl

theorem finish_withAllow (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat) (al : List Allow)
    (x : MemStepOf Machine.Cdna5.Pend c) :
    finish table maxSteps (Machine.Cdna5.withAllow al x) =
      (finish table maxSteps x).map fun d => { d with allow := al ++ d.allow } := by
  cases x with
  | done d => rfl
  | retained s r m t al' => exact (map_allow_append al al' _).symm

theorem bind_finish_map (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat) (al : List Allow)
    (x : Except Gap (MemStepOf Machine.Cdna5.Pend c)) :
    (x.bind (finish table maxSteps)).map (fun d => { d with allow := al ++ d.allow }) =
      (x.map (Machine.Cdna5.withAllow al)).bind (finish table maxSteps) := by
  cases x with
  | error g => rfl
  | ok x => exact (finish_withAllow table maxSteps al x).symm

/-- `Mem.Cdna5.Issue.issueRouted` is `issueRouted1` followed by the retry of a kept request. -/
theorem issueRouted_eq (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat)
    (vt : Option Variant) (pc size : BitVec 64) (s : WaveState c) (f : Mem.Cdna5.Pipe.Inflight)
    (t : Mem.Issue.Trace) (m : MemSys) :
    Mem.Cdna5.Issue.issueRouted table maxSteps vt pc size s f t m =
      (Machine.Cdna5.issueRouted1 vt pc size s f t m).bind (finish table maxSteps) := by
  unfold Mem.Cdna5.Issue.issueRouted Machine.Cdna5.issueRouted1
  dsimp only
  generalize Mem.Cdna5.Pipe.initiate _ _ _ = q
  obtain ⟨o, rj, f', m'⟩ := q
  dsimp only
  split
  · exact (map_allow_nil _).symm
  · split
    · generalize Mem.Cdna5.Pipe.complete _ _ _ = qc
      cases qc <;> rfl
    · cases rj with
      | none => rfl
      | some x => cases x <;> rfl

/-- `Mem.Cdna5.Issue.issueRequest` is `issueRequest1` followed by the retry of a kept request. -/
theorem issueRequest_eq (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat)
    (d : Decode.Cdna5.DecodedInst) (i : Exec.Cdna5.Inst) (pc size : BitVec 64) (s : WaveState c)
    (req : Mem.Cdna5.MemRequest) (m : MemSys) :
    (Mem.Cdna5.Issue.issueRequest table maxSteps d i pc size s req m).map Prod.fst =
      (Machine.Cdna5.issueRequest1 d i pc size s req m).bind (finish table maxSteps) := by
  unfold Mem.Cdna5.Issue.issueRequest Machine.Cdna5.issueRequest1
  cases req with
  | tensor _ => rfl
  | scalar q =>
    dsimp only
    rw [← issueRouted_eq]
    exact map_fst_pair _ _
  | global q =>
    dsimp only
    generalize Mem.Cdna5.Pipe.unmodeled _ _ = u
    cases u with
    | some w => rfl
    | none =>
      dsimp only
      generalize Mem.Cdna5.Pipe.routeVector _ _ _ _ _ = rv
      obtain ⟨st, nrm, sh, dds, pre, mv⟩ := rv
      dsimp only
      rw [← issueRouted_eq]
      exact map_fst_pair _ _
  | «local» q =>
    dsimp only
    generalize Mem.Cdna5.Pipe.unmodeled _ _ = u
    cases u with
    | some w => rfl
    | none =>
      dsimp only
      generalize Mem.Cdna5.Pipe.routeVector _ _ _ _ _ = rv
      obtain ⟨st, nrm, sh, dds, pre, mv⟩ := rv
      dsimp only
      rw [← issueRouted_eq]
      exact map_fst_pair _ _

theorem map_fst_allow {β : Type} (al : List Allow) (x : Except Gap (Mem.Issue.Done c × β)) :
    (x.map fun (dn, e) => ({ dn with allow := al ++ dn.allow }, e)).map Prod.fst =
      (x.map Prod.fst).map fun d => { d with allow := al ++ d.allow } := by
  cases x <;> rfl

/-- `Mem.Cdna5.Issue.issue` is the fetch, the machine's first memory step on the fetched window
and the retry of a kept request. -/
theorem issue_eq (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat) (s : WaveState c)
    (m : MemSys) :
    (Mem.Cdna5.Issue.issue c table maxSteps s m).map Prod.fst =
      (Machine.Cdna5.memIssue c table (m.vm.fetch s.pc.toNat).1 s
        { m with vm := (m.vm.fetch s.pc.toNat).2 }).bind (finish table maxSteps) := by
  unfold Mem.Cdna5.Issue.issue Machine.Cdna5.memIssue
  generalize m.vm.fetch s.pc.toNat = q
  obtain ⟨window, vm⟩ := q
  dsimp only
  cases Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features window with
  | error e => rfl
  | ok x =>
    obtain ⟨d, n⟩ := x
    dsimp only
    cases Step.Cdna5.wrongFamily c with
    | some g => rfl
    | none =>
      cases table (Step.Cdna5.instOfDecoded d).cls with
      | none => rfl
      | some f =>
        dsimp only
        generalize Step.Cdna5.executeLocked _ _ _ _ = el
        cases el with
        | error g => rfl
        | ok x =>
          obtain ⟨t, r⟩ := x
          dsimp only
          split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · generalize Mem.Cdna5.formRequest _ _ _ = fr
                cases fr with
                | none => rfl
                | some req =>
                  dsimp only
                  rw [map_fst_allow, issueRequest_eq, bind_finish_map]

/-- `Mem.Cdna5.TensorIssue.issue` is the fetch, the machine's first tensor DMA step on the fetched
window and the resumption of a kept transfer. -/
theorem tensor_issue_eq (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat) (s : WaveState c)
    (m : MemSys) :
    (Mem.Cdna5.TensorIssue.issue c table maxSteps s m).map Prod.fst =
      (Machine.Cdna5.tensorIssue c table (m.vm.fetch s.pc.toNat).1 s
        { m with vm := (m.vm.fetch s.pc.toNat).2 }).bind (finish table maxSteps) := by
  unfold Mem.Cdna5.TensorIssue.issue Machine.Cdna5.tensorIssue
  generalize m.vm.fetch s.pc.toNat = q
  obtain ⟨window, vm⟩ := q
  dsimp only
  cases Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features window with
  | error e => rfl
  | ok x =>
    obtain ⟨d, n⟩ := x
    dsimp only
    cases Step.Cdna5.wrongFamily c with
    | some g => rfl
    | none =>
      cases table (Step.Cdna5.instOfDecoded d).cls with
      | none => rfl
      | some f =>
        dsimp only
        generalize Step.Cdna5.executeLocked _ _ _ _ = el
        cases el with
        | error g => rfl
        | ok x =>
          obtain ⟨t, r⟩ := x
          dsimp only
          split
          · rfl
          · generalize Mem.Cdna5.formRequest _ _ _ = fr
            rcases fr with _ | ⟨q | q | q | q⟩
            · rfl
            · rfl
            · rfl
            · rfl
            · dsimp only
              split
              · rfl
              · generalize Mem.Cdna5.Tensor.resume _ _ = rr
                obtain ⟨dma, m'⟩ := rr
                dsimp only
                split
                · rfl
                · split
                  · exact map_fst_pair _ _
                  · rfl

/-- The machine's memory issue is `memIssue` on an instruction that hands no tensor DMA request
over. -/
theorem memIssueAll_of_not_tensor {table : Nat → Option Exec.Cdna5.Form} {w : Array (BitVec 32)}
    {s : WaveState c} (m : MemSys) (h : Machine.Cdna5.handsOverTensor c table w s = false) :
    Machine.Cdna5.memIssueAll c table w s m = Machine.Cdna5.memIssue c table w s m := by
  simp only [Machine.Cdna5.memIssueAll, h, Bool.false_eq_true, ↓reduceIte]

/-- The machine's memory issue is `tensorIssue` on an instruction that hands a tensor DMA request
over. -/
theorem memIssueAll_of_tensor {table : Nat → Option Exec.Cdna5.Form} {w : Array (BitVec 32)}
    {s : WaveState c} (m : MemSys) (h : Machine.Cdna5.handsOverTensor c table w s = true) :
    Machine.Cdna5.memIssueAll c table w s m = Machine.Cdna5.tensorIssue c table w s m := by
  simp only [Machine.Cdna5.memIssueAll, h, ↓reduceIte]

/-- On the fetched window, the machine's tensor test is the O1 boundary's. -/
theorem handsOverTensor_fetch (table : Nat → Option Exec.Cdna5.Form) (s : WaveState c)
    (m : MemSys) :
    Machine.Cdna5.handsOverTensor c table (m.vm.fetch s.pc.toNat).1 s =
      Mem.Cdna5.Issue.handsOverTensor c table s m := rfl

/-- The O1 issue boundary of a cdna5 memory instruction (`TensorIssue.issue` for a tensor DMA
hand-over, else `Issue.issue`, as `RjIsaTest.O1.Cdna5.Mem.issueVerdict` chooses) is the fetch,
the machine's memory issue `memIssueAll` on the fetched window and `finish`. -/
theorem boundary_eq (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat) (s : WaveState c)
    (m : MemSys) :
    (if Mem.Cdna5.Issue.handsOverTensor c table s m then
        (Mem.Cdna5.TensorIssue.issue c table maxSteps s m).map Prod.fst
      else (Mem.Cdna5.Issue.issue c table maxSteps s m).map Prod.fst) =
      (Machine.Cdna5.memIssueAll c table (m.vm.fetch s.pc.toNat).1 s
        { m with vm := (m.vm.fetch s.pc.toNat).2 }).bind (finish table maxSteps) := by
  rw [← handsOverTensor_fetch]
  cases h : Machine.Cdna5.handsOverTensor c table (m.vm.fetch s.pc.toNat).1 s
  · rw [memIssueAll_of_not_tensor _ h, ← issue_eq]
    rfl
  · rw [memIssueAll_of_tensor _ h, ← tensor_issue_eq]
    rfl

/-! ## The step of a memory class -/

variable {table : Nat → Option Exec.Cdna5.Form} {inp : Inputs} {st : Isa.cdna5.State c}
  {w : Array (BitVec 32)} {ic : ICache} {vm : Vm} {d : Decode.Cdna5.DecodedInst} {k : Nat}

/-- A memory issue that finishes in the step without cancelling the dispatch leaves its
post-state and memory, and the step is live. -/
theorem step_mem_done {dn : Mem.Issue.Done c}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hpend : st.slot.wave.trap.pendingMemoryTrap = .none)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hm : Machine.Cdna5.isMemClass d.cls = true)
    (hi : Machine.Cdna5.memIssueAll c table w st.slot.wave { st.cu.mem with vm } = .ok (.done dn))
    (hc : dn.fx.cancelled = false) :
    (Isa.cdna5.step table inp st).1.slot.wave = dn.post ∧ (Isa.cdna5.step table inp st).2 = .live ∧
      (Isa.cdna5.step table inp st).1.slot.retained = none ∧
      (Isa.cdna5.step table inp st).1.cu.mem = dn.mem := by
  rw [Isa.step_issue hh hrel hret hrun hp hsl]
  have hd' : Machine.Cdna5.decode w = .ok (d, k) := hd
  simp only [Isa.issue, MachineCdna5Step.preIssue_none st.slot hpend, hf, hd', hm, ↓reduceIte, hi,
    doneStatus, hc, Bool.false_eq_true]
  exact ⟨trivial, trivial, hret, trivial⟩

/-- A memory issue whose access is `unavailable` keeps the request; the step is live. -/
theorem step_mem_retained {s : WaveState c} {r : RetainedOf Machine.Cdna5.Pend} {m : MemSys}
    {t : Mem.Issue.Trace} {al : List Allow}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hpend : st.slot.wave.trap.pendingMemoryTrap = .none)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, k))
    (hm : Machine.Cdna5.isMemClass d.cls = true)
    (hi : Machine.Cdna5.memIssueAll c table w st.slot.wave { st.cu.mem with vm } =
      .ok (.retained s r m t al)) :
    (Isa.cdna5.step table inp st).1.slot.wave = s ∧ (Isa.cdna5.step table inp st).2 = .live ∧
      (Isa.cdna5.step table inp st).1.slot.retained = some r ∧
      (Isa.cdna5.step table inp st).1.cu.mem = m := by
  rw [Isa.step_issue hh hrel hret hrun hp hsl]
  have hd' : Machine.Cdna5.decode w = .ok (d, k) := hd
  simp only [Isa.issue, MachineCdna5Step.preIssue_none st.slot hpend, hf, hd', hm, ↓reduceIte, hi]
  exact ⟨trivial, trivial, trivial, trivial⟩

end RjIsa.Verify.MachineCdna5Mem
