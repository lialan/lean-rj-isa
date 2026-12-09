-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Step
import RjIsa.Verify.MemSys

/-!
# The machine against the issue paths it reuses

* Fetch: a fetch changes no backing byte (`fetch_mem`), so the window the machine decodes is the
  one `Vm.fetch` (the O1 issue boundary's fetch) reads at the same PC (`fetch_window`): the
  instruction cache decides only which backing reads and faults a fetch makes, never which
  instruction runs (the self-modifying-code assumption, `RjIsa.Machine.State`).
* Memory issue: `Mem.Issue.issue` is the machine's first memory step (`memIssue` on the fetched
  window) followed, for a retained request, by `Mem.Issue.retry` (`issue_eq`, through
  `issueRequest_eq`); one more step of `Mem.Issue.retry` is one `retryStep` (`retry_succ`).
* ALU issue: `aluIssue_of_done` (`RjIsa.Machine.Issue`); with the clock streams,
  `aluIssue_of_issueEnv`: where `Step.issueEnv` issues, the machine issues alike and moves the
  clock cursor alike.
* `step()`: a halted wave stays halted (`step_halted`); a wave that can issue issues
  (`step_issue`); the ALU and control path (`step_alu`), a finished memory issue
  (`step_mem_done`), a retained one (`step_mem_retained`), and the retry of a retained request
  that keeps waiting (`step_retry_waiting`).
-/

namespace RjIsa.Machine

open RjIsa.Exec RjIsa.Exec.Cdna4 RjIsa.Mem RjIsa.Verify.MemSys

variable {c : WaveConfig}

/-! ## Fetch -/

theorem read_mem (v : Vm) (a n : Nat) (k : AccessKind) : (v.read a n k).2.2.mem = v.mem := by
  unfold Vm.read
  split
  · rfl
  · simp only [Vm.push_mem]
    split <;> simp [Vm.touch_mem, Vm.admit_mem]

theorem translationFault_mem (v : Vm) (a : Nat) (k : AccessKind) :
    (v.translationFault a k).mem = v.mem := by
  simp only [Vm.translationFault, Vm.report]
  split <;> rfl

/-- A transfer that is not a write changes no backing byte. -/
theorem transferLoop_mem (fuel : Nat) (v : Vm) {k : AccessKind} (hk : k ≠ .write)
    (addr total off done : Nat) (buf : Array (BitVec 8)) :
    (Vm.transferLoop fuel v k addr total off done buf).2.2.2.mem = v.mem := by
  induction fuel generalizing v done buf with
  | zero => rfl
  | succ fuel ih =>
    unfold Vm.transferLoop
    split
    · rfl
    · dsimp only
      split
      · exact translationFault_mem _ _ _
      · have hw : (k == .write) = false := by simpa using hk
        simp only [hw, Bool.false_eq_true, ↓reduceIte]
        split
        · exact read_mem _ _ _ _
        · rw [ih]; exact read_mem _ _ _ _

theorem transfer_mem (v : Vm) {k : AccessKind} (hk : k ≠ .write) (addr total off done : Nat)
    (buf : Array (BitVec 8)) : (v.transfer k addr total off done buf).2.2.2.mem = v.mem := by
  unfold Vm.transfer
  split
  · simp only [Vm.report]; split <;> rfl
  · exact transferLoop_mem _ _ hk _ _ _ _ _

theorem fetchChunk_mem {ic ic' : ICache} {vm vm' : Vm} {a n : Nat}
    (h : fetchChunk ic vm a n = .ok (ic', vm')) : vm'.mem = vm.mem := by
  unfold fetchChunk at h
  dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · split at h
      · cases h; exact transfer_mem _ (by decide) _ _ _ _ _
      · cases h
    · split at h
      · cases h
        exact transfer_mem { vm with translationFaults := vm.translationFaults + 1 } (by decide)
          _ _ _ _ _
      · cases h

theorem foldChunks_mem : ∀ (L : List (Nat × Nat)) {ic ic' : ICache} {vm vm' : Vm},
    L.foldlM (fun (acc : ICache × Vm) (ch : Nat × Nat) => fetchChunk acc.1 acc.2 ch.1 ch.2)
      (ic, vm) = .ok (ic', vm') → vm'.mem = vm.mem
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
      exact (foldChunks_mem L h).trans (fetchChunk_mem hx)

/-- A fetch changes no backing byte, and the window is the backing's. -/
theorem fetch_mem {ic ic' : ICache} {vm vm' : Vm} {pc : Nat} {w : Array (BitVec 32)}
    (h : fetch ic vm pc = .ok (w, ic', vm')) : vm'.mem = vm.mem ∧ w = window vm pc := by
  unfold fetch at h
  split at h
  · rename_i ic2 vm2 hf
    cases h
    have hm : vm'.mem = vm.mem := foldChunks_mem _ hf
    exact ⟨hm, by simp only [window, hm]⟩
  · cases h

theorem window_of_mem {v v' : Vm} (h : v'.mem = v.mem) (pc : Nat) : window v' pc = window v pc := by
  simp only [window, h]

/-- `Vm.fetch` reads the window from the backing and changes no byte of it. -/
theorem vmFetch_eq (v : Vm) (pc : Nat) :
    (v.fetch pc).1 = window v pc ∧ (v.fetch pc).2.mem = v.mem := by
  have h : ∀ (L : List Nat) (w : Vm), (L.foldl (fun v l =>
      if v.lines.contains l then v else { v with lines := l :: v.lines, fetches := v.fetches + 1 })
      w).mem = w.mem := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons x L ih => intro w; simp only [List.foldl_cons]; rw [ih]; split <;> rfl
  refine ⟨?_, h _ _⟩
  simp only [Vm.fetch, window, h]

/-- The window the machine decodes is the one `Vm.fetch` reads at the same PC. -/
theorem fetch_window {ic ic' : ICache} {vm vm' : Vm} {pc : Nat} {w : Array (BitVec 32)}
    (h : fetch ic vm pc = .ok (w, ic', vm')) : w = (vm.fetch pc).1 := by
  rw [(fetch_mem h).2, (vmFetch_eq vm pc).1]

/-! ## Memory issue -/

/-- What `Mem.Issue` makes of the machine's first memory step: a finished issue, or the retry of
the retained request with the body's allowances in front (`maxSteps` bounds the steps). -/
def MemStep.finish (table : Nat → Option Form) (maxSteps : Nat) :
    MemStep c → Except Gap (Issue.Done c)
  | .done d => .ok d
  | .retained s r m t al =>
    (Issue.retry table r.tokens r.issuePc (max 1 maxSteps - 1) s r.pending m t { step := true }).map
      fun d => { d with allow := al ++ d.allow }

theorem map_allow_nil (x : Except Gap (Issue.Done c)) :
    x.map (fun d => { d with allow := [] ++ d.allow }) = x := by
  cases x with
  | error g => rfl
  | ok d => cases d; simp [Except.map]

theorem map_allow_append (al al' : List Allow) (x : Except Gap (Issue.Done c)) :
    (x.map fun d => { d with allow := al' ++ d.allow }).map
        (fun d => { d with allow := al ++ d.allow }) =
      x.map fun d => { d with allow := (al ++ al') ++ d.allow } := by
  cases x with
  | error g => rfl
  | ok d => simp [Except.map, List.append_assoc]

/-- `Mem.Issue.issueRequest` is `issueRequest1` followed by the retry of a retained request. -/
theorem issueRequest_eq (table : Nat → Option Form) (maxSteps : Nat) (i : Decode.DecodedInst)
    (pc size : BitVec 64) (s : WaveState c) (req : MemRequest) (m : MemSys) :
    Issue.issueRequest table maxSteps i pc size s req m =
      (issueRequest1 i pc size s req m).bind (MemStep.finish table maxSteps) := by
  unfold Issue.issueRequest issueRequest1
  cases req <;> dsimp only <;> generalize Issue.initiate _ _ _ = q <;>
    obtain ⟨o, rj, p', m'⟩ := q <;>
    dsimp only <;> split
  all_goals first
    | exact (map_allow_nil _).symm
    | split
      · generalize Issue.complete _ _ _ = qc
        cases qc <;> rfl
      · cases rj with
        | none => rfl
        | some x => cases x <;> rfl

theorem MemStep.finish_withAllow (table : Nat → Option Form) (maxSteps : Nat) (al : List Allow)
    (x : MemStep c) :
    (MemStep.withAllow al x).finish table maxSteps =
      (x.finish table maxSteps).map fun d => { d with allow := al ++ d.allow } := by
  cases x with
  | done d => rfl
  | retained s r m t al' => exact (map_allow_append al al' _).symm

theorem bind_finish_map (table : Nat → Option Form) (maxSteps : Nat) (al : List Allow)
    (x : Except Gap (MemStep c)) :
    (x.bind (MemStep.finish table maxSteps)).map (fun d => { d with allow := al ++ d.allow }) =
      (x.map (MemStep.withAllow al)).bind (MemStep.finish table maxSteps) := by
  cases x with
  | error g => rfl
  | ok x => exact (MemStep.finish_withAllow table maxSteps al x).symm

/-- `Mem.Issue.issue` is the fetch, the machine's first memory step on the fetched window and the
retry of a retained request. -/
theorem issue_eq (table : Nat → Option Form) (maxSteps : Nat) (s : WaveState c) (m : MemSys) :
    Issue.issue c table maxSteps s m =
      (memIssue c table (m.vm.fetch s.pc.toNat).1 s { m with vm := (m.vm.fetch s.pc.toNat).2 }).bind
        (MemStep.finish table maxSteps) := by
  unfold Issue.issue memIssue
  generalize m.vm.fetch s.pc.toNat = q
  obtain ⟨window, vm⟩ := q
  dsimp only
  cases Decode.decodeWindow window with
  | error e => rfl
  | ok x =>
    obtain ⟨i, n⟩ := x
    dsimp only
    cases table i.cls with
    | none => rfl
    | some f =>
      dsimp only
      split
      · rfl
      · generalize runBody _ _ = rb
        cases rb with
        | error g => rfl
        | ok x =>
          obtain ⟨t, r⟩ := x
          dsimp only
          split
          · rfl
          · split
            · rfl
            · cases r.mem.map (RjIsa.Glue.Mem.qualifyMemRequest c) with
              | none => rfl
              | some req =>
                refine Eq.trans ?_ (bind_finish_map table maxSteps r.allow _)
                exact congrArg (Except.map fun d => { d with allow := r.allow ++ d.allow })
                  (issueRequest_eq _ _ _ _ _ _ _ _)

/-- One more step of `Mem.Issue.retry` is one `retryStep`, then the rest of the retry, the next
instruction's issue, or the terminal fault. -/
theorem retry_succ (table : Nat → Option Form) (tokens : List WaitCounterType) (issuePc : BitVec 64)
    (fuel : Nat) (s : WaveState c) (p : Pending) (m : MemSys) (t : Issue.Trace) (fx0 : Effects) :
    Issue.retry table tokens issuePc (fuel + 1) s p m t fx0 =
      match retryStep tokens issuePc s p m t fx0 with
      | .error g => .error g
      | .ok (.waiting p m) =>
        Issue.retry table tokens issuePc fuel s p m
          { t with steps := t.steps.push (Issue.stepOf true s) } fx0
      | .ok (.completed s m) =>
        match Issue.issueNext table s (Issue.stamp s m) with
        | .error g => .error { reason := s!"after the retried access: {g.reason}" }
        | .ok (u, fx, allow, m) =>
          .ok { post := u, fx := fx0, allow, mem := m,
                trace := { t with steps := t.steps.push (Issue.stepOf fx.step u) } }
      | .ok (.failed d) => .ok d := by
  rw [Issue.retry]
  unfold retryStep
  generalize Issue.initiate s p (Issue.stamp s m) = q
  obtain ⟨o, rj, p', m'⟩ := q
  dsimp only
  split
  · rfl
  · split
    · generalize Issue.complete s p' m' = qc
      cases qc <;> rfl
    · cases rj with
      | none => rfl
      | some x => cases x <;> rfl

/-! ## ALU issue -/

/-- Where `Step.issueEnv` issues, the machine's ALU issue (on the wave with the inputs' clocks,
`withClocks`) issues alike, and the step advances the clock cursor as `issueEnv` does. -/
theorem aluIssue_of_issueEnv {inp : Inputs} {table : Nat → Option Form} {k k' : EnvCursor}
    {w : Array (BitVec 32)} {s t : WaveState c} {fx : Effects} {al : List Allow}
    (h : RjIsa.Step.issueEnv c inp.env k w s table = (.done t fx al, k')) :
    aluIssue c w (withClocks inp k s) table = .done t fx al ∧
      k' = { k with shaderCycles := k.shaderCycles + (RjIsa.Step.clockReads fx.events).1,
                    realtime := k.realtime + (RjIsa.Step.clockReads fx.events).2 } := by
  unfold RjIsa.Step.issueEnv at h
  dsimp only at h
  split at h
  · rename_i t' fx' al' hi
    simp only [Prod.mk.injEq, Outcome.done.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    exact ⟨aluIssue_of_done hi, rfl⟩
  · simp at h

/-! ## `step()` -/

variable {table : Nat → Option Form} {inp : Inputs} {st : State c}

/-- A halted wave stays halted; the step only counts. -/
theorem step_halted (h : st.slot.wave.isHalted = true) : (step table inp st).2 = .halted := by
  simp [step, h]

/-- The step of a wave that can issue: not halted, no completions this step, no retained request,
RUNNING, not paused and not sleeping. -/
theorem step_issue (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0) :
    step table inp st =
      match issue table inp st.cu.steps st.slot
          { st.cu with steps := st.cu.steps + 1, cycle := st.cu.cycle + 1 } with
      | .error g => (st, .gap g)
      | .ok (sl, cu, s) => ({ slot := sl, cu }, s) := by
  obtain ⟨⟨w, r, can, obs⟩, cu⟩ := st
  dsimp only at hh hrel hret hrun hp hsl
  subst hret
  have hu : updateWave (inp.barrier cu.steps) w = w := by simp [updateWave, hrun]
  simp only [step, hh, hrel, List.foldl_nil, Bool.false_eq_true, ↓reduceIte, tick,
    Status.isLive, Bool.not_true, hu, hrun, hp, hsl, beq_self_eq_true, Bool.not_false,
    Bool.and_self, bne_self_eq_false]
  rfl

/-- The ALU and control path: a fetched window of a class that is not a memory class, whose issue
(on the wave with the clocks read from the inputs) neither cancels nor halts, leaves the issued
state, and the step is live. -/
theorem step_alu {w : Array (BitVec 32)} {ic : ICache} {vm : Vm} {i : Decode.DecodedInst} {n : Nat}
    {t : WaveState c} {fx : Effects} {al : List Allow}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hm : isMemClass i.cls = false)
    (ha : aluIssue c w (withClocks inp st.cu.cursor st.slot.wave) table = .done t fx al)
    (hc : fx.cancelled = false) (hhalt : fx.halted = false) :
    (step table inp st).1.slot.wave = t ∧ (step table inp st).2 = .live ∧
      (step table inp st).1.slot.retained = none ∧
      (step table inp st).1.slot.obs.trapEntries = st.slot.obs.trapEntries + fx.trapEntries := by
  rw [step_issue hh hrel hret hrun hp hsl]
  simp only [issue, hf, hd, hm, Bool.false_eq_true, ↓reduceIte, ha, hc, hhalt]
  refine ⟨trivial, trivial, hret, ?_⟩
  split <;> rfl

/-- A memory issue that finishes in the step without cancelling the dispatch leaves its
post-state, and the step is live. -/
theorem step_mem_done {w : Array (BitVec 32)} {ic : ICache} {vm : Vm} {i : Decode.DecodedInst}
    {n : Nat} {d : Issue.Done c}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hm : isMemClass i.cls = true)
    (hi : memIssue c table w st.slot.wave { st.cu.mem with vm } = .ok (.done d))
    (hc : d.fx.cancelled = false) :
    (step table inp st).1.slot.wave = d.post ∧ (step table inp st).2 = .live ∧
      (step table inp st).1.slot.retained = none ∧ (step table inp st).1.cu.mem = d.mem ∧
      (step table inp st).1.slot.obs.trapEntries = st.slot.obs.trapEntries := by
  rw [step_issue hh hrel hret hrun hp hsl]
  simp only [issue, hf, hd, hm, ↓reduceIte, hi, doneStatus, hc, Bool.false_eq_true]
  refine ⟨trivial, trivial, hret, trivial, ?_⟩
  split <;> rfl

/-- A memory issue whose access is `unavailable` retains the request; the step is live. -/
theorem step_mem_retained {w : Array (BitVec 32)} {ic : ICache} {vm : Vm} {i : Decode.DecodedInst}
    {n : Nat} {s : WaveState c} {r : Retained} {m : MemSys} {t : Issue.Trace} {al : List Allow}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = none) (hrun : st.slot.wave.run = .running)
    (hp : st.slot.wave.debugPaused = false) (hsl : st.slot.wave.sleep.cycles = 0)
    (hf : fetch st.cu.icache st.cu.mem.vm st.slot.wave.pc.toNat = .ok (w, ic, vm))
    (hd : Decode.decodeWindow w = .ok (i, n)) (hm : isMemClass i.cls = true)
    (hi : memIssue c table w st.slot.wave { st.cu.mem with vm } = .ok (.retained s r m t al)) :
    (step table inp st).1.slot.wave = s ∧ (step table inp st).2 = .live ∧
      (step table inp st).1.slot.retained = some r ∧ (step table inp st).1.cu.mem = m ∧
      (step table inp st).1.slot.obs.trapEntries = st.slot.obs.trapEntries := by
  rw [step_issue hh hrel hret hrun hp hsl]
  simp only [issue, hf, hd, hm, ↓reduceIte, hi]
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  split <;> rfl

/-- A retained request that is still `unavailable` keeps the wave waiting in `vmRetry`: the step
changes only the request's progress and the memory. -/
theorem step_retry_waiting {r : Retained} {p : Pending} {m : MemSys}
    (hh : st.slot.wave.isHalted = false) (hrel : inp.releases st.cu.steps = [])
    (hret : st.slot.retained = some r) (hrun : st.slot.wave.run = .vmRetry)
    (hr : retryStep r.tokens r.issuePc st.slot.wave r.pending st.cu.mem {} {} =
      .ok (.waiting p m)) :
    (step table inp st).1.slot.wave = st.slot.wave ∧ (step table inp st).2 = .live ∧
      (step table inp st).1.slot.retained = some { r with pending := p } ∧
      (step table inp st).1.cu.mem = m := by
  have hu : updateWave (inp.barrier st.cu.steps) st.slot.wave = st.slot.wave := by
    simp [updateWave, hrun]
  simp only [step, hh, hrel, List.foldl_nil, Bool.false_eq_true, ↓reduceIte, tick, hret, hr,
    Status.isLive, hu, hrun]
  simp

end RjIsa.Machine
