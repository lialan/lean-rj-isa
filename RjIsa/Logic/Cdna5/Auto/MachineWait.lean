-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MachineLiftWait
import RjIsa.Logic.Cdna5.Auto.MachineRel
import RjIsa.Logic.Cdna5.Auto.Wait

/-!
# Automated gfx1250 region proofs: the machine lift of regions that wait

The V5 theorem of two programs that wait (`equiv_of_progsW`) is stated from `ReadyW T`, so its
machine counterparts take `MPre (ReadyW T)` in place of `MPre Ready`:

* `MEquivW`, `liftW`: `Examples.Cdna5.Machine.MEquiv` and `lift` (inputs that complete no wait
  counter) over `ReadyW T`;
* `MEquivRelW`, `mequiv_of_progsW`: `mequiv_of_progs` (memory in flight at the entry completing
  at any step) for programs that wait, through `Logic.Cdna5.Equiv.liftRelW`. A completion
  changes the counters, which a wait reads, so the precondition `MPreW` adds `RelDec`: no
  completion of the inputs from the entry step on raises a counter above its entry value (none
  completes a counter at zero, which `WaitCounters.decrement` wraps to 255). The counters then
  only decrease, and counters below ones that satisfy the targets satisfy them
  (`satisfied_mono`). `RelDec` cannot hold for every input (inputs that complete a counter at
  every step wrap it), so the theorem takes inputs for which some entry step and counters satisfy
  it (`hq`); every input that completes finitely many counters does, and so do inputs that
  complete none (`relDec_quiet`).

`waitSafe_prog` is `waitBlind_prog` for `ProgOkW`: from a state whose counters satisfy the
targets, a step is the step with any other counters that satisfy them (the family lemmas hold on
every `Ready` state; a wait continues on both).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

open RjIsa RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Operand (Write)

/-! ## Inputs that complete no wait counter -/

/-- A V5 equivalence of two regions that wait on the gfx1250 wave machine
(`Examples.Cdna5.Machine.MEquiv` over `ReadyW T`). -/
abbrev MEquivW (inp : RjIsa.Machine.Inputs) (T : List WaitTarget) (cs : List Cell)
    (b₁ : BitVec 64) (c₁ : Array (BitVec 32)) (b₂ : BitVec 64) (c₂ : Array (BitVec 32)) : Prop :=
  Equiv (Logic.Cdna5.mmachine cfg Exec.Table.forms5 inp) (Logic.Cdna5.MPre (ReadyW T) b₁ c₁ b₂ c₂)
    (Logic.Cdna5.mobs (obs cs))
    (Logic.Cdna5.mregion b₁ c₁.size (Logic.Cdna5.MPre (ReadyW T) b₁ c₁ b₂ c₂))
    (Logic.Cdna5.mregion b₂ c₂.size (Logic.Cdna5.MPre (ReadyW T) b₁ c₁ b₂ c₂))

/-- A `Ready` wave with zero counters that is not sleeping. -/
theorem readyW_idle_sat (T : List WaitTarget) :
    ∃ s : WaveState cfg, ReadyW T s ∧ s.sleep.cycles = 0 := by
  obtain ⟨s, hs, hsl⟩ := Examples.Cdna5.Machine.ready_idle_sat
  exact ⟨{ s with wait := {} }, ⟨ready_wait hs {}, waitsOk_zero T⟩, hsl⟩

/-- **The gfx1250 V5 lift of regions that wait** (`Examples.Cdna5.Machine.lift` over
`ReadyW T`): inputs that complete no wait counter. -/
theorem liftW {inp : RjIsa.Machine.Inputs} (hrel : ∀ k, inp.releases k = []) {T : List WaitTarget}
    {cs : List Cell} {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)}
    (hp : Examples.Cdna5.Machine.Placed b₁ c₁.size b₂ c₂.size)
    (h : Equiv (aluMachine cfg) (ReadyW T) (obs cs) (regionW T b₁ c₁) (regionW T b₂ c₂)) :
    MEquivW inp T cs b₁ c₁ b₂ c₂ := by
  obtain ⟨s, hs, hsl⟩ := readyW_idle_sat T
  exact Logic.Cdna5.Equiv.lift (pre := ReadyW T) (obs := obs cs) hrel
    (fun _ _ h => ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4⟩, h.2⟩) (fun _ h => h.1.1) (fun _ _ _ => Iff.rfl)
    (Logic.Cdna5.mpre_sat hs hsl hs.1.pend hp.fit₁ hp.fit₂ hp.apart) h

/-! ## Completions -/

/-- The machine precondition of two lifted regions that wait, with completions: `MPre (ReadyW T)`,
and no completion of the inputs from the state's step on raises a counter above its value at the
entry (`RelDec`). -/
def MPreW (inp : RjIsa.Machine.Inputs) (T : List WaitTarget) (b₁ : BitVec 64)
    (c₁ : Array (BitVec 32)) (b₂ : BitVec 64) (c₂ : Array (BitVec 32))
    (st : RjIsa.Machine.Isa.cdna5.State cfg) : Prop :=
  Logic.Cdna5.MPre (ReadyW T) b₁ c₁ b₂ c₂ st ∧ Logic.Cdna5.RelDec inp st.cu.steps st.slot.wave.wait

/-- A V5 equivalence of two regions that wait on the gfx1250 wave machine, with completions. -/
abbrev MEquivRelW (inp : RjIsa.Machine.Inputs) (T : List WaitTarget) (cs : List Cell)
    (b₁ : BitVec 64) (c₁ : Array (BitVec 32)) (b₂ : BitVec 64) (c₂ : Array (BitVec 32)) : Prop :=
  Equiv (Logic.Cdna5.mmachine cfg Exec.Table.forms5 inp) (MPreW inp T b₁ c₁ b₂ c₂)
    (Logic.Cdna5.mobs (obs cs)) (Logic.Cdna5.mregion b₁ c₁.size (MPreW inp T b₁ c₁ b₂ c₂))
    (Logic.Cdna5.mregion b₂ c₂.size (MPreW inp T b₁ c₁ b₂ c₂))

/-- Counters below counters that satisfy the targets satisfy them. -/
theorem waitsOk_mono {T : List WaitTarget} {x w : WaitCounters} (h : Logic.Cdna5.CntLe x w)
    (hw : waitsOk T w = true) : waitsOk T x = true :=
  List.all_eq_true.2 fun _ ht => Logic.Cdna5.satisfied_mono h (satisfied_of_waitsOk hw ht)

theorem cntLe_refl (w : WaitCounters) : Logic.Cdna5.CntLe w w := by
  simp only [Logic.Cdna5.CntLe, Nat.le_refl, and_self]

/-- Inputs that complete no wait counter keep every counter. -/
theorem relDec_quiet {inp : RjIsa.Machine.Inputs} (hrel : ∀ k, inp.releases k = []) (n : Nat)
    (w : WaitCounters) : Logic.Cdna5.RelDec inp n w := by
  intro j
  induction j generalizing n with
  | zero => exact cntLe_refl w
  | succ j ih =>
    show Logic.Cdna5.CntLe (Logic.Cdna5.relFold inp (n + 1) j
      ((inp.releases n).foldl WaitCounters.decrement w)) w
    rw [hrel n]
    exact ih (n + 1)

theorem postW_wait (s : WaveState cfg) (x : WaitCounters) (ws : List Write) (n : Nat)
    (g : Option WaitTarget) : postW { s with wait := x } ws n g = { postW s ws n g with wait := x } := by
  cases g with
  | none => exact issuePost_wait s x ws n
  | some t =>
    show { issuePost { s with wait := x } ws n with waitTarget := t } = _
    rw [issuePost_wait]
    rfl

/-- The steps of a covering waiting program from a state at an instruction start or the end whose
counters satisfy the targets `T`: the step is an instruction's issue to such a state at the next
start or the end, and from the state with other counters that satisfy `T` it is the same issue
with those counters. -/
theorem progOkW_steps {b : BitVec 64} {code : Array (BitVec 32)} {T : List WaitTarget}
    (hs : code.size < 2 ^ 32) :
    ∀ (P : Prog) (G : List (Option WaitTarget)) (k : Nat), ProgOkW b code k P G → ProgWF P →
      (∀ t ∈ targets G, t ∈ T) → ∀ k₀ ∈ wordsOf k P,
      ∀ s t, ReadyW T s → s.pc = b + BitVec.ofNat 64 (4 * k₀) →
        (aluMachine cfg).step b code s = .next t →
        ReadyW T t ∧ (∃ k₁ ∈ wordsOf k P, t.pc = b + BitVec.ofNat 64 (4 * k₁)) ∧
          ∀ x, waitsOk T x = true →
            (aluMachine cfg).step b code { s with wait := x } = .next { t with wait := x }
  | [], [], k, hP, _, _, k₀, hk₀, s, t, _, hpc, hst => by
    have hk : k = code.size := hP
    have hk₀' : k₀ = k := List.mem_singleton.1 hk₀
    subst hk₀' hk
    have hf : Wave.fetch b code s.pc = none := by rw [hpc]; exact fetch_past_end b code hs
    have hg : (aluMachine cfg).step b code s = .gap s := by
      change (match Wave.fetch b code s.pc with
        | some w => aluStep cfg Exec.Table.forms5 w s
        | none => .gap s) = _
      rw [hf]
    rw [hg] at hst
    cases hst
  | [], _ :: _, _, hP, _, _, _, _, _, _, _, _, _ => (hP : False).elim
  | _ :: _, [], _, hP, _, _, _, _, _, _, _, _, _ => (hP : False).elim
  | (n, W) :: P, g :: G, k, ⟨⟨_, hI⟩, hP⟩, ⟨hw, hwP⟩, hT, k₀, hk₀, s, t, hr, hpc, hst => by
    have hg : ∀ x, waitsOk T x = true → (g.all fun t => t.satisfied x) = true := fun x hx =>
      waitsOk_head (waitsOk_of_sub hx hT)
    rcases List.mem_cons.1 hk₀ with rfl | hk₀
    · obtain ⟨hpl, he⟩ := hI s hr.ready (hg _ hr.waits) hpc
      rw [he] at hst
      obtain rfl := RjIsa.Logic.Step.next.inj hst
      refine ⟨⟨ready_postW n g hr.ready hpl, by rw [wait_postW]; exact hr.waits⟩,
        ⟨k₀ + n, List.mem_cons_of_mem _ (mem_wordsOf_self _ _), pc_postW b _ n g hpc⟩,
        fun x hx => ?_⟩
      obtain ⟨-, he'⟩ := hI { s with wait := x } (ready_wait hr.ready x) (hg x hx) hpc
      rw [he', hw s x, postW_wait]
    · obtain ⟨h1, ⟨k₁, hk₁, h2⟩, h3⟩ :=
        progOkW_steps hs P G (k + n) hP hwP (targets_cons_sub hT) k₀ hk₀ s t hr hpc hst
      exact ⟨h1, ⟨k₁, List.mem_cons_of_mem _ hk₁, h2⟩, h3⟩

/-- The run invariant of a waiting program at `b`: `ReadyW T`, the PC at an instruction start or
the end. -/
def ProgJW (b : BitVec 64) (T : List WaitTarget) (P : Prog) (s : WaveState cfg) : Prop :=
  ReadyW T s ∧ ∃ k₀ ∈ wordsOf 0 P, s.pc = b + BitVec.ofNat 64 (4 * k₀)

/-- **A generated waiting program's steps depend on the counters only through its targets.** -/
theorem waitSafe_prog {b : BitVec 64} {code : Array (BitVec 32)} {P : Prog}
    {G : List (Option WaitTarget)} {T : List WaitTarget} (hs : code.size < 2 ^ 32)
    (hp : ProgOkW b code 0 P G) (hw : ProgWF P) (hT : ∀ t ∈ targets G, t ∈ T) :
    Logic.Cdna5.WaitSafe Exec.Table.forms5 b code (ProgJW b T P) (fun x => waitsOk T x = true)
    where
  step s t h hst := by
    obtain ⟨k₀, hk, hpc⟩ := h.2
    obtain ⟨h1, h2, -⟩ := progOkW_steps hs P G 0 hp hw hT k₀ hk s t h.1 hpc hst
    exact ⟨h1, h2⟩
  comm s t x h hx hst := by
    obtain ⟨k₀, hk, hpc⟩ := h.2
    exact (progOkW_steps hs P G 0 hp hw hT k₀ hk s t h.1 hpc hst).2.2 x hx

/-- Entering a waiting program's region from a `ReadyW` state meets its invariant. -/
theorem progJW_entry (b : BitVec 64) (P : Prog) {T : List WaitTarget} {w : WaveState cfg}
    (h : ReadyW T w) : ProgJW b T P { w with pc := b } :=
  ⟨⟨⟨h.1.1, h.1.2, h.1.3, h.1.4⟩, h.2⟩, 0, mem_wordsOf_self 0 P, by simp⟩

/-- **V5 of two generated waiting programs on the gfx1250 wave machine, with completions**: the
memory operations in flight at the entry may complete at any step, provided no completion
raises a counter above its entry value (`MPreW`); `hq`: the inputs admit such an entry. -/
theorem mequiv_of_progsW {inp : RjIsa.Machine.Inputs} {cs : List Cell} {b₁ b₂ : BitVec 64}
    {c₁ c₂ : Array (BitVec 32)} {P₁ P₂ : Prog} {G₁ G₂ : List (Option WaitTarget)}
    {T : List WaitTarget}
    (hp : Examples.Cdna5.Machine.Placed b₁ c₁.size b₂ c₂.size)
    (hs₁ : c₁.size < 2 ^ 32) (hs₂ : c₂.size < 2 ^ 32)
    (hp₁ : ProgOkW b₁ c₁ 0 P₁ G₁) (hp₂ : ProgOkW b₂ c₂ 0 P₂ G₂) (hw₁ : ProgWF P₁)
    (hw₂ : ProgWF P₂) (hT : (∀ t ∈ targets G₁, t ∈ T) ∧ (∀ t ∈ targets G₂, t ∈ T))
    (hq : ∃ n w, waitsOk T w = true ∧ Logic.Cdna5.RelDec inp n w)
    (h : Equiv (aluMachine cfg) (ReadyW T) (obs cs) (regionW T b₁ c₁) (regionW T b₂ c₂)) :
    MEquivRelW inp T cs b₁ c₁ b₂ c₂ := by
  obtain ⟨n, w, hw, hd⟩ := hq
  obtain ⟨s, hs, hsl⟩ := Examples.Cdna5.Machine.ready_idle_sat
  obtain ⟨st, ⟨hr, hwe⟩, hidle, hl₁, hl₂⟩ :=
    Logic.Cdna5.mpre_sat (pre := fun v => ReadyW T v ∧ v.wait = w) (w := { s with wait := w })
      ⟨⟨ready_wait hs w, hw⟩, rfl⟩ hsl hs.pend hp.fit₁ hp.fit₂ hp.apart
  have hsat : ∃ st, MPreW inp T b₁ c₁ b₂ c₂ st := by
    refine ⟨{ st with cu := { st.cu with steps := n } },
      ⟨hr, ⟨hidle.1, hidle.2, hidle.3⟩, hl₁.of_vm rfl rfl, hl₂.of_vm rfl rfl⟩, ?_⟩
    show Logic.Cdna5.RelDec inp n st.slot.wave.wait
    rw [hwe]
    exact hd
  exact Logic.Cdna5.Equiv.liftRelW (pre := ReadyW T) (obs := obs cs)
    (Q := fun x => waitsOk T x = true)
    (waitSafe_prog hs₁ hp₁ hw₁ hT.1) (waitSafe_prog hs₂ hp₂ hw₂ hT.2)
    (fun _ h => progJW_entry _ _ h) (fun _ h => progJW_entry _ _ h)
    (fun _ _ h => ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4⟩, h.2⟩) (fun _ h => h.1.1) (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl)
    (fun _ h => ⟨h.1, Logic.Cdna5.relIn_of_relDec (fun _ hx hT' => waitsOk_mono hx hT') h.2
      h.1.1.2⟩)
    hsat h

end RjIsa.Logic.Cdna5.Auto
