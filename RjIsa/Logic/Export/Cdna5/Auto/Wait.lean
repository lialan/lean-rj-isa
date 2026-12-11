-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Auto.Inflight
import RjIsa.Logic.Export.Cdna5.Wait
import RjIsa.Logic.Cdna5.Auto.Wait

/-!
# Exported gfx1250 goals from generated programs that wait

`goal_of_auto'`/`goal_of_autoI'` and `keep_of_auto`/`keep_of_autoI` for the programs of
`RjIsa.Logic.Cdna5.Auto.Wait` (`ProgOkW`), whose V5 theorem (`equiv_of_progsW`) is stated from
`ReadyW T` over `regionW T`. `ProgAW` is `ProgA` for issues that may install a wait target
(`postW`), with the invariant `ReadyW T`: the issues keep the counters, so a state that satisfies
the targets at the entry satisfies them at every instruction. The goals take any precondition `R`
that implies `ReadyW T` and is satisfiable:

* `Pre k` (no memory in flight: every counter 0, which satisfies every target; `readyW_of_pre`,
  `pre_sat`);
* `PreWait k ws` (memory in flight, the counters satisfying the targets `ws`;
  `readyW_of_preWait`, `preWait_sat_of`).
-/

namespace RjIsa.Logic.Export.Cdna5.Auto

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Export (Contract Footprint free free_left free_right)
open RjIsa.Logic.Export.Cdna5 (ready_of_pre ne_of_footprint frameOk keepOk region_frame
  PreInflight PreWait)

/-- A cell outside the writes and the PC keeps its value across an issue that installs a
target. -/
theorem readCell_postW_of (s : WaveState cfg) (ws : List Write) (n : Nat) (g : Option WaitTarget)
    {x : Cell} (hx : Loc.cell x ∉ writeSet ws) (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (postW s ws n g).readCell x = s.readCell x := by
  cases g with
  | none => exact readCell_issuePost_of s ws n hx h1 h2
  | some t =>
    show ({ issuePost s ws n with waitTarget := t } : WaveState cfg).readCell x = _
    rw [readCell_waitTarget]
    exact readCell_issuePost_of s ws n hx h1 h2

/-- The issue at word `k` writes plain cells inside `W`, and may install a wait target. -/
def StepAtAW (b : BitVec 64) (code : Array (BitVec 32)) (T : List WaitTarget) (W : Footprint)
    (k n : Nat) : Prop :=
  ∀ s : WaveState cfg, ReadyW T s → s.pc = b + BitVec.ofNat 64 (4 * k) →
    ∃ ws g, PlainW ws ∧ (∀ x, W x = false → Loc.cell x ∉ writeSet ws) ∧
      (aluMachine cfg).step b code s = .next (postW s ws n g)

/-- A straight-line program that may wait, as `ProgA` has it. -/
structure ProgAW (b : BitVec 64) (code : Array (BitVec 32)) (T : List WaitTarget) (W : Footprint)
    (Q : List (Nat × Nat)) : Prop where
  steps : ∀ p ∈ Q, StepAtAW b code T W p.1 p.2
  next : ∀ p ∈ Q, p.1 + p.2 = code.size ∨ ∃ q ∈ Q, q.1 = p.1 + p.2
  start : code.size = 0 ∨ ∃ p ∈ Q, p.1 = 0
  size : code.size < 2 ^ 32
  pc : W .pcLo = true ∧ W .pcHi = true

theorem startsW_steps {b : BitVec 64} {code : Array (BitVec 32)} {T : List WaitTarget}
    {W : Footprint} :
    ∀ (P : Auto.Prog) (G : List (Option WaitTarget)) (k : Nat), ProgOkW b code k P G → FpOk W P →
      (∀ t ∈ targets G, t ∈ T) → ∀ p ∈ starts k P, StepAtAW b code T W p.1 p.2
  | [], _, _, _, _, _, p, hp => by cases hp
  | _ :: _, [], _, hP, _, _, _, _ => (hP : False).elim
  | (n, f) :: P, g :: G, k, ⟨⟨_, hI⟩, hP⟩, hw, hT, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · intro s hr hpc
      obtain ⟨hpl, hst⟩ := hI s hr.ready (waitsOk_head (waitsOk_of_sub hr.waits hT)) hpc
      exact ⟨f s, g, hpl, hw _ (List.mem_cons_self ..) s, hst⟩
    · exact startsW_steps P G (k + n) hP (fun q hq => hw q (List.mem_cons_of_mem _ hq))
        (targets_cons_sub hT) p hp

theorem startsW_next {b : BitVec 64} {code : Array (BitVec 32)} :
    ∀ (P : Auto.Prog) (G : List (Option WaitTarget)) (k : Nat), ProgOkW b code k P G →
      ∀ p ∈ starts k P, p.1 + p.2 = code.size ∨ ∃ q ∈ starts k P, q.1 = p.1 + p.2
  | [], _, _, _, p, hp => by cases hp
  | _ :: _, [], _, hP, _, _ => (hP : False).elim
  | (n, f) :: P, g :: G, k, ⟨_, hP⟩, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · cases P with
      | nil =>
        cases G with
        | nil => exact .inl (show k + n = code.size from hP)
        | cons _ _ => exact (hP : False).elim
      | cons q P => exact .inr ⟨(k + n, q.1), List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
    · rcases startsW_next P G (k + n) hP p hp with h | ⟨q, hq, he⟩
      · exact .inl h
      · exact .inr ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem progAW_of {b : BitVec 64} {code : Array (BitVec 32)} {T : List WaitTarget}
    {W : Footprint} {P : Auto.Prog} {G : List (Option WaitTarget)}
    (hp : ProgOkW b code 0 P G) (hw : FpOk W P) (hT : ∀ t ∈ targets G, t ∈ T)
    (hs : code.size < 2 ^ 32) (hpc : W .pcLo = true ∧ W .pcHi = true) :
    ProgAW b code T W (starts 0 P) where
  steps := startsW_steps P G 0 hp hw hT
  next := startsW_next P G 0 hp
  start := by
    cases P with
    | nil =>
      cases G with
      | nil => exact .inl (show 0 = code.size from hp).symm
      | cons _ _ => exact (hp : False).elim
    | cons q P => exact .inr ⟨(0, q.1), List.mem_cons_self .., rfl⟩
  size := hs
  pc := hpc

/-- The run invariant: `ReadyW T`, the PC at a start or at the end. -/
def ProgAW.J (b : BitVec 64) (code : Array (BitVec 32)) (T : List WaitTarget)
    (Q : List (Nat × Nat)) (s : WaveState cfg) : Prop :=
  ReadyW T s ∧ (s.pc = b + BitVec.ofNat 64 (4 * code.size) ∨
    ∃ p ∈ Q, s.pc = b + BitVec.ofNat 64 (4 * p.1))

theorem ProgAW.modifies {b : BitVec 64} {code : Array (BitVec 32)} {T : List WaitTarget}
    {W : Footprint} {Q : List (Nat × Nat)} (hp : ProgAW b code T W Q) :
    Modifies ((regionW T b code).sys (aluMachine cfg))
      ((regionW T b code).exitTest (aluMachine cfg)) (ProgAW.J b code T Q)
      (fun s x => s.readCell x) (fun x => W x = true) := by
  intro s t ⟨hr, hpc⟩ hex hst
  rcases hpc with hpc | ⟨p, hmem, hpc⟩
  · change (region b code).exitTest (aluMachine cfg) s = false at hex
    rw [exitTest_at b code code.size hpc (Nat.le_refl _) hp.size] at hex
    simp at hex
  · obtain ⟨ws, g, hv, hw, he⟩ := hp.steps p hmem s hr hpc
    have he' : (regionW T b code).sys (aluMachine cfg) s = .next (postW s ws p.2 g) := he
    rw [he'] at hst
    obtain rfl := RjIsa.Logic.Step.next.inj hst
    refine ⟨⟨⟨ready_postW p.2 g hr.ready hv, by rw [wait_postW]; exact hr.waits⟩, ?_⟩,
      fun x hx => ?_⟩
    · have ht := pc_postW b ws p.2 g hpc
      rcases hp.next p hmem with h | ⟨q, hq, hqe⟩
      · exact .inl (by rw [ht, h])
      · exact .inr ⟨q, hq, by rw [ht, hqe]⟩
    · have hx' : W x = false := by simpa using hx
      exact (readCell_postW_of s ws p.2 g (hw x hx') (ne_of_footprint hx' hp.pc.1)
        (ne_of_footprint hx' hp.pc.2)).symm

theorem ProgAW.init {b : BitVec 64} {code : Array (BitVec 32)} {T : List WaitTarget}
    {W : Footprint} {Q : List (Nat × Nat)} (hp : ProgAW b code T W Q) {s : WaveState cfg}
    (hr : ReadyW T s) : ProgAW.J b code T Q ((regionW T b code).init (aluMachine cfg) s) := by
  refine ⟨⟨ready_init (b := b) (code := code) hr.ready, hr.waits⟩, ?_⟩
  have hi : ((regionW T b code).init (aluMachine cfg) s).pc = b + BitVec.ofNat 64 (4 * 0) :=
    init_pc b code s
  rcases hp.start with h | ⟨p, hmem, h0⟩
  · exact .inl (by rw [hi, h])
  · exact .inr ⟨p, hmem, by rw [hi, h0]⟩

/-- `Pre` implies `ReadyW T` for any targets: every counter is 0. -/
theorem readyW_of_pre {k : Contract} {T : List WaitTarget}
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0) {s : WaveState cfg}
    (h : Export.Cdna5.Pre k s) : ReadyW T s :=
  ⟨ready_of_pre hb h, by rw [h.idle]; exact waitsOk_zero T⟩

/-- `PreWait k ws` implies `ReadyW T` for targets `T` among `ws`. -/
theorem readyW_of_preWait {k : Contract} {ws T : List WaitTarget} (hT : ∀ t ∈ T, t ∈ ws)
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0) {s : WaveState cfg}
    (h : PreWait k ws s) : ReadyW T s :=
  ⟨ready_of_preInflight hb h.inflight, List.all_eq_true.2 fun t ht => h.waits t (hT t ht)⟩

/-- **Exported gfx1250 goal from generated programs that wait**: `goal_of_auto'` for the V5
theorem over `ReadyW T`, for any satisfiable precondition `R` implying `ReadyW T`. -/
theorem goal_of_autoW {R : WaveState cfg → Prop} {k : Contract} {T : List WaitTarget}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {cs : List Cell} {rs : List Nat}
    {xs : List Cell} {W₁ W₂ : Footprint} {Q₁ Q₂ : List (Nat × Nat)}
    (h : Equiv (aluMachine cfg) (ReadyW T) (obs cs) (regionW T b₁ c₁) (regionW T b₂ c₂))
    (hsat : ∃ s, R s) (hpre : ∀ s, R s → ReadyW T s)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs) (hxs : ∀ x ∈ xs, x ∈ cs)
    (hp₁ : ProgAW b₁ c₁ T W₁ Q₁) (hp₂ : ProgAW b₂ c₂ T W₂ Q₂)
    (hok : k.liveOut.all (frameOkC W₁ W₂ rs xs) = true) :
    Equiv machine R (Obs k) (Wave.Region.ofRange b₁ c₁ R) (Wave.Region.ofRange b₂ c₂ R) :=
  Logic.Cdna5.Equiv.of_alu (equiv_of_cellsP (issue := aluStep cfg Exec.Table.forms5) h
    hsat hpre hcs hxs hp₁.modifies hp₂.modifies (fun _ hs => hp₁.init (hpre _ hs))
    (fun _ hs => hp₂.init (hpre _ hs)) hp₁.pc hp₂.pc hok)

/-- **The keep-inactive clause from generated programs that wait**: `keep_of_auto` for the V5
theorem over `ReadyW T`, for any precondition `R` implying `ReadyW T`. -/
theorem keep_of_autoW {R : WaveState cfg → Prop} {T : List WaitTarget}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {cs : List Cell} {rs ks : List Nat}
    {W₁ W₂ : Footprint} {Q₁ Q₂ : List (Nat × Nat)}
    (h : Equiv (aluMachine cfg) (ReadyW T) (obs cs) (regionW T b₁ c₁) (regionW T b₂ c₂))
    (hpre : ∀ s, R s → ReadyW T s)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs)
    (hp₁ : ProgAW b₁ c₁ T W₁ Q₁) (hp₂ : ProgAW b₂ c₂ T W₂ Q₂) (hok : keepOk W₁ W₂ rs ks = true) :
    Export.Cdna5.KeepsInactive machine R ks (Wave.Region.ofRange b₁ c₁ R)
      (Wave.Region.ofRange b₂ c₂ R) := by
  intro s hs t₁ t₂ h₁ h₂ r hr l hl _
  have hR := hpre s hs
  obtain ⟨u₁, u₂, g₁, g₂, ho⟩ := h.2 s hR
  have g₁' : (Wave.Region.ofRange b₁ c₁ R).Reach machine s (.exit u₁) := reach_of_alu g₁
  have g₂' : (Wave.Region.ofRange b₂ c₂ R).Reach machine s (.exit u₂) := reach_of_alu g₂
  obtain rfl := Outcome.exit.inj (Reach.det h₁ g₁' (Outcome.done_exit t₁) (Outcome.done_exit u₁))
  obtain rfl := Outcome.exit.inj (Reach.det h₂ g₂' (Outcome.done_exit t₂) (Outcome.done_exit u₂))
  simp only [keepOk, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    List.mem_range] at hok
  rcases hok r hr with hm | hf
  · exact (ho fun y => t₁.readCell y).1 (fun _ _ => rfl) _ (hcs r hm l hl)
  · have hx := hf l hl
    rw [region_frame (issue := aluStep cfg Exec.Table.forms5) hp₂.modifies hp₂.pc
        (hp₂.init hR) g₂ _ (free_right hx),
      region_frame (issue := aluStep cfg Exec.Table.forms5) hp₁.modifies hp₁.pc
        (hp₁.init hR) g₁ _ (free_left hx)]

end RjIsa.Logic.Export.Cdna5.Auto
