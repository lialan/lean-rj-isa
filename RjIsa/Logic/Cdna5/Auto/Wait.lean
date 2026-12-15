-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Prog
import RjIsa.Logic.Cdna5.Auto.Family

/-!
# Automated gfx1250 region proofs: waits (`s_wait_*`)

An `s_wait_*` instruction (`Glue.Cdna5.sWaitSopp`: `s_wait_loadcnt`, `_storecnt`, `_dscnt`,
`_kmcnt`, `_loadcnt_dscnt`, `_storecnt_dscnt`, `_asynccnt`, `_tensorcnt`, `s_wait_idle`) has a
body without writes whose only event is `waitFor t` (`Exec.Event.apply`): the issue installs the
target (`waitTarget := t`) and, when the wait counters do not satisfy it, stalls the wave (run
state WAITCNT). When they satisfy it the issue is a plain issue that installs `t` (`step_wait`):
the post-state is `issuePost` with `waitTarget := t` (`postW`). Nothing a plain issue reads sees
the target: no cell (`readCell_waitTarget`), so neither `Ready` nor EXEC
(`ready_waitTarget`), and a later wait only overwrites it. A plain issue does not change the
counters (`wait_issuePost`), so along a region of plain issues and satisfied waits the counters
are the entry's, and the waits continue exactly when the entry counters satisfy their targets.

This module lifts the program layer of `RjIsa.Logic.Cdna5.Auto.Prog` to such regions without
changing it (`InstOk`, `Prog`, `ProgOk`, `runW` stay as they are):

* `waitsOk T x`, `ReadyW T s`: `Ready`, and the counters satisfy every target of `T`;
  `readyW_sat`: zero counters satisfy every target;
* `postW s ws n g`, `InstOkW b code k n W g`: `InstOk` for an issue that installs the target `g`
  (`none`: a plain issue, `InstOk.w`; `some t`: a wait, `instOkW_wait`);
* `ProgOkW b code k P G`: the program `P` covers the code, its issues installing the targets `G`;
  `runWW P G s` its exit state;
* `TargetFree W`, `ProgTF P`: the writes do not read the wait target (`fun _ _ => rfl` for every
  family); then `runWW P G s` is `runW P s` but for the target (`readCell_runWW`);
* `equiv_of_progsW`: `equiv_of_progs` from `ReadyW T`, for `T` holding every target of both
  programs; the regions are `regionW T` (`region` under `ReadyW T`) and the cell comparison is
  the one of `equiv_of_progs`, on `runW`.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.Auto

-- The configuration of the lemmas below: any gfx1250 register allocation (`gfx1250With`).
set_option linter.unusedSectionVars false
variable [Gfx1250Regs]
set_option hygiene false in
local notation "cfg" => WaveConfig.gfx1250R


open RjIsa RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Examples.V5 (fetch_at)
open RjIsa.Operand (Write Loc failed readLoc applyWrite applyWrites writeSet)
open RjIsa.Logic.WavePilot (PcLoc)

/-! ## Wait targets -/

/-- The counters `x` satisfy every target of `T`. -/
def waitsOk (T : List WaitTarget) (x : WaitCounters) : Bool := T.all fun t => t.satisfied x

/-- Zero counters satisfy every target. -/
theorem satisfied_zero (t : WaitTarget) : t.satisfied {} = true := by
  simp [WaitTarget.satisfied, BitVec.le_def]

theorem waitsOk_zero (T : List WaitTarget) : waitsOk T {} = true :=
  List.all_eq_true.2 fun t _ => satisfied_zero t

theorem satisfied_of_waitsOk {T : List WaitTarget} {x : WaitCounters} (h : waitsOk T x = true)
    {t : WaitTarget} (ht : t ∈ T) : t.satisfied x = true :=
  List.all_eq_true.1 h t ht

theorem waitsOk_of_sub {T T' : List WaitTarget} {x : WaitCounters} (h : waitsOk T x = true)
    (hs : ∀ t ∈ T', t ∈ T) : waitsOk T' x = true :=
  List.all_eq_true.2 fun t ht => satisfied_of_waitsOk h (hs t ht)

/-- `Ready`, and the wait counters satisfy the targets `T`. -/
structure ReadyW (T : List WaitTarget) (s : WaveState cfg) : Prop where
  ready : Ready s
  waits : waitsOk T s.wait = true

/-- The region of `code` placed at `b`, under `ReadyW T`. -/
def regionW (T : List WaitTarget) (b : BitVec 64) (code : Array (BitVec 32)) :
    Region (Array (BitVec 32)) (WaveState cfg) (BitVec 64) :=
  Wave.Region.ofRange b code (ReadyW T)

/-! ## The wait target and the counters across an issue -/

theorem readCell_waitTarget (s : WaveState cfg) (t : WaitTarget) (y : Cell) :
    ({ s with waitTarget := t } : WaveState cfg).readCell y = s.readCell y := by
  cases y <;> rfl

theorem execOf_waitTarget (s : WaveState cfg) (t : WaitTarget) :
    execOf { s with waitTarget := t } = execOf s := by
  simp only [execOf_eq, readCell_waitTarget]

theorem ready_waitTarget {s : WaveState cfg} (h : Ready s) (t : WaitTarget) :
    Ready { s with waitTarget := t } :=
  ⟨h.1, h.2, fun l hl => h.3 l (by rwa [execOf_waitTarget] at hl), h.4⟩

theorem execOf_wait' (s : WaveState cfg) (x : WaitCounters) :
    execOf { s with wait := x } = execOf s := by
  have h : ∀ y : Cell, ({ s with wait := x } : WaveState cfg).readCell y = s.readCell y := by
    intro y; cases y <;> rfl
  simp only [execOf_eq, h]

/-- `ReadyW` is satisfiable: a `Ready` wave with zero counters. -/
theorem readyW_sat (T : List WaitTarget) : ∃ s : WaveState cfg, ReadyW T s := by
  obtain ⟨s, hs⟩ := ready_sat
  exact ⟨{ s with wait := {} },
    ⟨⟨hs.1, hs.2, fun l hl => hs.3 l (by rwa [execOf_wait'] at hl), hs.4⟩, waitsOk_zero T⟩⟩

variable {c : WaveConfig}

theorem applyWrite_waitTarget (s : WaveState c) (t : WaitTarget) (w : Write) :
    applyWrite { s with waitTarget := t } w = { applyWrite s w with waitTarget := t } := by
  cases w with
  | bits y m v => cases y <;> rfl
  | error e => rfl
  | clearError => rfl

theorem applyWrites_waitTarget (s : WaveState c) (t : WaitTarget) (ws : List Write) :
    applyWrites { s with waitTarget := t } ws = { applyWrites s ws with waitTarget := t } := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    show applyWrites (applyWrite { s with waitTarget := t } w) ws =
      { applyWrites (applyWrite s w) ws with waitTarget := t }
    rw [applyWrite_waitTarget]
    exact ih _

/-- A plain issue's post-state does not read the wait target. -/
theorem issuePost_waitTarget (s : WaveState c) (t : WaitTarget) (ws : List Write) (n : Nat) :
    issuePost { s with waitTarget := t } ws n = { issuePost s ws n with waitTarget := t } := by
  have h : issuePre { s with waitTarget := t } = { issuePre s with waitTarget := t } := rfl
  unfold issuePost
  rw [h, applyWrites_waitTarget]
  rfl

theorem wait_applyWrites (s : WaveState c) (ws : List Write) :
    (applyWrites s ws).wait = s.wait := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    show (applyWrites (applyWrite s w) ws).wait = s.wait
    rw [ih]
    cases w with
    | bits y m v => cases y <;> rfl
    | error e => rfl
    | clearError => rfl

/-- A plain issue keeps the wait counters. -/
theorem wait_issuePost (s : WaveState c) (ws : List Write) (n : Nat) :
    (issuePost s ws n).wait = s.wait :=
  wait_applyWrites (issuePre s) ws

/-! ## The wait issue -/

section Issue

open RjIsa.Operand RjIsa.Logic.WavePilot

/-- The tail of an issue whose only event is a wait on a target the counters satisfy
(`finish_plain` with the event `waitFor tg`): the target installed, the PC advanced. -/
theorem finish_wait {s0 t : WaveState c} {size : BitVec 64} {r : Result} {tg : WaitTarget}
    (herr : t.execError = none) (hh : t.isHalted = false) (hpend : t.trap.pendingAluCauses = 0)
    (hin : t.trap.inTrapHandler = s0.trap.inTrapHandler) (hc : r.causes = 0)
    (hev : r.events = [.waitFor tg]) (hsat : tg.satisfied t.wait = true) :
    RjIsa.Step.Cdna5.finish s0 size t r =
      .done { ({ Step.raiseAluCauses t 0 with waitTarget := tg } : WaveState c) with
          pc := t.pc + size }
        { events := [.waitFor tg],
          writes := r.writes, step := Step.runnable { ({ Step.raiseAluCauses t 0 with waitTarget := tg } :
            WaveState c) with pc := t.pc + size } } r.allow := by
  have ha : Step.afterBody t r = { Step.raiseAluCauses t 0 with waitTarget := tg } := by
    have hs' : tg.satisfied (Step.raiseAluCauses t 0).wait = true := hsat
    simp only [Step.afterBody, hc, hev, applyEvents_cons, applyEvents_nil]
    show (if tg.satisfied (Step.raiseAluCauses t 0).wait then _ else _) = _
    simp only [hs', ↓reduceIte]
  unfold RjIsa.Step.Cdna5.finish
  rw [ha]
  generalize hT : ({ Step.raiseAluCauses t 0 with waitTarget := tg } : WaveState c) = T
  have hT1 : T.execError = none := by rw [← hT]; exact herr
  have hT2 : T.isHalted = false := by rw [← hT]; exact hh
  have hT3 : T.trap.pendingAluCauses = 0 := by rw [← hT]; simp [Step.raiseAluCauses, hpend]
  have hT4 : T.trap.inTrapHandler = s0.trap.inTrapHandler := by rw [← hT]; exact hin
  have hT5 : T.pc = t.pc := by rw [← hT]; rfl
  have hz : ((0 : BitVec 32) &&& T.aluExceptionTrapEnables != 0) = false := by simp
  simp only [hT1, hT2, hT3, hev, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hz,
    hT4, Bool.and_not_self, Bool.false_and, List.append_nil, hT5]
  rfl

/-- **The wait issue** on a cdna5 wave: `issue_alu` for a body whose only event is `waitFor tg`,
on counters that satisfy `tg`. -/
theorem issue_wait {table : Nat → Option Cdna5.Form} {w : Array (BitVec 32)} {s : WaveState c}
    {d : Decode.Cdna5.DecodedInst} {n : Nat} {f : Cdna5.Form} {b : WaveConfig → Cdna5.Inst → Body}
    {r : Result} {tg : WaitTarget}
    (hfam : c.family = .cdna5)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hf : table d.cls = some f) (htrap : f.softwareTrap = false) (hend : f.codeEnd = false)
    (hind : f.indirectPc = false) (hmsb : f.setVgprMsb = false) (hk : f.kernel = .body b)
    (hub : d.cls ∉ RjIsa.Step.Cdna5.misalignedClasses) (hsz : d.words.size = n)
    (hr : (ExceptT.run (RjIsa.Step.Cdna5.lockedBody f (RjIsa.Step.Cdna5.instOfDecoded d)
      (b c (RjIsa.Step.Cdna5.instOfDecoded d)))).run (readLoc s) = .ok r)
    (hc : r.causes = 0) (hnoerr : failed r.writes = false) (hev : r.events = [.waitFor tg])
    (hpc : ∀ x ∈ writeSet r.writes, ¬ PcLoc x) (hsat : tg.satisfied s.wait = true)
    (hiss : Step.issuable (issuePost s r.writes n) = true) :
    RjIsa.Step.Cdna5.issueWords c w s table =
      .done { issuePost s r.writes n with waitTarget := tg }
        { events := [.waitFor tg],
          writes := r.writes, step := Step.runnable { issuePost s r.writes n with waitTarget := tg } } r.allow := by
  have hwf : RjIsa.Step.Cdna5.wrongFamily c = none := by
    simp [RjIsa.Step.Cdna5.wrongFamily, hfam]
  have hrun : runBody (RjIsa.Step.Cdna5.lockedBody f (RjIsa.Step.Cdna5.instOfDecoded d)
      (b c (RjIsa.Step.Cdna5.instOfDecoded d))) (issuePre s) =
      .ok (applyWrites (issuePre s) r.writes, r) := by
    simp only [runBody, readLoc_issuePre, hr]
  have hp : (applyWrites (issuePre s) r.writes).pc = s.pc := pc_applyWrites_of hpc
  have herr : (applyWrites (issuePre s) r.writes).execError = none :=
    execError_applyWrites hnoerr rfl
  have hh : (applyWrites (issuePre s) r.writes).isHalted = false := by
    have := isHalted_of_issuable (s := issuePost s r.writes n) hiss
    simpa [issuePost, Step.raiseAluCauses, WaveState.isHalted] using this
  have hpend : (applyWrites (issuePre s) r.writes).trap.pendingAluCauses = 0 := by
    rw [trap_applyWrites]; rfl
  have hin : (applyWrites (issuePre s) r.writes).trap.inTrapHandler = s.trap.inTrapHandler := by
    rw [trap_applyWrites]; rfl
  have hsat' : tg.satisfied (applyWrites (issuePre s) r.writes).wait = true := by
    rw [wait_applyWrites]; exact hsat
  have hub' := staticUb_nil (i := RjIsa.Step.Cdna5.instOfDecoded d) hub
  have hsz' : BitVec.ofNat 64 (4 * (RjIsa.Step.Cdna5.instOfDecoded d).words.size) =
      BitVec.ofNat 64 (4 * n) := by
    rw [show (RjIsa.Step.Cdna5.instOfDecoded d).words = d.words from rfl, hsz]
  have hcls : (RjIsa.Step.Cdna5.instOfDecoded d).cls = d.cls := rfl
  unfold RjIsa.Step.Cdna5.issueWords
  rw [hd]
  dsimp only
  unfold RjIsa.Step.Cdna5.issue
  rw [hwf, hcls, hf]
  simp only [htrap, hend, hind, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [RjIsa.Step.Cdna5.executeLocked_run _ _ _ (by simp [hmsb])]
  simp only [RjIsa.Step.Cdna5.runKernel, hk]
  have hpre : (({ s.clearExecError with trap := { s.clearExecError.trap with
      pendingAluCauses := 0 } } : WaveState c)).clearExecError.clearSetregVgprMsbHazard =
      issuePre s := rfl
  rw [hpre, hrun]
  dsimp only
  have key := finish_wait (s0 := ({ s.clearExecError with trap := { s.clearExecError.trap with
      pendingAluCauses := 0 } } : WaveState c))
    (size := BitVec.ofNat 64 (4 * (RjIsa.Step.Cdna5.instOfDecoded d).words.size)) herr hh hpend hin
    hc hev hsat'
  rw [hub', key, hsz', hp]
  rfl

end Issue

/-- **The generic wait step**: a `PlainAlu` class whose body has no writes and the one event
`waitFor tg`, on counters that satisfy `tg`, is a `next` step of `aluMachine` that installs
`tg`. -/
theorem step_wait {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    {d : Decode.Cdna5.DecodedInst} {n : Nat} {tg : WaitTarget} (hp : PlainAlu d.cls = true)
    (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w = .ok (d, n))
    (hsz : d.words.size = n) (hb : bodyRun d s = .ok { writes := [], events := [.waitFor tg] })
    (hsat : tg.satisfied s.wait = true) :
    (aluMachine cfg).step b code s = .next { issuePost s [] n with waitTarget := tg } := by
  obtain ⟨hmem, hcv, hub, f, bd, hf, htrap, hend, hind, hmsb, hk⟩ := plainAlu_spec hp
  have hb' : (ExceptT.run (Step.Cdna5.lockedBody f (Step.Cdna5.instOfDecoded d)
      (bd cfg (Step.Cdna5.instOfDecoded d)))).run (readLoc s) =
      .ok { writes := [], events := [.waitFor tg] } := by
    have h := hb
    unfold bodyRun at h
    rw [hf] at h
    simp only [hk] at h
    exact h
  have hiss : Step.issuable (issuePost s [] n) = true := by
    rw [issuable_issuePost n (status_applyWrites plainW_nil _ (.inl rfl))
      (status_applyWrites plainW_nil _ (.inr (.inl rfl)))
      (status_applyWrites plainW_nil _ (.inr (.inr rfl)))]
    exact hr.iss
  have hiss' : Step.issuable ({ issuePost s [] n with waitTarget := tg } : WaveState cfg) =
      true := hiss
  have hi : Step.Cdna5.issueWords cfg w s Table.forms5 =
      .done { issuePost s [] n with waitTarget := tg }
        { events := [.waitFor tg],
          step := Step.runnable { issuePost s [] n with waitTarget := tg } } _ :=
    issue_wait (c := cfg) (table := Table.forms5) (r := { writes := [], events := [.waitFor tg] })
      rfl hd hf htrap hend hind hmsb hk hub hsz hb' rfl rfl rfl (fun _ h => by cases h) hsat hiss
  have hcr : Step.clockReads [Event.waitFor tg] = (0, 0) := rfl
  rw [Wave.machine_step hfetch]
  show aluStep cfg Table.forms5 w s = _
  have hpl : plainIssue cfg Table.forms5 w s { issuePost s [] n with waitTarget := tg } = true := by
    have h1 : ({ issuePost s [] n with waitTarget := tg } : WaveState cfg).sleep = s.sleep :=
      issuePost_sleep s [] n
    have h2 : ({ issuePost s [] n with waitTarget := tg } : WaveState cfg).cu = s.cu :=
      issuePost_cu s [] n
    have h3 : ({ issuePost s [] n with waitTarget := tg } : WaveState cfg).trap =
        { s.trap with pendingAluCauses := 0 } := issuePost_trap s [] n
    unfold plainIssue
    rw [show Machine.Cdna5.decode w = .ok (d, n) from hd, hi, h1, h2, h3]
    simp only [hmem, hcv, Bool.not_false, Bool.and_true, hcr, hr.pend, beq_self_eq_true]
  unfold aluStep issueStep
  rw [hi]
  simp only [Bool.false_eq_true, ↓reduceIte, hiss', bne_self_eq_false, hpl]

/-! ## Issues that may install a wait target -/

/-- The post-state of an issue with the writes `ws` that installs the target `g` (`none`: a plain
issue). -/
def postW (s : WaveState cfg) (ws : List Write) (n : Nat) : Option WaitTarget → WaveState cfg
  | none => issuePost s ws n
  | some t => { issuePost s ws n with waitTarget := t }

/-- `InstOk` for an issue that installs the target `g`: from every `Ready` state at word `k`
whose counters satisfy `g`, the step is the plain issue of the writes `W s` that installs `g`. -/
def InstOkW (b : BitVec 64) (code : Array (BitVec 32)) (k n : Nat)
    (W : WaveState cfg → List Write) (g : Option WaitTarget) : Prop :=
  k < code.size ∧ ∀ s : WaveState cfg, Ready s → (g.all fun t => t.satisfied s.wait) = true →
    s.pc = b + BitVec.ofNat 64 (4 * k) →
    PlainW (W s) ∧ (aluMachine cfg).step b code s = .next (postW s (W s) n g)

/-- A plain issue installs no target. -/
theorem InstOk.w {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {W : WaveState cfg → List Write} (h : InstOk b code k n W) : InstOkW b code k n W none :=
  ⟨h.1, fun s hr _ hpc => h.2 s hr hpc⟩

/-- **A wait instruction**: a `PlainAlu` class whose body has no writes and the one event
`waitFor t` installs `t`. -/
theorem instOkW_wait {b : BitVec 64} {code : Array (BitVec 32)} {k n : Nat}
    {d : Decode.Cdna5.DecodedInst} {t : WaitTarget} (hp : PlainAlu d.cls = true)
    (hk : k < code.size) (hs : code.size < 2 ^ 32)
    (hd : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (code.extract k code.size) =
      .ok (d, n))
    (hsz : d.words.size = n)
    (hb : ∀ s : WaveState cfg, bodyRun d s = .ok { writes := [], events := [.waitFor t] }) :
    InstOkW b code k n wNone (some t) := by
  refine ⟨hk, fun s hr hsat hpc => ⟨plain_wNone s, ?_⟩⟩
  have hsat' : t.satisfied s.wait = true := by simpa using hsat
  exact step_wait hp hr (by rw [hpc]; exact fetch_at b code k hk hs) hd hsz (hb s) hsat'

theorem wait_postW (s : WaveState cfg) (ws : List Write) (n : Nat) (g : Option WaitTarget) :
    (postW s ws n g).wait = s.wait := by
  cases g <;> exact wait_issuePost s ws n

theorem ready_postW {s : WaveState cfg} {ws : List Write} (n : Nat) (g : Option WaitTarget)
    (hr : Ready s) (hv : PlainW ws) : Ready (postW s ws n g) := by
  cases g with
  | none => exact ready_post' n hr hv
  | some t => exact ready_waitTarget (ready_post' n hr hv) t

theorem pc_postW (b : BitVec 64) {s : WaveState cfg} (ws : List Write) {k : Nat} (n : Nat)
    (g : Option WaitTarget) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    (postW s ws n g).pc = b + BitVec.ofNat 64 (4 * (k + n)) := by
  cases g <;> exact post_pc b ws n hpc

/-! ## Programs that wait -/

/-- The targets the issues install. -/
def targets (G : List (Option WaitTarget)) : List WaitTarget := G.filterMap id

theorem waitsOk_head {g : Option WaitTarget} {G : List (Option WaitTarget)} {x : WaitCounters}
    (h : waitsOk (targets (g :: G)) x = true) : (g.all fun t => t.satisfied x) = true := by
  cases g with
  | none => rfl
  | some t =>
    simp only [Option.all_some]
    exact satisfied_of_waitsOk h (by simp [targets])

theorem waitsOk_tail {g : Option WaitTarget} {G : List (Option WaitTarget)} {x : WaitCounters}
    (h : waitsOk (targets (g :: G)) x = true) : waitsOk (targets G) x = true :=
  waitsOk_of_sub h fun t ht => by
    cases g <;> simp only [targets, List.filterMap_cons, id] at ht ⊢ <;> simp [ht]

theorem targets_cons_sub {g : Option WaitTarget} {G : List (Option WaitTarget)}
    {T : List WaitTarget} (h : ∀ t ∈ targets (g :: G), t ∈ T) : ∀ t ∈ targets G, t ∈ T :=
  fun t ht => h t (by cases g <;> simp only [targets, List.filterMap_cons, id] at ht ⊢ <;> simp [ht])

/-- The program `P` covers the code from word `k`, its issues installing the targets `G`. -/
def ProgOkW (b : BitVec 64) (code : Array (BitVec 32)) :
    Nat → Prog → List (Option WaitTarget) → Prop
  | k, [], [] => k = code.size
  | k, (n, W) :: P, g :: G => InstOkW b code k n W g ∧ ProgOkW b code (k + n) P G
  | _, _, _ => False

/-- The exit state of the program `P`, its issues installing the targets `G`, from `s`. -/
def runWW : Prog → List (Option WaitTarget) → WaveState cfg → WaveState cfg
  | [], _, s => s
  | (n, W) :: P, [], s => runWW P [] (issuePost s (W s) n)
  | (n, W) :: P, g :: G, s => runWW P G (postW s (W s) n g)

/-- The writes do not read the wait target. -/
def TargetFree (W : WaveState cfg → List Write) : Prop :=
  ∀ s (t : WaitTarget), W { s with waitTarget := t } = W s

/-- Every instruction of the program has target-free writes. -/
def ProgTF : Prog → Prop
  | [] => True
  | (_, W) :: P => TargetFree W ∧ ProgTF P

theorem progTF_nil : ProgTF [] := trivial

theorem progTF_cons {n : Nat} {W : WaveState cfg → List Write} {P : Prog} (h : TargetFree W)
    (hP : ProgTF P) : ProgTF ((n, W) :: P) :=
  ⟨h, hP⟩

theorem runW_waitTarget : ∀ (P : Prog) (s : WaveState cfg) (t : WaitTarget), ProgTF P →
    runW P { s with waitTarget := t } = { runW P s with waitTarget := t }
  | [], _, _, _ => rfl
  | (n, W) :: P, s, t, ⟨hw, hP⟩ => by
    simp only [runW_cons]
    rw [hw s t, issuePost_waitTarget, runW_waitTarget P _ t hP]

/-- The exit state of a waiting program is the plain program's but for the wait target. -/
theorem runWW_eq : ∀ (P : Prog) (G : List (Option WaitTarget)) (s : WaveState cfg), ProgTF P →
    ∃ t, runWW P G s = { runW P s with waitTarget := t }
  | [], _, s, _ => ⟨s.waitTarget, rfl⟩
  | (n, W) :: P, [], s, ⟨_, hP⟩ => runWW_eq P [] (issuePost s (W s) n) hP
  | (n, W) :: P, none :: G, s, ⟨_, hP⟩ => runWW_eq P G (issuePost s (W s) n) hP
  | (n, W) :: P, some t₀ :: G, s, ⟨_, hP⟩ => by
    obtain ⟨t, ht⟩ := runWW_eq P G { issuePost s (W s) n with waitTarget := t₀ } hP
    refine ⟨t, ?_⟩
    show runWW P G { issuePost s (W s) n with waitTarget := t₀ } =
      { runW P (issuePost s (W s) n) with waitTarget := t }
    rw [ht, runW_waitTarget P _ t₀ hP]

theorem readCell_runWW {P : Prog} (G : List (Option WaitTarget)) (s : WaveState cfg)
    (hP : ProgTF P) (x : Cell) : (runWW P G s).readCell x = (runW P s).readCell x := by
  obtain ⟨t, ht⟩ := runWW_eq P G s hP
  rw [ht, readCell_waitTarget]

/-- **The straight-line run of a waiting program.** From a `Ready` state at word `k` whose
counters satisfy the program's targets, the region runs to its end at `runWW P G s`. -/
theorem run_progW {b : BitVec 64} {code : Array (BitVec 32)} (hs : code.size < 2 ^ 32) :
    ∀ (P : Prog) (G : List (Option WaitTarget)) (k : Nat) (s : WaveState cfg),
      ProgOkW b code k P G → Ready s → waitsOk (targets G) s.wait = true →
      s.pc = b + BitVec.ofNat 64 (4 * k) →
      Reach ((region b code).sys (aluMachine cfg)) ((region b code).exitTest (aluMachine cfg)) s
        (.exit (runWW P G s))
  | [], [], k, s, hP, _, _, hpc => by
    have hk : k = code.size := hP
    subst hk
    exact reach_end hpc hs
  | [], _ :: _, _, _, hP, _, _, _ => (hP : False).elim
  | _ :: _, [], _, _, hP, _, _, _ => (hP : False).elim
  | (n, W) :: P, g :: G, k, s, ⟨⟨hk, hI⟩, hP⟩, hr, hw, hpc => by
    obtain ⟨hv, hst⟩ := hI s hr (waitsOk_head hw) hpc
    have hw' : waitsOk (targets G) (postW s (W s) n g).wait = true := by
      rw [wait_postW]; exact waitsOk_tail hw
    exact reach_next k hpc hk hs hst
      (run_progW hs P G (k + n) _ hP (ready_postW n g hr hv) hw' (pc_postW b _ n g hpc))

/-- **The V5 equivalence of two waiting programs.** `equiv_of_progs` from `ReadyW T`, where `T`
holds every target of both programs: when the exit states of the plain programs from every
`Ready` entry state agree on the cells `cs`, the regions are equivalent. -/
theorem equiv_of_progsW {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {P₁ P₂ : Prog}
    {G₁ G₂ : List (Option WaitTarget)} {T : List WaitTarget} {cs : List Cell}
    (hs₁ : c₁.size < 2 ^ 32) (hs₂ : c₂.size < 2 ^ 32)
    (hp₁ : ProgOkW b₁ c₁ 0 P₁ G₁) (hp₂ : ProgOkW b₂ c₂ 0 P₂ G₂)
    (ht₁ : ProgTF P₁) (ht₂ : ProgTF P₂)
    (hT : (∀ t ∈ targets G₁, t ∈ T) ∧ (∀ t ∈ targets G₂, t ∈ T))
    (he : ∀ s : WaveState cfg, Ready s → ∀ x ∈ cs,
      (runW P₁ ((region b₁ c₁).init (aluMachine cfg) s)).readCell x =
        (runW P₂ ((region b₂ c₂).init (aluMachine cfg) s)).readCell x) :
    Equiv (aluMachine cfg) (ReadyW T) (obs cs) (regionW T b₁ c₁) (regionW T b₂ c₂) := by
  refine ⟨readyW_sat T, fun s hs => ?_⟩
  have h₁ := run_progW hs₁ P₁ G₁ 0 _ hp₁ (ready_init (b := b₁) (code := c₁) hs.ready)
    (waitsOk_of_sub hs.waits hT.1) (init_pc b₁ c₁ s)
  have h₂ := run_progW hs₂ P₂ G₂ 0 _ hp₂ (ready_init (b := b₂) (code := c₂) hs.ready)
    (waitsOk_of_sub hs.waits hT.2) (init_pc b₂ c₂ s)
  refine ⟨_, _, h₁, h₂, fun ω => ?_⟩
  have he' : ∀ x ∈ cs, (runWW P₁ G₁ ((region b₁ c₁).init (aluMachine cfg) s)).readCell x =
      (runWW P₂ G₂ ((region b₂ c₂).init (aluMachine cfg) s)).readCell x := fun x hx => by
    rw [readCell_runWW G₁ _ ht₁, readCell_runWW G₂ _ ht₂]
    exact he s hs.ready x hx
  exact ⟨fun ho x hx => (he' x hx).symm.trans (ho x hx), fun ho x hx => (he' x hx).trans (ho x hx)⟩

end RjIsa.Logic.Cdna5.Auto
