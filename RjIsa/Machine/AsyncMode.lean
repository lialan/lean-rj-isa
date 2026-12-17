-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Slice

/-!
# The asynchronous memory mode of one wave

The machine of `RjIsa.Machine` completes a memory request in the step that issues it
(`Machine.Cdna5.issueRouted1`), or keeps it while the wave waits in `vmRetry`: one wave never has
two requests of its own in flight, and `s_wait_xcnt` is a no-op. That is one schedule of the
hardware. This module defines the asynchronous mode of one wave: a memory request stays
outstanding after its issue, and the wave continues.

## The program and the state

A program is a straight-line list of operations (`Op`). An operation has a wait (`Guard`) and a
body (`Body`):

* `alu f`: a step without a memory request (its wave and bytes `f s M`);
* `req r adv`: a memory request `r` (`Req`): its counter and tokens, whether XCNT counts it, its
  order class, the register writes `r.ws sc M` and the bytes `r.mem sc M` of its completion from
  the wave `sc` at its capture point and the bytes `M` at its completion; `adv` is the wave after
  the issue (the PC advances, no register changes);
* `endpgm`: `s_endpgm`.

The state (`State`) is the index `k` of the next operation, the wave `s`, the bytes `M`, the
outstanding requests `out` in issue order (`Pend`: the issuing index, the request, the wave at the
issue `si`: EXEC and the addresses, and once captured the wave at the capture point `cap`), and
`ended` (`s_endpgm` has issued).

## The counters

LOADcnt, STOREcnt and KMcnt (`Counter`) are the tokens of the outstanding requests of each counter
(`count`); XCNT is the number of outstanding XCNT-counted requests that are not captured
(`xcount`). The counts are natural numbers: the dependence scoreboard counts issued minus retired
operations, without the 6-bit storage of `WaitCounters`.

## The steps (`Step`) and their basis (`rules`)

* `alu`, `issue`, `endpgm`: the operation at `k` issues when its wait holds (`Guard.Holds`):
  `s_wait_<c>` (`Guard.target t`) when every counter whose threshold is below its maximum is at or
  below the threshold; `s_wait_xcnt n` (`Guard.xcnt n`) when XCNT is at most `n`. A request joins
  `out`, not captured, after draining XCNT on a scalar/vector group change. `s_endpgm` sets `ended`; the index stays.
* `capture`: an outstanding request that is not captured reads its sources: it keeps the wave of
  this point. Vector X requests retire in issue order across load and store classes.
* `complete`: an outstanding captured request completes when no older outstanding request of its
  order class remains (`InOrder`): its writes on the wave, its bytes on the memory.
* `idle`: nothing changes (the wave is not scheduled, or it stalls on a wait).

`Halted`: `s_endpgm` has issued and every counter is zero. `rules` lists the rules with their
basis: a rocjitsu or lean-rj-isa location, or an assumption of this mode (`assumed`).

## Results

* `sync_schedule`: the synchronous run (`Op.sync`, `srun`: each request is captured and
  completed right after its issue) is a run of this mode that ends halted.
* `no_deadlock`, `can_halt`, `fair_run_halts`: progress, for a program that ends in `s_endpgm`
  (`Ends`); `fair_run_halts` takes the fairness hypothesis `Fair`.
* `halted_out`: when every request is counted (`Counted`), a halted state has nothing outstanding.

`RjIsa.Logic.Cdna5.AsyncOps` gives the operations of the gfx1250 instructions the lifting covers and
shows that the machine step of each is the synchronous run of its operation.
-/

namespace RjIsa.Machine.AsyncMode

open RjIsa.Operand (Write applyWrites)

variable {c : WaveConfig}

/-! ## The counters -/

/-- The counters of the mode: LOADcnt (storage `vmcnt`), STOREcnt (storage `vscnt`), KMcnt. -/
inductive Counter where
  | load
  | store
  | km
  deriving DecidableEq, Repr

/-- The counter of a wait-counter token (`WaitCounters.increment` maps `loadcnt` onto `vmcnt` and
`storecnt` onto `vscnt`). -/
def Counter.ofType : WaitCounterType → Option Counter
  | .vmcnt | .loadcnt => some .load
  | .vscnt | .storecnt => some .store
  | .kmcnt => some .km
  | _ => none

/-- The threshold of the counter in a wait target. -/
def Counter.target (t : WaitTarget) : Counter → Nat
  | .load => t.vmcnt.toNat
  | .store => t.vscnt.toNat
  | .km => t.kmcnt.toNat

/-- The storage maximum of the counter: a threshold at its maximum means "do not wait". -/
def Counter.max : Counter → Nat
  | .load => WaitCounters.vmcntMax
  | .store => WaitCounters.vscntMax
  | .km => WaitCounters.kmcntMax

/-- The counter and the number of tokens of a token list (`Mem.Issue.tokensOf`): the counter of
the first token, and the number of tokens. -/
def ofTokens (ts : List WaitCounterType) : Option Counter × Nat :=
  ((ts.head?).bind Counter.ofType, ts.length)

/-! ## Programs -/

/-- A memory request. -/
structure Req (c : WaveConfig) where
  /-- The counter that counts it, if any. -/
  ctr : Option Counter
  /-- The number of tokens it holds. -/
  inc : Nat
  /-- XCNT counts it until its capture point. -/
  xc : Bool
  /-- Its order class: requests of one class complete in issue order; `none`: any order. -/
  ord : Option Nat
  /-- The register writes of the completion, from the wave at the capture point and the bytes at
  the completion. -/
  ws : WaveState c → (Nat → BitVec 8) → List Write
  /-- The bytes after the completion. -/
  mem : WaveState c → (Nat → BitVec 8) → (Nat → BitVec 8)

/-- The wait of an operation. -/
inductive Guard where
  /-- No wait. -/
  | none
  /-- `s_wait_<c>`: the wait target `t`. -/
  | target (t : WaitTarget)
  /-- `s_wait_xcnt n`. -/
  | xcnt (n : Nat)

/-- The body of an operation. -/
inductive Body (c : WaveConfig) where
  /-- A step without a memory request. -/
  | alu (f : WaveState c → (Nat → BitVec 8) → WaveState c × (Nat → BitVec 8))
  /-- A memory request `r`; `adv` is the wave after the issue. -/
  | req (r : Req c) (adv : WaveState c → WaveState c)
  /-- `s_endpgm`. -/
  | endpgm

/-- `s_endpgm`. -/
def Body.isEnd : Body c → Bool
  | .endpgm => true
  | _ => false

/-- An operation: its wait and its body. -/
structure Op (c : WaveConfig) where
  guard : Guard
  body : Body c

/-! ## The state -/

/-- An outstanding request. -/
structure Pend (c : WaveConfig) where
  /-- The index of the issuing operation. -/
  j : Nat
  r : Req c
  /-- The wave at the issue (EXEC, the addresses). -/
  si : WaveState c
  /-- The wave at the capture point, once captured. -/
  cap : Option (WaveState c)

/-- A state of the mode. -/
structure State (c : WaveConfig) where
  k : Nat
  s : WaveState c
  M : Nat → BitVec 8
  out : List (Pend c)
  ended : Bool

/-- The initial state at the wave and bytes `σ0`. -/
def State.init (σ0 : WaveState c × (Nat → BitVec 8)) : State c := ⟨0, σ0.1, σ0.2, [], false⟩

/-- The value of counter `x`: the tokens of the outstanding requests it counts.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_wait_scoreboard.h:280-283 @ e74d2436 -/
def count (out : List (Pend c)) (x : Counter) : Nat :=
  ((out.filter fun p => p.r.ctr == some x).map (·.r.inc)).sum

/-- XCNT: the outstanding XCNT-counted requests that are not captured. -/
def xcount (out : List (Pend c)) : Nat :=
  (out.filter fun p => p.r.xc && p.cap.isNone).length

/-- The wait holds on the outstanding requests `out`. -/
def Guard.Holds (out : List (Pend c)) : Guard → Prop
  | .none => True
  | .target t => ∀ x : Counter, x.target t < x.max → count out x ≤ x.target t
  | .xcnt n => xcount out ≤ n

/-- Select the X capture group independently of the completion order class. -/
abbrev ScalarX (ctr : Option Counter) : Prop := ctr = some .km

/-- KM requests use scalar X. The lifted global loads and stores share vector X.
Switching groups drains the old translations, without requiring data completion.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_wait_scoreboard.cpp:2356-2371 @ e74d2436 -/
def SameXGroup (out : List (Pend c)) (r : Req c) : Prop :=
  ∀ p ∈ out, r.xc = true → p.r.xc = true → p.cap = none →
    (ScalarX p.r.ctr ↔ ScalarX r.ctr)

/-- Model capture as release of the source hazard. Vector X retires a prefix, even
across completion classes. Scalar X does not give this ordering guarantee.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_wait_scoreboard.cpp:2292-2325 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_wait_scoreboard.cpp:2327-2354 @ e74d2436 -/
def XReady (older : List (Pend c)) (r : Req c) : Prop :=
  r.xc = true → ¬ ScalarX r.ctr → xcount older = 0

theorem older_x_first (p : Pend c) (r : Req c) (hx : p.r.xc = true) (hc : p.cap = none)
    (hr : r.xc = true) (hv : r.ctr ≠ some .km) : ¬ XReady [p] r := by
  intro h
  simpa [xcount, hx, hc] using h hr hv

/-- No older outstanding request (`older`) is of the order class of `p`. -/
def InOrder (older : List (Pend c)) (p : Pend c) : Prop :=
  ∀ q ∈ older, p.r.ord = none ∨ q.r.ord ≠ p.r.ord

/-- **Halted**: `s_endpgm` has issued and every counter is zero.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:397-405 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2935-2937 @ e74d2436 -/
def State.Halted (st : State c) : Prop := st.ended = true ∧ ∀ x, count st.out x = 0

/-! ## The steps -/

/-- **One step of the asynchronous mode.**

`alu`, `issue`: a counted issue joins the scoreboard (the counter's issued count grows by the
instruction's units); the operation reads registers without stalling on outstanding results.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_wait_scoreboard.cpp:1958-1981 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_wait_scoreboard.cpp:2049-2070 @ e74d2436

XCNT counts an issued request; its sources stay held until the translation is known complete.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2526-2545 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_wait_scoreboard.h:191-193 @ e74d2436

A wait continues when the counter is at or below its threshold; a threshold at the storage
maximum does not wait; `s_wait_xcnt` retires X entries.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_wait_scoreboard.cpp:2292-2325 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wait_counters.h:159-169 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wait_counters.h:190-194 @ e74d2436

`complete`: counter membership is not completion order; only requests of one order class
complete in order (SMEM has no class).
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_wait_scoreboard.h:345-347 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_wait_scoreboard.cpp:1998-2035 @ e74d2436

A completion proves the translation: a request completes only after its capture point.
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_wait_scoreboard.cpp:2327-2354 @ e74d2436 -/
inductive Step (P : List (Op c)) : State c → State c → Prop
  | alu {k : Nat} {s : WaveState c} {M : Nat → BitVec 8} {out : List (Pend c)} {g : Guard}
      {f : WaveState c → (Nat → BitVec 8) → WaveState c × (Nat → BitVec 8)} :
      P[k]? = some ⟨g, .alu f⟩ → g.Holds out →
      Step P ⟨k, s, M, out, false⟩ ⟨k + 1, (f s M).1, (f s M).2, out, false⟩
  | issue {k : Nat} {s : WaveState c} {M : Nat → BitVec 8} {out : List (Pend c)} {g : Guard}
      {r : Req c} {adv : WaveState c → WaveState c} :
      P[k]? = some ⟨g, .req r adv⟩ → g.Holds out → SameXGroup out r →
      Step P ⟨k, s, M, out, false⟩ ⟨k + 1, adv s, M, out ++ [⟨k, r, s, none⟩], false⟩
  | endpgm {k : Nat} {s : WaveState c} {M : Nat → BitVec 8} {out : List (Pend c)} {g : Guard} :
      P[k]? = some ⟨g, .endpgm⟩ → g.Holds out →
      Step P ⟨k, s, M, out, false⟩ ⟨k, s, M, out, true⟩
  | capture {k : Nat} {s : WaveState c} {M : Nat → BitVec 8} {ended : Bool}
      (l₁ l₂ : List (Pend c)) (p : Pend c) : p.cap = none → XReady l₁ p.r →
      Step P ⟨k, s, M, l₁ ++ p :: l₂, ended⟩ ⟨k, s, M, l₁ ++ { p with cap := some s } :: l₂, ended⟩
  | complete {k : Nat} {s : WaveState c} {M : Nat → BitVec 8} {ended : Bool}
      (l₁ l₂ : List (Pend c)) (p : Pend c) (sc : WaveState c) : p.cap = some sc → InOrder l₁ p →
      Step P ⟨k, s, M, l₁ ++ p :: l₂, ended⟩
        ⟨k, applyWrites s (p.r.ws sc M), p.r.mem sc M, l₁ ++ l₂, ended⟩
  | idle {st : State c} : Step P st st

/-- The states the mode reaches from the wave and bytes `σ0`. -/
inductive Reach (P : List (Op c)) (σ0 : WaveState c × (Nat → BitVec 8)) : State c → Prop
  | init : Reach P σ0 (.init σ0)
  | step {st st' : State c} : Reach P σ0 st → Step P st st' → Reach P σ0 st'

/-- A run: an infinite sequence of steps from the initial state. -/
def Run (P : List (Op c)) (σ0 : WaveState c × (Nat → BitVec 8)) (f : Nat → State c) : Prop :=
  f 0 = .init σ0 ∧ ∀ n, Step P (f n) (f (n + 1))

/-- **Fairness** (a hypothesis of progress only): every outstanding request eventually leaves
`out` (its index is gone), and a wave that has not halted and has nothing in flight is eventually
scheduled (some later step changes the state). -/
structure Fair (f : Nat → State c) : Prop where
  complete : ∀ n, ∀ p ∈ (f n).out, ∃ m, n ≤ m ∧ ∀ q ∈ (f m).out, q.j ≠ p.j
  sched : ∀ n, ¬ (f n).Halted → (f n).out = [] → ∃ m, n ≤ m ∧ f (m + 1) ≠ f m

/-! ## The basis of the rules -/

/-- The basis of a rule: a cited location, or an assumption of the mode. -/
inductive Basis where
  /-- rocjitsu or lean-rj-isa implements the rule (the upstream citations of `Step`, `count`,
  `State.Halted`). -/
  | cited (refs : List String)
  /-- An assumption of the mode: the gfx1250 behaviour that neither rocjitsu's executor nor the
  synchronous machine runs; `refs` gives what supports it. -/
  | assumed (refs : List String)
  deriving DecidableEq, Repr

/-- A rule of the mode. -/
structure Rule where
  id : String
  text : String
  basis : Basis
  deriving DecidableEq, Repr

/-- The rules of the mode, each with its basis. -/
def rules : List Rule :=
  [⟨"R-ISSUE", "A memory request issues without waiting for its result and joins the \
      outstanding requests; the counter of its tokens grows by their number; the wave reads \
      registers without stalling on an outstanding result.",
    .cited ["memory_wait_scoreboard.cpp:1958-1981", "memory_wait_scoreboard.cpp:2049-2070",
      "lean-rj-isa Mem.Issue.tokensOf"]⟩,
   ⟨"R-COUNT", "LOADcnt, STOREcnt and KMcnt are the tokens of the outstanding requests, as \
      natural numbers (issued minus retired).",
    .cited ["memory_wait_scoreboard.h:280-283"]⟩,
   ⟨"R-XCNT", "XCNT counts an outstanding XCNT request until its capture point; a completion \
      implies the capture. Vector X retires a prefix and group changes drain X.",
    .cited ["compute_unit.cpp:2526-2545", "memory_wait_scoreboard.h:191-193",
      "memory_wait_scoreboard.cpp:2327-2354", "memory_wait_scoreboard.cpp:2356-2371"]⟩,
   ⟨"R-CAPTURE", "A request reads its sources (address registers, store data, EXEC) once, at one \
      capture point between its issue and its completion.",
    .assumed ["compute_unit.cpp:2526-2545 (XNACK replay may need the original sources until \
      XCNT retires)", "LLVM SIInsertWaitcnts.cpp:2608-2609"]⟩,
   ⟨"R-ORDER", "An outstanding captured request completes when no older outstanding request of \
      its order class remains; requests without a class (SMEM) complete in any order.",
    .cited ["memory_wait_scoreboard.h:345-347", "memory_wait_scoreboard.cpp:1998-2035"]⟩,
   ⟨"R-DATA", "A load reads the bytes at its completion and writes its registers then; the \
      bytes of a store become visible at its completion.",
    .assumed ["memory_wait_scoreboard.h:151 (rocjitsu writes back eagerly at the issue: the \
      synchronous schedule)"]⟩,
   ⟨"R-WAIT", "s_wait_<c> continues when every counter whose threshold is below its storage \
      maximum is at or below the threshold; s_wait_xcnt n when XCNT is at most n.",
    .cited ["memory_wait_scoreboard.cpp:2292-2325", "wait_counters.h:159-169",
      "wait_counters.h:190-194", "lean-rj-isa Glue.Cdna5.ScalarCtrl.waitTarget"]⟩,
   ⟨"R-END", "s_endpgm ends the wave; it halts when every counter is zero.",
    .cited ["wavefront.cpp:397-405", "compute_unit.cpp:2935-2937",
      "lean-rj-isa Exec.Event.apply .end_"]⟩]

/-- The rules that are assumptions of the mode. -/
def assumed : List String :=
  (rules.filter fun r => match r.basis with
    | .assumed _ => true
    | .cited _ => false).map (·.id)

theorem assumed_eq : assumed = ["R-CAPTURE", "R-DATA"] := by decide

/-! ## The synchronous schedule -/

/-- The synchronous step of an operation: a request is captured right after its issue and
completes then. -/
def Op.sync : Op c → WaveState c × (Nat → BitVec 8) → WaveState c × (Nat → BitVec 8)
  | ⟨_, .alu f⟩, (s, M) => f s M
  | ⟨_, .req r adv⟩, (s, M) => (applyWrites (adv s) (r.ws (adv s) M), r.mem (adv s) M)
  | ⟨_, .endpgm⟩, x => x

/-- The synchronous run of a list of operations. -/
def srun : List (Op c) → WaveState c × (Nat → BitVec 8) → WaveState c × (Nat → BitVec 8)
  | [], x => x
  | o :: P, x => srun P (o.sync x)

theorem srun_append_one (P : List (Op c)) (o : Op c) (x : WaveState c × (Nat → BitVec 8)) :
    srun (P ++ [o]) x = o.sync (srun P x) := by
  induction P generalizing x with
  | nil => rfl
  | cons p P ih => exact ih _

/-- Every wait holds with nothing outstanding. -/
theorem holds_nil (g : Guard) : g.Holds ([] : List (Pend c)) := by
  cases g with
  | none => trivial
  | target t => intro x _; exact Nat.zero_le _
  | xcnt n => exact Nat.zero_le _

/-- The synchronous step of the operation at `k` is a run of the mode from a state with nothing
outstanding. -/
theorem sync_op {P : List (Op c)} {σ0 : WaveState c × (Nat → BitVec 8)} {k : Nat} {o : Op c}
    (ho : P[k]? = some o) (hend : o.body.isEnd = false) {s : WaveState c} {M : Nat → BitVec 8}
    (h : Reach P σ0 ⟨k, s, M, [], false⟩) :
    Reach P σ0 ⟨k + 1, (o.sync (s, M)).1, (o.sync (s, M)).2, [], false⟩ := by
  obtain ⟨g, b⟩ := o
  cases b with
  | alu f => exact .step h (.alu ho (holds_nil g))
  | endpgm => cases hend
  | req r adv =>
    have h1 := Reach.step h (.issue (s := s) (M := M) ho (holds_nil g)
      (fun _ h => by cases h))
    have h2 := Reach.step h1 (Step.capture (P := P) [] [] ⟨k, r, s, none⟩ rfl (fun _ _ => rfl))
    have h3 := Reach.step h2 (Step.complete (P := P) [] [] ⟨k, r, s, some (adv s)⟩ (adv s) rfl
      (fun _ h => by cases h))
    simpa [Op.sync] using h3

/-- **The synchronous machine is one schedule of the mode.** If the operations before `n` are not
`s_endpgm` and the operation at `n` is, the synchronous run of the first `n` operations followed by
`s_endpgm` is a run of the mode, and it ends halted. -/
theorem sync_schedule {P : List (Op c)} (σ0 : WaveState c × (Nat → BitVec 8)) {n : Nat}
    (hb : ∀ i < n, ∀ o, P[i]? = some o → o.body.isEnd = false) (hn : n < P.length)
    (hend : ∃ g, P[n]? = some ⟨g, .endpgm⟩) :
    Reach P σ0 ⟨n, (srun (P.take n) σ0).1, (srun (P.take n) σ0).2, [], true⟩ ∧
      State.Halted ⟨n, (srun (P.take n) σ0).1, (srun (P.take n) σ0).2, [], true⟩ := by
  have key : ∀ i ≤ n, Reach P σ0 ⟨i, (srun (P.take i) σ0).1, (srun (P.take i) σ0).2, [], false⟩ := by
    intro i hi
    induction i with
    | zero => exact .init
    | succ i ih =>
      have hiP : i < P.length := by omega
      have hget : P[i]? = some P[i] := List.getElem?_eq_getElem hiP
      have := sync_op hget (hb i (by omega) _ hget) (ih (by omega))
      rw [List.take_add_one, hget, Option.toList_some, srun_append_one]
      exact this
  obtain ⟨g, hg⟩ := hend
  refine ⟨.step (key n (Nat.le_refl _)) (.endpgm hg (holds_nil g)), rfl, fun _ => rfl⟩

/-! ## Progress -/

/-- The program ends in `s_endpgm` at `n`, and no operation before `n` is `s_endpgm`. -/
structure Ends (P : List (Op c)) (n : Nat) : Prop where
  body : ∀ i < n, ∃ o, P[i]? = some o ∧ o.body.isEnd = false
  last : ∃ g, P[n]? = some ⟨g, .endpgm⟩

/-- The index stays at most `n`, and is `n` once `s_endpgm` has issued. -/
structure Bounds (n : Nat) (st : State c) : Prop where
  kle : st.k ≤ n
  kend : st.ended = true → st.k = n

theorem bounds_step {P : List (Op c)} {n : Nat} (hP : Ends P n) {st st' : State c}
    (hB : Bounds n st) (h : Step P st st') : Bounds n st' := by
  cases h with
  | @alu k s M out g f ho _ =>
    refine ⟨?_, fun h => by cases h⟩
    rcases Nat.lt_or_eq_of_le hB.kle with hk | hk
    · exact hk
    · subst hk
      obtain ⟨g', hg⟩ := hP.last
      rw [ho] at hg; cases hg
  | @issue k s M out g r adv ho _ _ =>
    refine ⟨?_, fun h => by cases h⟩
    rcases Nat.lt_or_eq_of_le hB.kle with hk | hk
    · exact hk
    · subst hk
      obtain ⟨g', hg⟩ := hP.last
      rw [ho] at hg; cases hg
  | @endpgm k s M out g ho _ =>
    refine ⟨hB.kle, fun _ => ?_⟩
    rcases Nat.lt_or_eq_of_le hB.kle with hk | hk
    · obtain ⟨o, ho', he⟩ := hP.body k hk
      rw [ho] at ho'; cases ho'; cases he
    · exact hk
  | capture => exact ⟨hB.kle, hB.kend⟩
  | complete => exact ⟨hB.kle, hB.kend⟩
  | idle => exact hB

theorem bounds_reach {P : List (Op c)} {n : Nat} (hP : Ends P n)
    {σ0 : WaveState c × (Nat → BitVec 8)} {st : State c} (h : Reach P σ0 st) : Bounds n st := by
  induction h with
  | init => exact ⟨Nat.zero_le _, fun h => by cases h⟩
  | step _ hs ih => exact bounds_step hP ih hs

/-- The lexicographic order on pairs. -/
def LexLt (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

def LexLe (a b : Nat × Nat) : Prop := LexLt a b ∨ a = b

theorem LexLt.trans_le {a b d : Nat × Nat} (h1 : LexLt a b) (h2 : LexLe b d) : LexLt a d := by
  rcases h2 with h2 | rfl
  · rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨by omega, by omega⟩
  · exact h1

theorem LexLe.trans {a b d : Nat × Nat} (h1 : LexLe a b) (h2 : LexLe b d) : LexLe a d := by
  rcases h1 with h1 | rfl
  · exact .inl (h1.trans_le h2)
  · exact h2

/-- There is no infinite descent in the lexicographic order. -/
theorem no_descent (g : Nat → Nat × Nat) (h : ∀ n, ∃ m, LexLt (g m) (g n)) : False := by
  have key : ∀ a b n, g n = (a, b) → False := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a iha =>
      intro b
      induction b using Nat.strongRecOn with
      | ind b ihb =>
        intro n hn
        obtain ⟨m, hm⟩ := h n
        rw [hn] at hm
        rcases hm with h1 | ⟨h1, h2⟩
        · exact iha _ h1 _ m rfl
        · exact ihb _ h2 m (Prod.ext h1 rfl)
  exact key _ _ 0 rfl

/-- The outstanding requests that are not captured. -/
def uncap (out : List (Pend c)) : Nat := (out.filter fun p => p.cap.isNone).length

/-- The measure of a state: the operations left (with `s_endpgm`), and twice the outstanding
requests plus the ones not captured. -/
def measure (n : Nat) (st : State c) : Nat × Nat :=
  (n + 1 - (st.k + if st.ended then 1 else 0), 2 * st.out.length + uncap st.out)

/-- **Every step other than `idle` makes the measure smaller.** -/
theorem step_measure {P : List (Op c)} {n : Nat} (hP : Ends P n) {st st' : State c}
    (hB : Bounds n st) (h : Step P st st') :
    st' = st ∨ LexLt (measure n st') (measure n st) := by
  have hB' := bounds_step hP hB h
  cases h with
  | alu =>
    right; left
    have := hB'.kle
    simp only [measure, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at this ⊢
    omega
  | issue =>
    right; left
    have := hB'.kle
    simp only [measure, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at this ⊢
    omega
  | endpgm =>
    right; left
    have := hB.kle
    simp only [measure, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at this ⊢
    omega
  | capture l₁ l₂ p hp _ =>
    right; right
    refine ⟨rfl, ?_⟩
    simp only [measure, uncap, List.filter_append, List.filter_cons, hp, Option.isNone_none,
      Option.isNone_some, ↓reduceIte, List.length_append, List.length_cons]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  | complete l₁ l₂ p sc hp _ =>
    right; right
    refine ⟨rfl, ?_⟩
    simp only [measure, uncap, List.filter_append, List.filter_cons, hp, Option.isNone_some,
      Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons]
    omega
  | idle => left; rfl

/-- **No deadlock.** A reachable state that has not halted has a step that changes it: the oldest
outstanding request captures or completes, or the next operation issues. -/
theorem no_deadlock {P : List (Op c)} {n : Nat} (hP : Ends P n)
    {σ0 : WaveState c × (Nat → BitVec 8)} {st : State c} (h : Reach P σ0 st) (hH : ¬ st.Halted) :
    ∃ st', Step P st st' ∧ st' ≠ st := by
  have hB := bounds_reach hP h
  obtain ⟨k, s, M, out, ended⟩ := st
  cases out with
  | cons p rest =>
    cases hc : p.cap with
    | none =>
      refine ⟨_, Step.capture [] rest p hc (fun _ _ => rfl), fun he => ?_⟩
      have := congrArg (fun st : State c => (st.out.head?).map (·.cap)) he
      simp [hc] at this
    | some sc =>
      refine ⟨_, Step.complete [] rest p sc hc (fun _ h => by cases h), fun he => ?_⟩
      have := congrArg (fun st : State c => st.out.length) he
      simp at this
  | nil =>
    cases ended with
    | true => exact absurd ⟨rfl, fun _ => rfl⟩ hH
    | false =>
      have hk : k ≤ n := hB.kle
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · obtain ⟨⟨g, b⟩, ho, he⟩ := hP.body k hk
        cases b with
        | alu f => exact ⟨_, .alu ho (holds_nil g), fun h' => by
            have := congrArg State.k h'; simp at this⟩
        | req r adv => exact ⟨_, .issue ho (holds_nil g) (fun _ h => by cases h), fun h' => by
            have := congrArg State.k h'; simp at this⟩
        | endpgm => cases he
      · obtain ⟨g, hg⟩ := hP.last
        exact ⟨_, .endpgm hg (holds_nil g), fun h' => by
          have := congrArg State.ended h'; simp at this⟩

/-- **The mode can halt**: the synchronous schedule halts. -/
theorem can_halt {P : List (Op c)} {n : Nat} (hP : Ends P n) (σ0 : WaveState c × (Nat → BitVec 8)) :
    ∃ st, Reach P σ0 st ∧ st.Halted := by
  have hn : n < P.length := by
    obtain ⟨g, hg⟩ := hP.last
    exact (List.getElem?_eq_some_iff.1 hg).1
  have := sync_schedule σ0 (fun i hi o ho => by
    obtain ⟨o', ho', he⟩ := hP.body i hi
    rw [ho] at ho'; cases ho'; exact he) hn hP.last
  exact ⟨_, this.1, this.2⟩

theorem measure_mono {P : List (Op c)} {n : Nat} (hP : Ends P n)
    {σ0 : WaveState c × (Nat → BitVec 8)} {f : Nat → State c} (hrun : Run P σ0 f)
    (hreach : ∀ i, Reach P σ0 (f i)) (a : Nat) :
    ∀ m, a ≤ m → LexLe (measure n (f m)) (measure n (f a)) := by
  intro m hm
  induction m with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact .inr rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hm with hm | hm
    · have ih' := ih (by omega)
      rcases step_measure hP (bounds_reach hP (hreach m)) (hrun.2 m) with h | h
      · rw [h]; exact ih'
      · exact .inl (h.trans_le ih')
    · subst hm; exact .inr rfl

theorem exists_change {f : Nat → State c} {a : Nat} : ∀ m, a ≤ m → f m ≠ f a →
    ∃ i, a ≤ i ∧ f (i + 1) ≠ f i := by
  intro m
  induction m with
  | zero =>
    intro hm hne
    have : a = 0 := by omega
    subst this
    exact absurd rfl hne
  | succ m ih =>
    intro hm hne
    by_cases ham : a = m + 1
    · subst ham; exact absurd rfl hne
    by_cases hf : f (m + 1) = f m
    · exact ih (by omega) (by rw [← hf]; exact hne)
    · exact ⟨m, by omega, hf⟩

theorem run_reach {P : List (Op c)} {σ0 : WaveState c × (Nat → BitVec 8)} {f : Nat → State c}
    (hrun : Run P σ0 f) : ∀ i, Reach P σ0 (f i)
  | 0 => by rw [hrun.1]; exact .init
  | i + 1 => .step (run_reach hrun i) (hrun.2 i)

/-- **Every fair run halts.** -/
theorem fair_run_halts {P : List (Op c)} {n : Nat} (hP : Ends P n)
    {σ0 : WaveState c × (Nat → BitVec 8)} {f : Nat → State c} (hrun : Run P σ0 f)
    (hfair : Fair f) : ∃ i, (f i).Halted := by
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ i, ¬ (f i).Halted := fun i hi => hno ⟨i, hi⟩
  have hreach := run_reach hrun
  apply no_descent (fun i => measure n (f i))
  intro a
  have hch : ∃ i, a ≤ i ∧ f (i + 1) ≠ f i := by
    cases hout : (f a).out with
    | nil => exact hfair.sched a (hno' a) hout
    | cons p rest =>
      have hp : p ∈ (f a).out := by rw [hout]; exact List.mem_cons_self
      obtain ⟨m, hm, hgone⟩ := hfair.complete a p hp
      exact exists_change m hm fun he => hgone p (by rw [he]; exact hp) rfl
  obtain ⟨i, hi, hne⟩ := hch
  rcases step_measure hP (bounds_reach hP (hreach i)) (hrun.2 i) with h | h
  · exact absurd h hne
  · exact ⟨i + 1, h.trans_le (measure_mono hP hrun hreach a i hi)⟩

/-! ## Counted requests -/

/-- Every request of the program is counted, with at least one token. -/
def Counted (P : List (Op c)) : Prop :=
  ∀ (i : Nat) (g : Guard) (r : Req c) (adv : WaveState c → WaveState c),
    P[i]? = some ⟨g, .req r adv⟩ → r.ctr.isSome = true ∧ 0 < r.inc

/-- Every outstanding request is a request of the program at its index. -/
def OutOk (P : List (Op c)) (out : List (Pend c)) : Prop :=
  ∀ p ∈ out, ∃ g adv, P[p.j]? = some ⟨g, .req p.r adv⟩

theorem outOk_step {P : List (Op c)} {st st' : State c} (hO : OutOk P st.out) (h : Step P st st') :
    OutOk P st'.out := by
  cases h with
  | alu => exact hO
  | @issue k s M out g r adv ho _ _ =>
    intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hO p hp
    · exact ⟨g, adv, ho⟩
  | endpgm => exact hO
  | capture l₁ l₂ p _ _ =>
    intro q hq
    simp only [List.mem_append, List.mem_cons] at hq
    rcases hq with hq | rfl | hq
    · exact hO q (by simp [hq])
    · exact hO p (by simp)
    · exact hO q (by simp [hq])
  | complete l₁ l₂ p _ _ _ =>
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with hq | hq
    · exact hO q (by simp [hq])
    · exact hO q (by simp [hq])
  | idle => exact hO

theorem outOk_reach {P : List (Op c)} {σ0 : WaveState c × (Nat → BitVec 8)} {st : State c}
    (h : Reach P σ0 st) : OutOk P st.out := by
  induction h with
  | init => intro p hp; cases hp
  | step _ hs ih => exact outOk_step ih hs

/-- **A halted state has nothing outstanding** when every request is counted. -/
theorem halted_out {P : List (Op c)} (hC : Counted P) {σ0 : WaveState c × (Nat → BitVec 8)}
    {st : State c} (h : Reach P σ0 st) (hH : st.Halted) : st.out = [] := by
  have hO := outOk_reach h
  cases hout : st.out with
  | nil => rfl
  | cons p rest =>
    exfalso
    obtain ⟨g, adv, hp⟩ := hO p (by rw [hout]; exact List.mem_cons_self)
    obtain ⟨hs, hinc⟩ := hC _ _ _ _ hp
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    have h0 := hH.2 x
    rw [hout] at h0
    simp only [count, List.filter_cons, hx, beq_self_eq_true, ↓reduceIte, List.map_cons,
      List.sum_cons] at h0
    omega

end RjIsa.Machine.AsyncMode
