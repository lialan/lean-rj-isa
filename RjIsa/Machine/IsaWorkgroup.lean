-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Workgroup
import RjIsa.Machine.Isa

/-!
# A compute unit with several resident waves, over the ISA bundle

`RjIsa.Machine.Workgroup` for any `Isa`: `Isa.stepCu` is `stepCu` (one `ComputeUnitCore::step()`
with every resident wave, `docs/machine.md`, "Workgroups") with the ISA's one-wave issue
(`Isa.issue`), the ISA's retry (`Isa.tick`) and the ISA's pipelines (`Isa.Pend`, `pendScalar`).
The CU state is `CuStateOf I.Pend c` (`Isa.CuState`); the gfx950 one, `CuState c`, is its
`Pend := Mem.Pending` instance.

The steps that do not depend on the ISA (the inputs' releases, `update_wf_states` and the barrier
pass, `abort_dispatch`) are the gfx950 ones over any retained request (`CuStateOf.*`,
`Isa.abortDispatch`, `Isa.updateCu`, ...). At `Isa.cdna4` every definition is the gfx950 one
(`cdna4_stepCu`, `cdna4_runCu`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4204-4356 @ e74d2436
-/

namespace RjIsa.Machine

open RjIsa.Exec RjIsa.Mem

variable {P : Type} {c : WaveConfig}

namespace Isa

/-! ## The ISA-independent steps -/

/-- `abortDispatch` over any retained request.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1571-1590 @ e74d2436 -/
def abortDispatch (did : BitVec 32) (s : Status) (st : CuStateOf P c) (ev : Array (Nat × Status)) :
    CuStateOf P c × Array (Nat × Status) :=
  st.ids.foldl (fun (acc : CuStateOf P c × Array (Nat × Status)) i =>
    match acc.1.slot? i with
    | some sl =>
      if !sl.wave.isHalted && sl.wave.ident.dispatchId == did then
        (acc.1.setSlot i { cancelSlot sl with retained := none }, acc.2.push (i, s))
      else acc
    | none => acc) (st, ev)

/-- `settle` over any retained request. -/
def settle (i : Nat) (did : BitVec 32) (s : Status) (st : CuStateOf P c)
    (ev : Array (Nat × Status)) : CuStateOf P c × Array (Nat × Status) :=
  match s with
  | .live => (st, ev)
  | .cancelled _ => abortDispatch did s st (ev.push (i, s))
  | s => (st, ev.push (i, s))

/-- `applyReleases` over any retained request. -/
def applyReleases (inp : WgInputs) (n : Nat) (st : CuStateOf P c) :
    CuStateOf P c × Array (Nat × Status) :=
  st.ids.foldl (fun (acc : CuStateOf P c × Array (Nat × Status)) i =>
    match acc.1.slot? i with
    | some sl =>
      if sl.wave.isHalted then acc
      else
        let w := (inp.releases n i).foldl releaseCounter sl.wave
        (acc.1.setSlot i { sl with wave := w }, if w.isHalted then acc.2.push (i, .halted) else acc.2)
    | none => acc) (st, #[])

/-- `barrierComplete` over any retained request. -/
def barrierComplete (slots : Array (Option (SlotOf P c))) (s : WaveState c) : Bool :=
  slots.all fun o => match o with
    | some t => !sameWorkgroup s t.wave || t.wave.isHalted || atBarrier t.wave
    | none => true

/-- `releaseBarrier` over any retained request. -/
def releaseBarrier (slots : Array (Option (SlotOf P c))) (s : WaveState c) :
    Array (Option (SlotOf P c)) :=
  slots.map fun o => o.map fun t =>
    if sameWorkgroup s t.wave && atBarrier t.wave then { t with wave := t.wave.setRunState .running }
    else t

/-- `barrierPass` over any retained request.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2931-2981 @ e74d2436 -/
def barrierPass (slots : Array (Option (SlotOf P c))) : Array (Option (SlotOf P c)) :=
  (List.range slots.size).foldl (fun slots i =>
    match slots[i]?.bind id with
    | some sl =>
      if atBarrier sl.wave && barrierComplete slots sl.wave then releaseBarrier slots sl.wave
      else slots
    | none => slots) slots

/-- `updateCu` (step 2, `update_wf_states`) over any retained request.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2883-2906 @ e74d2436 -/
def updateCu (st : CuStateOf P c) (ev : Array (Nat × Status)) :
    CuStateOf P c × Array (Nat × Status) :=
  let (st, ev) := st.ids.foldl (fun (acc : CuStateOf P c × Array (Nat × Status)) i =>
    match acc.1.slot? i with
    | some sl =>
      if sl.wave.isHalted then acc
      else
        let w := updateFirst sl.wave
        (acc.1.setSlot i { sl with wave := w }, if w.isHalted then acc.2.push (i, .halted) else acc.2)
    | none => acc) ({ st with cu := { st.cu with cycle := st.cu.cycle + 1 } }, ev)
  ({ st with slots := barrierPass st.slots }, ev)

/-! ## The steps of an ISA -/

variable (I : Isa)

/-- A CU state of the ISA. -/
abbrev CuState (c : WaveConfig) := CuStateOf I.Pend c

/-- Queue slot `i`'s newly retained request at the back of its pipeline's queue (`CuState.enqueue`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:199-252 @ e74d2436 -/
def enqueue (st : I.CuState c) (i : Nat) (r : I.Retained) : I.CuState c :=
  if I.pendScalar r.pending then { st with scalarQ := st.scalarQ ++ [i] }
  else if I.pendTensor r.pending then { st with tensorQ := st.tensorQ ++ [i] }
  else { st with globalQ := st.globalQ ++ [i] }

/-- One pass of `MemoryPipeline::retry_entries` over a queue (`Machine.retryPass`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:419-479 @ e74d2436 -/
def retryPass : Nat → List Nat → List Nat → I.CuState c → Array (Nat × Status) →
    Except (Nat × Gap) (List Nat × I.CuState c × Array (Nat × Status))
  | 0, q, back, st, ev => .ok (q ++ back, st, ev)
  | _ + 1, [], back, st, ev => .ok (back, st, ev)
  | k + 1, i :: q, back, st, ev =>
    match st.slot? i with
    | none => retryPass k q back st ev
    | some sl =>
      match sl.retained with
      | none => retryPass k q back st ev
      | some _ =>
        let did := sl.wave.ident.dispatchId
        let mem := st.cu.mem
        let st := { st with slots := st.slots.set! i none, cu := { st.cu with mem := default } }
        match I.tick sl mem with
        | .error g => .error (i, g)
        | .ok (sl', mem, s) =>
          let st := { st.setSlot i sl' with cu := { st.cu with mem } }
          if !s.isLive then
            let (st, ev) := settle i did s st ev
            .ok (q ++ back, st, ev)
          else if sl'.retained.isSome then retryPass k q (back ++ [i]) st ev
          else retryPass k q back st ev

/-- Step 1: `tick_pipelines` (`Machine.tickCu`), then the tensor DMA pipeline when the CU has one
(`tensorPipe`; the local pipeline never keeps a request).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1682-1697 @ e74d2436 -/
def tickCu (st : I.CuState c) (ev : Array (Nat × Status)) :
    Except (Nat × Gap) (I.CuState c × Array (Nat × Status)) := do
  let (sq, st, ev) ← I.retryPass st.scalarQ.length st.scalarQ [] st ev
  let st := { st with scalarQ := sq }
  let (gq, st, ev) ← I.retryPass st.globalQ.length st.globalQ [] st ev
  if I.tensorPipe then
    let st := { st with globalQ := gq }
    let (tq, st, ev) ← I.retryPass st.tensorQ.length st.tensorQ [] st ev
    return ({ st with tensorQ := tq }, ev)
  else return ({ st with globalQ := gq }, ev)

/-- Step 3: the slot loop of `step_impl` (`Machine.issueSlots`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4218-4321 @ e74d2436 -/
def issueSlots (table : Nat → Option I.Form) (inp : Inputs) (n : Nat) :
    List Nat → I.CuState c → Array (Nat × Status) →
    Except (Nat × Gap) (I.CuState c × Array (Nat × Status))
  | [], st, ev => .ok (st, ev)
  | i :: is, st, ev =>
    match st.slot? i with
    | none => issueSlots table inp n is st ev
    | some sl =>
      if sl.wave.run == .running && !sl.wave.debugPaused then
        if sl.wave.sleep.cycles != 0 then
          issueSlots table inp n is (st.setSlot i { sl with wave := tickSleep sl.wave }) ev
        else
          let did := sl.wave.ident.dispatchId
          let held := sl.retained.isSome
          let cu := st.cu
          let st := { st with slots := st.slots.set! i none, cu := default }
          match I.issue table inp n sl cu with
          | .error g => .error (i, g)
          | .ok (sl', cu, s) =>
            let st := { st.setSlot i sl' with cu }
            let st := match held, sl'.retained with
              | false, some r => I.enqueue st i r
              | _, _ => st
            let (st, ev) := settle i did s st ev
            issueSlots table inp n is st ev
      else issueSlots table inp n is st ev

/-- `issueSlots` with the slot's keys and the CU state taken out through calls the compiler does
not inline (`Machine.issueSlotsF`). -/
def issueSlotsF (table : Nat → Option I.Form) (inp : Inputs) (n : Nat) :
    List Nat → I.CuState c → Array (Nat × Status) →
    Except (Nat × Gap) (I.CuState c × Array (Nat × Status))
  | [], st, ev => .ok (st, ev)
  | i :: is, st, ev =>
    match st.slot? i with
    | none => issueSlotsF table inp n is st ev
    | some sl =>
      if sl.wave.run == .running && !sl.wave.debugPaused then
        if sl.wave.sleep.cycles != 0 then
          issueSlotsF table inp n is (st.setSlot i { sl with wave := tickSleep sl.wave }) ev
        else
          let (did, held, sl) := sl.keys
          let (cu, st) := st.takeForIssue i
          match I.issue table inp n sl cu with
          | .error g => .error (i, g)
          | .ok (sl', cu, s) =>
            let st := { st.setSlot i sl' with cu }
            let st := match held, sl'.retained with
              | false, some r => I.enqueue st i r
              | _, _ => st
            let (st, ev) := settle i did s st ev
            issueSlotsF table inp n is st ev
      else issueSlotsF table inp n is st ev

theorem issueSlotsF_eq (table : Nat → Option I.Form) (inp : Inputs) (n : Nat) :
    ∀ (is : List Nat) (st : I.CuState c) (ev : Array (Nat × Status)),
      I.issueSlotsF table inp n is st ev = I.issueSlots table inp n is st ev
  | [], _, _ => rfl
  | i :: is, st, ev => by
    simp only [issueSlotsF, issueSlots, issueSlotsF_eq table inp n is]
    rfl

@[csimp] theorem issueSlots_csimp : @issueSlots = @issueSlotsF := by
  funext c I table inp n is st ev
  exact (issueSlotsF_eq I table inp n is st ev).symm

/-- One `step()` of the CU (`Machine.stepCu`). -/
def stepCu (table : Nat → Option I.Form) (inp : WgInputs) (st : I.CuState c) :
    Except (Nat × Gap) (I.CuState c × CuStep) := do
  let n := st.cu.steps
  let st := { st with cu := { st.cu with steps := n + 1 } }
  let (st, ev) := applyReleases inp n st
  let (st, ev) ← I.tickCu st ev
  let (st, ev) := updateCu st ev
  let (st, ev) ← I.issueSlots table inp.issueInputs n st.ids st ev
  return (st, { ret := st.runnable, ended := ev })

/-- At most `fuel` steps of the CU (`Machine.runCu`). A gap ends the run with an empty CU, as
`Machine.runCu`'s does: the step moves the slot and the memory system out of the CU state, and
keeping the state before each step would copy what every step updates. -/
def runCu (table : Nat → Option I.Form) (inp : WgInputs) (stop : I.CuState c → Bool) :
    Nat → I.CuState c → Array (Nat × Nat × Status) →
    I.CuState c × CuEnd × Array (Nat × Nat × Status)
  | 0, st, acc => (st, .fuel, acc)
  | fuel + 1, st, acc =>
    let n := st.cu.steps
    match I.stepCu table inp st with
    | .error (i, g) => (default, .gap i g, acc)
    | .ok (st', r) =>
      let acc := r.ended.foldl (fun acc (i, s) => acc.push (n, i, s)) acc
      if st'.allHalted then (st', .done, acc)
      else if stop st' then (st', .stopped, acc)
      else if !r.ret then (st', .idle, acc)
      else runCu table inp stop fuel st' acc

/-- `runCu` with the step count read through `CuStateOf.stepsOf` (`Machine.runCuF`). -/
def runCuF (table : Nat → Option I.Form) (inp : WgInputs) (stop : I.CuState c → Bool) :
    Nat → I.CuState c → Array (Nat × Nat × Status) →
    I.CuState c × CuEnd × Array (Nat × Nat × Status)
  | 0, st, acc => (st, .fuel, acc)
  | fuel + 1, st, acc =>
    let (n, st) := st.stepsOf
    match I.stepCu table inp st with
    | .error (i, g) => (default, .gap i g, acc)
    | .ok (st', r) =>
      let acc := r.ended.foldl (fun acc (i, s) => acc.push (n, i, s)) acc
      if st'.allHalted then (st', .done, acc)
      else if stop st' then (st', .stopped, acc)
      else if !r.ret then (st', .idle, acc)
      else runCuF table inp stop fuel st' acc

theorem runCuF_eq (table : Nat → Option I.Form) (inp : WgInputs) (stop : I.CuState c → Bool) :
    ∀ (fuel : Nat) (st : I.CuState c) (acc : Array (Nat × Nat × Status)),
      I.runCuF table inp stop fuel st acc = I.runCu table inp stop fuel st acc
  | 0, _, _ => rfl
  | fuel + 1, st, acc => by
    simp only [runCuF, runCu, runCuF_eq table inp stop fuel]
    rfl

@[csimp] theorem runCu_csimp : @runCu = @runCuF := by
  funext c I table inp stop fuel st acc
  exact (runCuF_eq I table inp stop fuel st acc).symm

/-! ## gfx950

At `cdna4` the CU is the gfx950 CU. The copies have the same bodies as the gfx950 definitions but
their own match auxiliaries, so each equation goes down to the lambdas (`congr`, `funext`) and
splits the matches in step; the steps that issue or retry rewrite with `cdna4_issue_apply` and
`cdna4_tick_apply`. -/

/-- Split the matches of two copies of a definition in step. -/
local macro "split_same" : tactic =>
  `(tactic| repeat (first | rfl | (split <;> (try (rename_i h; simp only [h])))))

theorem cdna4_slot? (st : Machine.CuState c) (i : Nat) : CuStateOf.slot? st i = st.slot? i := rfl

theorem cdna4_setSlot (st : Machine.CuState c) (i : Nat) (sl : Machine.Slot c) :
    CuStateOf.setSlot st i sl = st.setSlot i sl := rfl

theorem cdna4_ids (st : Machine.CuState c) : CuStateOf.ids st = st.ids := rfl

theorem cdna4_runnable (st : Machine.CuState c) : CuStateOf.runnable st = st.runnable := by
  simp only [CuStateOf.runnable, CuState.runnable]
  congr
  funext o
  cases o <;> rfl

theorem cdna4_allHalted (st : Machine.CuState c) : CuStateOf.allHalted st = st.allHalted := by
  simp only [CuStateOf.allHalted, CuState.allHalted]
  congr
  funext o
  cases o <;> rfl

theorem cdna4_abortDispatch (did : BitVec 32) (s : Status) (st : Machine.CuState c)
    (ev : Array (Nat × Status)) :
    Isa.abortDispatch did s st ev = Machine.abortDispatch did s st ev := by
  simp only [Isa.abortDispatch, Machine.abortDispatch, cdna4_ids]
  congr
  funext acc i
  simp only [cdna4_slot?, cdna4_setSlot]
  split_same

theorem cdna4_settle (i : Nat) (did : BitVec 32) (s : Status) (st : Machine.CuState c)
    (ev : Array (Nat × Status)) : Isa.settle i did s st ev = Machine.settle i did s st ev := by
  simp only [Isa.settle, Machine.settle, cdna4_abortDispatch]
  split_same

theorem cdna4_applyReleases (inp : WgInputs) (n : Nat) (st : Machine.CuState c) :
    Isa.applyReleases inp n st = Machine.applyReleases inp n st := by
  simp only [Isa.applyReleases, Machine.applyReleases, cdna4_ids]
  congr
  funext acc i
  simp only [cdna4_slot?, cdna4_setSlot]
  split_same

theorem cdna4_barrierComplete (slots : Array (Option (Machine.Slot c))) (s : WaveState c) :
    Isa.barrierComplete slots s = Machine.barrierComplete slots s := by
  simp only [Isa.barrierComplete, Machine.barrierComplete]
  congr
  funext o
  cases o <;> rfl

theorem cdna4_releaseBarrier (slots : Array (Option (Machine.Slot c))) (s : WaveState c) :
    Isa.releaseBarrier slots s = Machine.releaseBarrier slots s := rfl

theorem cdna4_barrierPass (slots : Array (Option (Machine.Slot c))) :
    Isa.barrierPass slots = Machine.barrierPass slots := by
  simp only [Isa.barrierPass, Machine.barrierPass]
  congr
  funext slots i
  simp only [cdna4_barrierComplete, cdna4_releaseBarrier]
  split_same

theorem cdna4_updateCu (st : Machine.CuState c) (ev : Array (Nat × Status)) :
    Isa.updateCu st ev = Machine.updateCu st ev := by
  simp only [Isa.updateCu, Machine.updateCu, cdna4_ids, cdna4_barrierPass]
  congr <;> funext acc i <;> simp only [cdna4_slot?, cdna4_setSlot] <;> split_same

theorem cdna4_enqueue (st : Machine.CuState c) (i : Nat) (r : Machine.Retained) :
    cdna4.enqueue st i r = st.enqueue i r := by
  cases r with
  | mk p tokens issuePc => cases p <;> rfl

theorem cdna4_retryPass_apply : ∀ (k : Nat) (q back : List Nat) (st : Machine.CuState c)
    (ev : Array (Nat × Status)),
    cdna4.retryPass k q back st ev = Machine.retryPass k q back st ev
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | k + 1, i :: q, back, st, ev => by
    simp only [retryPass, Machine.retryPass, cdna4_tick_apply, cdna4_retryPass_apply k,
      cdna4_slot?, cdna4_setSlot, cdna4_settle]
    split_same

theorem cdna4_tickCu (st : Machine.CuState c) (ev : Array (Nat × Status)) :
    cdna4.tickCu st ev = Machine.tickCu st ev := by
  simp only [tickCu, Machine.tickCu, cdna4_retryPass_apply]
  split_same

theorem cdna4_issueSlots_apply (table : Nat → Option Exec.Cdna4.Form) (inp : Inputs) (n : Nat) :
    ∀ (is : List Nat) (st : Machine.CuState c) (ev : Array (Nat × Status)),
      cdna4.issueSlots table inp n is st ev = Machine.issueSlots table inp n is st ev
  | [], _, _ => rfl
  | i :: is, st, ev => by
    simp only [issueSlots, Machine.issueSlots, cdna4_issue_apply,
      cdna4_issueSlots_apply table inp n is, cdna4_slot?, cdna4_setSlot, cdna4_settle]
    split_same
    all_goals first
      | (simp only [cdna4_enqueue, Option.some.injEq] at *; subst_vars; rfl)
      | (exfalso; simp_all)

theorem cdna4_stepCu_apply (table : Nat → Option Exec.Cdna4.Form) (inp : WgInputs)
    (st : Machine.CuState c) : cdna4.stepCu table inp st = Machine.stepCu table inp st := by
  simp only [stepCu, Machine.stepCu, cdna4_tickCu, cdna4_issueSlots_apply, cdna4_applyReleases,
    cdna4_updateCu, cdna4_ids, cdna4_runnable]
  split_same

theorem cdna4_stepCu : @stepCu c cdna4 = @Machine.stepCu c := by
  funext table inp st
  exact cdna4_stepCu_apply table inp st

theorem cdna4_runCu_apply (table : Nat → Option Exec.Cdna4.Form) (inp : WgInputs)
    (stop : Machine.CuState c → Bool) :
    ∀ (fuel : Nat) (st : Machine.CuState c) (acc : Array (Nat × Nat × Status)),
      cdna4.runCu table inp stop fuel st acc = Machine.runCu table inp stop fuel st acc
  | 0, _, _ => rfl
  | fuel + 1, st, acc => by
    simp only [runCu, Machine.runCu, cdna4_stepCu_apply, cdna4_runCu_apply table inp stop fuel,
      cdna4_allHalted]
    split_same

theorem cdna4_runCu : @runCu c cdna4 = @Machine.runCu c := by
  funext table inp stop fuel st acc
  exact cdna4_runCu_apply table inp stop fuel st acc

end Isa

end RjIsa.Machine
