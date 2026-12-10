-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Cdna5.Isa
import RjIsaTest.O2.Replay
import RjIsaTest.O2.Cdna5Policy
import RjIsaTest.O1.Cdna5Compare

/-!
# cdna5 O2 region records: replay on the gfx1250 machine

One cdna5 O2 record (`oracle/region/rec/cdna5/README.md`) is one native run of a region on a
one-wave gfx1250 CU. The replay (`verdict`) parses the record (`RjIsaTest.O2.Cdna5.parse`: shape,
configuration, register round trip, memory setup) and runs the gfx1250 machine (`Isa.cdna5`) for
the record's step budget:

* the wave: the record's pre-state on the seed's background with the case's memory setup, process
  id and cluster placement (`withCase`);
* the memory: the recorder's address space (`RjIsaTest.O2.regionMemSys`: the gfx1250 region
  recorder builds its code pages, data pre-images and injected outcomes as the gfx950 one does,
  over the layout the record carries);
* the inputs: the case's counter releases (`releases`), a barrier that completes at every step (a
  one-wave workgroup), no clock values (the record's `env` holds none), the CU values of a CU
  without an engine or a doorbell resolver (`Inputs.cuValues` = `none`, as the recorder's CU).

`runExt` is `Isa.run` that also keeps the setreg latch and MODE after each step (`latchMode`), the
two fields a cdna5 step record adds; `runExt_run` proves that dropping them gives `Isa.run`.

`compareRun` compares what `RjIsaTest.O2.Cdna5.comparedParts` lists: how the run ended, every step
record, the instructions that reached execution, the final register state and wave fields (exact,
`RjIsaTest.O2.Cdna5.comparator`), the effects, the backing access log, the fault reports, the
memory-violation offers, the fetch, translation-fault, execution-failure and aperture-violation
counts, the touched data pages and their final bytes and the final LDS bytes; the machine must
read no clock value. The machine has no cluster multicast engine: a record with a cluster that
the machine runs to its end is a gap (`multicastGap`), never a pass. A run that stops at a pending
gap (`pendingGaps`: the memory issue) is compared up to the gap (`comparePrefix`): a difference
there is a failure, agreement leaves the record pending.
-/

namespace RjIsaTest.O2.Cdna5

open Lean RjIsa RjIsa.Mem RjIsa.Machine RjIsaTest.O1 RjIsaTest.O1.Mem

variable {c : WaveConfig}

/-- `Isa.run` that also records `ext` of the state after each recorded step. -/
def runExt (I : Isa) {α : Type} (ext : I.State c → Status → α) (table : Nat → Option I.Form)
    (inp : Inputs) : Nat → I.State c → Array (StepRec × α) →
    I.State c × RunEnd × Array (StepRec × α)
  | 0, st, recs => (st, .budget, recs)
  | n + 1, st, recs =>
    let (st', s) := I.step table inp st
    match s with
    | .gap g => (st', .status (.gap g), recs)
    | .live =>
      let r := Isa.stepRec st' .live
      if r.ret then runExt I ext table inp n st' (recs.push (r, ext st' .live))
      else (st', .idle, recs.push (r, ext st' .live))
    | s => (st', .status s, recs.push (Isa.stepRec st' s, ext st' s))

/-- `runExt` is `Isa.run` with the extra fields dropped. -/
theorem runExt_run (I : Isa) {α : Type} (ext : I.State c → Status → α)
    (table : Nat → Option I.Form) (inp : Inputs) :
    ∀ (n : Nat) (st : I.State c) (recs : Array (StepRec × α)),
      (fun x => (x.1, x.2.1, x.2.2.map Prod.fst)) (runExt I ext table inp n st recs) =
        I.run table inp n st (recs.map Prod.fst)
  | 0, _, _ => rfl
  | n + 1, st, recs => by
    simp only [runExt, Isa.run]
    rcases I.step table inp st with ⟨st', s⟩
    cases s with
    | gap g => rfl
    | live =>
      by_cases h : (Isa.stepRec st' .live).ret = true
      · have ih := runExt_run I ext table inp n st' (recs.push (Isa.stepRec st' .live, ext st' .live))
        simp only [Array.map_push] at ih
        simp only [h, ite_true]
        exact ih
      · simp [h, Array.map_push]
    | halted => simp only [Array.map_push]
    | cancelled f => simp only [Array.map_push]

/-- The pending gap reasons (`pendingGaps`) are the ones the gfx1250 machine reports for a memory
issue and a retry. -/
theorem memIssueGap_pending (t : Nat → Option Exec.Cdna5.Form) (w : Array (BitVec 32))
    (s : WaveState c) (m : MemSys) :
    (match Machine.Cdna5.memIssueGap c t w s m with
     | .error g => pendingGaps.any (·.1 == g.reason)
     | .ok _ => false) = true := by
  simp [Machine.Cdna5.memIssueGap, pendingGaps]

theorem retryStepGap_pending (tokens : List WaitCounterType) (pc : BitVec 64) (s : WaveState c)
    (p : Pending) (m : MemSys) (t : Issue.Trace) (fx : Exec.Effects) :
    (match Machine.Cdna5.retryStepGap tokens pc s p m t fx with
     | .error g => pendingGaps.any (·.1 == g.reason)
     | .ok _ => false) = true := by
  simp [Machine.Cdna5.retryStepGap, pendingGaps]

/-- What a cdna5 step record adds: the setreg latch and MODE after the step (`false` and 0 on the
step that halts or cancels the wave, whose record holds only the return value and the run state). -/
def latchMode (st : Isa.cdna5.State c) : Status → Bool × BitVec 32
  | .halted | .cancelled _ => (false, 0)
  | _ => (st.slot.wave.ext.setregVgprMsbHazard, st.slot.wave.mode)

def stepJson (r : StepRec × Bool × BitVec 32) : Json :=
  Json.mkObj [("ret", .bool r.1.ret), ("run", .str (runName' r.1.run)), ("pc", .str (hex64 r.1.pc)),
    ("wait", toJson ((counters r.1.wait).toList.map (·.toNat))), ("sleep", toJson r.1.sleep.toNat),
    ("hazard", .bool r.2.1), ("mode", .str (hex32 r.2.2))]

/-- The gap of a record with a cluster that the machine ran to its end. -/
def multicastGap : String := "the cluster multicast engine is not modeled"

/-- The machine's inputs for a parsed record (module docstring). -/
def inputsOf (p : Parsed c) : Inputs :=
  { releases := fun n => (p.releases.filter (·.1 == n)).map (·.2) }

/-- Compare a finished run with the record (module docstring); `none` when they agree. -/
def compareRun (p : Parsed c) (st : Isa.cdna5.State c) (e : RunEnd)
    (recs : Array (StepRec × Bool × BitVec 32)) : Except String (Option String) := do
  let r := p.record
  let j := r.json
  let arr (k : String) : Except String (Array Json) := do (← j.getObjVal? k).getArr?
  let nat (k : String) : Except String Nat := do (← j.getObjVal? k).getNat?
  if p.outcome != runEndName e then return some s!"outcome: want {p.outcome} got {runEndName e}"
  if let some d := compareArr "steps" (← arr "steps") (recs.map stepJson) then return some d
  if let some d := compareArr "executed" (← arr "executed") (st.slot.obs.executed.map executedJson) then
    return some d
  if let some d := RjIsaTest.O1.Cdna5.compareStates comparator noNanAllowance r [] p.post
      st.slot.wave then
    return some s!"state: {d}"
  let fx ← j.getObjVal? "effects"
  for (k, v) in effectsOf st e (recs.map (·.1)) do
    let w := fx.getObjValD k
    if !jeq w v then return some s!"effects.{k}: want {w.compress} got {v.compress}"
  let ms := st.cu.mem
  let wantAcc ← (← arr "accesses").mapM (parseFields accessFields)
  if let some d := compareRows "accesses" wantAcc (ms.vm.log.map accessVals)
      (compareFields accessFields .exact) then return some d
  if let some d := compareArr "faults" (← arr "faults") (ms.vm.faults.map faultJson) then return some d
  if let some d := compareArr "memviol" (← arr "memviol") (st.slot.obs.memviol.map memviolJson) then
    return some d
  for (k, w, g) in [("fetches", ← nat "fetches", ms.vm.fetches),
      ("translation_faults", ← nat "translation_faults", ms.vm.translationFaults),
      ("execution_failures", ← nat "execution_failures", st.slot.obs.executionFailures),
      ("aperture_violations", ← nat "aperture_violations", st.slot.obs.apertureViolations)] do
    if w != g then return some s!"{k}: want {w} got {g}"
  let wantTouched ← (← arr "pages_touched").mapM fun x => do hexPrefixed 16 (← x.getStr?)
  let touched := ms.vm.pages.qsort (· < ·)
  if wantTouched != touched then
    return some s!"pages_touched: want {wantTouched} got {touched}"
  let wantPages ← (← arr "pages").mapM (parseRun "addr" 16)
  unless runsEq (pageRuns r.seed p.setup ms.vm touched) wantPages do
    return some "pages: final bytes differ"
  let ldsPre := ldsInitial r.seed p.setup.layout.ldsBytes p.setup.ldsInit
  let ldsPost : ByteArray := ⟨ms.lds.map (·.toNat.toUInt8)⟩
  unless runsEq (diffRuns 0 ldsPre ldsPost) (← (← arr "lds").mapM (parseRun "off" 8)) do
    return some "lds: final bytes differ"
  if !st.slot.obs.cycleReads.isEmpty || st.cu.cursor.shaderCycles != 0 ||
      st.cu.cursor.realtime != 0 then
    return some "clock reads: the machine read a clock value the record does not hold"
  return none

/-- A run that stopped at a pending gap: the steps before it must be the record's first steps and
the instructions that reached execution before it the record's first ones (the gap step's own
instruction is not in the machine's list). -/
def comparePrefix (j : Json) (st : Isa.cdna5.State c) (recs : Array (StepRec × Bool × BitVec 32)) :
    Except String (Option String) := do
  let want ← (← j.getObjVal? "steps").getArr?
  if let some d := compareArr "steps before the pending gap" (want.extract 0 recs.size)
      (recs.map stepJson) then return some d
  let got := st.slot.obs.executed.map executedJson
  let wantEx ← (← j.getObjVal? "executed").getArr?
  if let some d := compareArr "executed before the pending gap" (wantEx.extract 0 got.size) got then
    return some d
  return none

/-- The verdict of one record on a cdna5 class table: the machine's run compared with it; at a
pending gap (`pendingGaps`), the run up to the gap (`comparePrefix`). With it, the number of step
records the machine produced (compared with the record's unless the verdict is another gap). -/
def verdict (table : Nat → Option Exec.Cdna5.Form) (j : Json) : Except String (Verdict × Nat) := do
  let ⟨c, p⟩ ← parse j
  let ms := regionMemSys p.record.seed p.words p.handler p.setup
  let s0 : Isa.cdna5.State c := { slot := { wave := p.pre }, cu := { mem := ms } }
  let (st, e, recs) := runExt Isa.cdna5 latchMode table (inputsOf p) p.budget s0 #[]
  let v ← match e with
    | .status (.gap g) =>
      if pendingGaps.any (·.1 == g.reason) then
        match ← comparePrefix p.record.json st recs with
        | some d => pure (.fail d)
        | none => pure (.gap g.reason)
      else pure (.gap g.reason)
    | _ =>
      if p.multicast.isSome then pure (.gap multicastGap) else
      match ← compareRun p st e recs with
      | some d => pure (.fail d)
      | none => pure .pass
  pure (v, recs.size)

end RjIsaTest.O2.Cdna5
