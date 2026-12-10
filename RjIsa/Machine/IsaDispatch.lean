-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Dispatch
import RjIsa.Machine.IsaWorkgroup

/-!
# A dispatch run to completion, over the ISA bundle

`RjIsa.Machine.Dispatch` for any `Isa` (`docs/machine.md`, "Dispatch"): the dispatch state is
`DStateOf I.Pend c` (`Isa.DState`), its CUs run `Isa.runCu`. `Seed`, `SchedStep`, `DEnd` and the
schedules are the gfx950 ones. At `Isa.cdna4` every definition is the gfx950 one
(`cdna4_runAt`, `cdna4_runDispatch`).

The launch (`initWaveAt`, `launchSeeds`, `runLaunch`) is gfx950's: a gfx1250 launch builds its
seeds with its own initial state and runs them with `Isa.runDispatch`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:147,367-410 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:3214-3240 @ e74d2436
-/

namespace RjIsa.Machine

open RjIsa.Exec RjIsa.Mem

variable {P : Type} {c : WaveConfig}

namespace DStateOf

/-- `n` CUs with `slots` empty wave slots each (`DState.init`). -/
def init (n slots : Nat) (lds : Nat → Array (BitVec 8)) (vm : Vm) : DStateOf P c :=
  { cus := (Array.range n).map fun k =>
      { slots := Array.replicate slots none, cu := { mem := { vm := vmHole, lds := lds k } } },
    vm }

/-- Dispatch seed `w` into its slot (`DState.place`). -/
def place (seeds : Array (Seed c)) (w : Nat) (ds : DStateOf P c) : Except String (DStateOf P c) := do
  let some sd := seeds[w]? | throw s!"no seed {w}"
  let some cs := ds.cus[sd.cu]? | throw s!"seed {w}: no CU {sd.cu}"
  unless sd.slot < cs.slots.size do throw s!"seed {w}: no slot {sd.slot}"
  if let some sl := cs.slot? sd.slot then
    unless sl.wave.isHalted do throw s!"seed {w}: slot {sd.slot} of CU {sd.cu} is busy"
  return { ds with cus := ds.cus.modify sd.cu (·.setSlot sd.slot { wave := sd.wave }),
                   owner := ds.owner.insert (sd.cu, sd.slot) w, placed := ds.placed + 1 }

/-- Record the waves of CU `k` that ended as retired (`DState.retire`). -/
def retire (k : Nat) (ev : List (Nat × Status)) (ds : DStateOf P c) : DStateOf P c :=
  ev.foldl (fun ds (i, s) =>
    match (ds.cus[k]?.bind (·.slot? i)), ds.owner[(k, i)]? with
    | some sl, some w => { ds with retired := ds.retired.push { seed := w, final := sl, status := s } }
    | _, _ => ds) ds

/-- `abort_dispatch` of dispatch `did` on every CU but `k` (`DState.abortElsewhere`). -/
def abortElsewhere (k : Nat) (did : BitVec 32) (s : Status) (ds : DStateOf P c) : DStateOf P c :=
  (List.range ds.cus.size).foldl (fun ds k' =>
    if k' == k then ds
    else
      let (cs, ev) := Isa.abortDispatch did s (ds.cus[k']?.getD default) #[]
      retire k' ev.toList { ds with cus := ds.cus.set! k' cs }) ds

/-- The dispatch ids cancelled on CU `k` by events `ev` (`DState.cancelledDispatches`). -/
def cancelledDispatches (k : Nat) (ev : List (Nat × Status)) (ds : DStateOf P c) :
    List (BitVec 32 × Status) :=
  ev.filterMap fun (i, s) => match s with
    | .cancelled _ => ((ds.cus[k]?.bind (·.slot? i)).map fun sl => (sl.wave.ident.dispatchId, s))
    | _ => none

/-- CU `k` and the global address space out of `ds` for a run (`DState.takeCu`). -/
@[noinline] def takeCu (ds : DStateOf P c) (k : Nat) : CuStateOf P c × Vm × DStateOf P c :=
  (ds.cus[k]?.getD default, ds.vm, { ds with vm := vmHole, cus := ds.cus.set! k default })

/-- Every placed wave has retired (`DState.allHalted`). -/
def allHalted (ds : DStateOf P c) : Bool := ds.cus.all (·.allHalted)

end DStateOf

namespace Isa

variable (I : Isa)

/-- A dispatch state of the ISA. -/
abbrev DState (c : WaveConfig) := DStateOf I.Pend c

/-- Run CU `k` for at most `fuel` steps or until `stop` holds (`DState.runAt`). -/
def runAt (table : Nat → Option I.Form) (inp : WgInputs) (k : Nat) (stop : I.CuState c → Bool)
    (fuel : Nat) (ds : I.DState c) : I.DState c × CuEnd :=
  let cs := ds.cus[k]?.getD default
  let vm := ds.vm
  let ds := { ds with vm := vmHole, cus := ds.cus.set! k default }
  let cs := { cs with cu := { cs.cu with mem := { cs.cu.mem with vm } } }
  let (cs, e, ev) := I.runCu table inp stop fuel cs #[]
  let vm := cs.cu.mem.vm
  let cs := { cs with cu := { cs.cu with mem := { cs.cu.mem with vm := vmHole } } }
  let ds := { ds with vm, cus := ds.cus.set! k cs }
  let ev := ev.toList.map fun (_, i, s) => (i, s)
  let ds := ds.retire k ev
  let ds := (ds.cancelledDispatches k ev).foldl (fun ds (did, s) => ds.abortElsewhere k did s) ds
  (ds, e)

/-- `runAt` with CU `k` and the address space taken out through `DStateOf.takeCu`. -/
def runAtF (table : Nat → Option I.Form) (inp : WgInputs) (k : Nat) (stop : I.CuState c → Bool)
    (fuel : Nat) (ds : I.DState c) : I.DState c × CuEnd :=
  let (cs, vm, ds) := ds.takeCu k
  let cs := { cs with cu := { cs.cu with mem := { cs.cu.mem with vm } } }
  let (cs, e, ev) := I.runCu table inp stop fuel cs #[]
  let vm := cs.cu.mem.vm
  let cs := { cs with cu := { cs.cu with mem := { cs.cu.mem with vm := vmHole } } }
  let ds := { ds with vm, cus := ds.cus.set! k cs }
  let ev := ev.toList.map fun (_, i, s) => (i, s)
  let ds := ds.retire k ev
  let ds := (ds.cancelledDispatches k ev).foldl (fun ds (did, s) => ds.abortElsewhere k did s) ds
  (ds, e)

@[csimp] theorem runAt_csimp : @runAt = @runAtF := by
  funext c I table inp k stop fuel ds
  rfl

/-- Run `finish w` (`Machine.finishSeed`). -/
def finishSeed (table : Nat → Option I.Form) (inp : WgInputs) (seeds : Array (Seed c))
    (fuel : Nat) (w : Nat) (ds : I.DState c) : I.DState c × Option DEnd :=
  match seeds[w]? with
  | none => (ds, some (.schedule s!"no seed {w}"))
  | some sd =>
    let halted (cs : I.CuState c) : Bool := (cs.slot? sd.slot).any (·.wave.isHalted)
    if (ds.cus[sd.cu]?.map halted).getD false then (ds, none)
    else
      match I.runAt table inp sd.cu halted fuel ds with
      | (ds, .gap i g) => (ds, some (.gap sd.cu i g))
      | (ds, .fuel) => (ds, some .fuel)
      | (ds, .idle) => (ds, some (.idle sd.cu))
      | (ds, _) => (ds, none)

/-- Follow a schedule (`Machine.runSched`). -/
def runSched (table : Nat → Option I.Form) (inp : WgInputs) (seeds : Array (Seed c))
    (fuel : Nat) : List SchedStep → I.DState c → I.DState c × Option DEnd
  | [], ds => (ds, none)
  | .place w :: rest, ds =>
    match ds.place seeds w with
    | .error why => (ds, some (.schedule why))
    | .ok ds => runSched table inp seeds fuel rest ds
  | .finish w :: rest, ds =>
    match I.finishSeed table inp seeds fuel w ds with
    | (ds, none) => runSched table inp seeds fuel rest ds
    | r => r

/-- The default order (`Machine.roundRobin`). -/
def roundRobin (table : Nat → Option I.Form) (inp : WgInputs) :
    Nat → I.DState c → I.DState c × DEnd
  | 0, ds => (ds, if ds.allHalted then .completed else .fuel)
  | rounds + 1, ds =>
    if ds.allHalted then (ds, .completed)
    else
      let r := (List.range ds.cus.size).foldl (fun (acc : I.DState c × Option DEnd × Bool) k =>
        match acc with
        | (ds, some e, p) => (ds, some e, p)
        | (ds, none, p) =>
          if (ds.cus[k]?.map (·.allHalted)).getD true then (ds, none, p)
          else
            match I.runAt table inp k (fun _ => false) functionalQuantum ds with
            | (ds, .gap i g) => (ds, some (.gap k i g), p)
            | (ds, .idle) => (ds, none, p)
            | (ds, _) => (ds, none, true)) (ds, none, false)
      match r with
      | (ds, some e, _) => (ds, e)
      | (ds, none, progress) =>
        if ds.allHalted then (ds, .completed)
        else if !progress then
          (ds, .idle (((List.range ds.cus.size).find? fun k =>
            !((ds.cus[k]?.map (·.allHalted)).getD true)).getD 0))
        else roundRobin table inp rounds ds

/-- Run a dispatch: follow `sched`, then the default order (`Machine.runDispatch`). -/
def runDispatch (table : Nat → Option I.Form) (inp : WgInputs) (seeds : Array (Seed c))
    (sched : List SchedStep) (fuel rounds : Nat) (ds : I.DState c) : I.DState c × DEnd :=
  match I.runSched table inp seeds fuel sched ds with
  | (ds, some e) => (ds, e)
  | (ds, none) => I.roundRobin table inp rounds ds

/-! ## gfx950

At `cdna4` a dispatch runs as on gfx950: the copies split their matches in step with the gfx950
definitions, as in `RjIsa.Machine.IsaWorkgroup`. -/

/-- Split the matches of two copies of a definition in step; a case where the two sides took
different branches has contradictory hypotheses, and one where they bound the same values under
different names closes once the hypotheses are combined (`simp_all`). -/
local macro "split_same" : tactic =>
  `(tactic| all_goals ((repeat (first | rfl | (split <;> (try (rename_i h; simp only [h]))))) <;>
    (try simp_all)))

theorem cdna4_place (seeds : Array (Seed c)) (w : Nat) (ds : Machine.DState c) :
    DStateOf.place seeds w ds = ds.place seeds w := by
  simp only [DStateOf.place, DState.place]
  split_same

theorem cdna4_retire (k : Nat) (ev : List (Nat × Status)) (ds : Machine.DState c) :
    DStateOf.retire k ev ds = ds.retire k ev := by
  simp only [DStateOf.retire, DState.retire]
  congr <;> funext ds p <;> split_same

theorem cdna4_abortElsewhere (k : Nat) (did : BitVec 32) (s : Status) (ds : Machine.DState c) :
    DStateOf.abortElsewhere k did s ds = ds.abortElsewhere k did s := by
  simp only [DStateOf.abortElsewhere, DState.abortElsewhere]
  congr <;> funext ds k' <;> simp only [cdna4_abortDispatch, cdna4_retire] <;> split_same

theorem cdna4_cancelledDispatches (k : Nat) (ev : List (Nat × Status)) (ds : Machine.DState c) :
    DStateOf.cancelledDispatches k ev ds = ds.cancelledDispatches k ev := by
  simp only [DStateOf.cancelledDispatches, DState.cancelledDispatches]
  congr <;> funext p <;> split_same

theorem cdna4_allHalted_d (ds : Machine.DState c) : DStateOf.allHalted ds = ds.allHalted := rfl

theorem cdna4_runAt_apply (table : Nat → Option Exec.Cdna4.Form) (inp : WgInputs) (k : Nat)
    (stop : Machine.CuState c → Bool) (fuel : Nat) (ds : Machine.DState c) :
    cdna4.runAt table inp k stop fuel ds = ds.runAt table inp k stop fuel := by
  simp only [runAt, DState.runAt, cdna4_runCu_apply, cdna4_retire, cdna4_cancelledDispatches,
    cdna4_abortElsewhere]
  split_same

theorem cdna4_finishSeed_apply (table : Nat → Option Exec.Cdna4.Form) (inp : WgInputs)
    (seeds : Array (Seed c)) (fuel w : Nat) (ds : Machine.DState c) :
    cdna4.finishSeed table inp seeds fuel w ds = Machine.finishSeed table inp seeds fuel w ds := by
  simp only [finishSeed, Machine.finishSeed, cdna4_runAt_apply, cdna4_slot?]
  split_same

theorem cdna4_runSched_apply (table : Nat → Option Exec.Cdna4.Form) (inp : WgInputs)
    (seeds : Array (Seed c)) (fuel : Nat) :
    ∀ (sched : List SchedStep) (ds : Machine.DState c),
      cdna4.runSched table inp seeds fuel sched ds = Machine.runSched table inp seeds fuel sched ds
  | [], _ => rfl
  | .place w :: rest, ds => by
    simp only [runSched, Machine.runSched, cdna4_place,
      cdna4_runSched_apply table inp seeds fuel rest]
    split_same
  | .finish w :: rest, ds => by
    simp only [runSched, Machine.runSched, cdna4_finishSeed_apply,
      cdna4_runSched_apply table inp seeds fuel rest]
    split_same

theorem cdna4_roundRobin_apply (table : Nat → Option Exec.Cdna4.Form) (inp : WgInputs) :
    ∀ (rounds : Nat) (ds : Machine.DState c),
      cdna4.roundRobin table inp rounds ds = Machine.roundRobin table inp rounds ds
  | 0, _ => rfl
  | rounds + 1, ds => by
    simp only [roundRobin, Machine.roundRobin, cdna4_allHalted_d,
      cdna4_roundRobin_apply table inp rounds]
    split
    · rfl
    · generalize hL : List.foldl _ (ds, none, false) (List.range ds.cus.size) = L
      generalize hR : List.foldl _ (ds, none, false) (List.range ds.cus.size) = R
      obtain rfl : L = R := by
        rw [← hL, ← hR]
        congr <;> funext acc k <;> simp only [cdna4_runAt_apply] <;> split_same
      split_same

theorem cdna4_runDispatch_apply (table : Nat → Option Exec.Cdna4.Form) (inp : WgInputs)
    (seeds : Array (Seed c)) (sched : List SchedStep) (fuel rounds : Nat) (ds : Machine.DState c) :
    cdna4.runDispatch table inp seeds sched fuel rounds ds =
      Machine.runDispatch table inp seeds sched fuel rounds ds := by
  simp only [runDispatch, Machine.runDispatch, cdna4_runSched_apply, cdna4_roundRobin_apply]
  split_same

theorem cdna4_runDispatch : @runDispatch c cdna4 = @Machine.runDispatch c := by
  funext table inp seeds sched fuel rounds ds
  exact cdna4_runDispatch_apply table inp seeds sched fuel rounds ds

end Isa

end RjIsa.Machine
