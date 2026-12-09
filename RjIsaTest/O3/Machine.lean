-- SPDX-License-Identifier: MIT
import RjIsa.State.Wave
import RjIsaTest.O1.State
import RjIsaTest.O3.Recording

/-!
# The machine under test

`isatest_o3` runs `machine` (below) on every fixture: the launch inputs and the recorded schedule
in, the outcome, every wave's live-outs and the declared memory out (`Result`), compared with the
recording (`RjIsaTest.O3.Compare`).

Until the Level C machine is integrated (`RjIsa.Machine` from p4-wave, `RjIsa.Launch` from
p4-launch), `machine` is the stand-in, which runs nothing: every fixture is `not runnable`.
The integrator replaces `machine` and nothing else (`docs/o3.md`, "Plugging in the machine"):

1. load the launch (`Input.launch`: code regions, buffers, kernel arguments, dispatch packets,
   signal, scratch) into the machine's memory and queues;
2. run the dispatches to completion within a fuel bound, following `Input.schedule` where the
   machine needs a placement or an order (deterministic fixtures);
3. return `Result`: `Outcome` (`engine` = `completed`, or why it stopped), one `WaveRec` per
   retired wave built with `WaveRec.ofWaveState` from its final `WaveState` (immediately before
   retirement), and the declared regions read back with `finalRegions`.
-/

namespace RjIsaTest.O3

open Lean RjIsa

/-- What the machine is given. -/
structure Input where
  fixture : String
  launch : Launch
  schedule : Array ScheduleEntry

/-- What the machine returns: the outcome, the retired waves (any order; keyed by
`(dispatch, workgroup, wave)`) and every observed declared region after completion. -/
structure Result where
  outcome : Outcome
  waves : Array WaveRec
  memory : Array FinalRegion

inductive Run where
  /-- The machine cannot run this launch (a gap, or no machine). -/
  | notRunnable (why : String)
  | ran (r : Result)

structure Machine where
  name : String
  run : Input → Run

/-- The stand-in: runs nothing. -/
def standIn : Machine where
  name := "stand-in"
  run _ := .notRunnable "no Level C machine is plugged in (docs/o3.md, \"Plugging in the machine\")"

/-- The machine under test. The integrator replaces this definition. -/
def machine : Machine := standIn

/-- A machine that replays the recording itself; `isatest_o3 --replay` uses it to exercise the
whole comparison path (every fixture passes). Test-only. -/
def replayMachine (recs : Array Recording) : Machine where
  name := "replay"
  run i := match recs.find? (·.fixture == i.fixture) with
    | some r => .ran { outcome := r.outcome, waves := r.waves, memory := r.memory }
    | none => .notRunnable s!"no recording of {i.fixture}"

def Recording.input (r : Recording) : Input :=
  { fixture := r.fixture, launch := r.launch, schedule := r.schedule }

/-! ## Helpers for the integrator -/

/-- Words `[0, n)` of a cell family. -/
def cells (n : Nat) (f : Nat → BitVec 32) : Array (BitVec 32) := (Array.range n).map f

/-- The recorded VGPRs of a wave state: `v0..` of the ordinary bank, then `a0..` of the AccVGPR
bank when `accumOffset` splits the allocation (`Wavefront::vgpr_bank`), each lane by lane.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:181-187 @ e74d2436 -/
def vgprsOf {c : WaveConfig} (s : WaveState c) : Array (Array (BitVec 32)) :=
  let bank (acc : Bool) : Array (Array (BitVec 32)) :=
    let b := c.vgprBank acc
    (Array.range b.count).map fun r => cells c.lanes fun l => s.readCell (.vgpr (b.base + r) l)
  if c.accumOffset != 0 then bank false ++ bank true else bank false

/-- The recording wave of a final Lean wave state: the schedule entry it was dispatched under,
how it ended (`halted` or `cancelled`), its trap entries and issued instructions, and the
live-outs read through `readCell` (VCC and FLAT_SCRATCH through their storage cells).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:720 @ e74d2436 -/
def WaveRec.ofWaveState {c : WaveConfig} (e : ScheduleEntry) (s : WaveState c) (ending : String)
    (traps insts : Nat) : WaveRec :=
  let pair (lo hi : Cell) : BitVec 64 := s.readCell hi ++ s.readCell lo
  { key := e.key, wgCoord := e.wgCoord, placement := e.placement, dispatchSeq := e.dispatchSeq,
    endSeq := e.endSeq, ending, execError := RjIsaTest.O1.execErrorName s.execError, traps, insts,
    wfSize := c.lanes, numSgprs := c.numSgprs, numVgprs := c.numVgprs, accumBase := c.accumOffset,
    pc := s.pc, exec := s.exec, vcc := pair (c.vccCell false) (c.vccCell true),
    flatScratch := pair (c.flatScratchCell false) (c.flatScratchCell true),
    m0 := s.m0, status := s.status, mode := s.mode, trapsts := s.trapsts,
    ttmp := s.ttmp.toArray, sgpr := cells c.numSgprs fun i => s.readCell (.sgpr i),
    vgpr := vgprsOf s }

/-- A wave state holding a recording wave's live-outs (everything else as dispatched). Used to
test `WaveRec.ofWaveState`; a machine never needs it. -/
def WaveRec.toWaveState (c : WaveConfig) (w : WaveRec) : Except String (WaveState c) := do
  unless w.ttmp.size == 16 do throw s!"{w.ttmp.size} TTMPs"
  unless w.sgpr.size == c.numSgprs do throw s!"{w.sgpr.size} SGPRs, configuration has {c.numSgprs}"
  let ord := c.vgprBank false
  let acc := c.vgprBank true
  let nAcc := if c.accumOffset != 0 then acc.count else 0
  unless w.vgpr.size == ord.count + nAcc do
    throw s!"{w.vgpr.size} VGPRs, configuration has {ord.count + nAcc}"
  for lanes in w.vgpr do
    unless lanes.size == c.lanes do throw s!"a VGPR of {lanes.size} lanes"
  -- Recording index of physical VGPR `reg`.
  let index (reg : Nat) : Option Nat :=
    if ord.base ≤ reg && reg < ord.base + ord.count then some (reg - ord.base)
    else if acc.base ≤ reg && reg < acc.base + nAcc then some (ord.count + (reg - acc.base))
    else none
  let base := WaveState.dispatchRaw c {} w.pc
  let s : WaveState c := { base with
    exec := w.exec, m0 := w.m0, status := w.status, mode := w.mode, trapsts := w.trapsts,
    execError := ← RjIsaTest.O1.execErrorOf w.execError,
    ttmp := Vector.ofFn fun i => w.ttmp.getD i.val 0,
    sgpr := Vector.ofFn fun i => w.sgpr.getD i.val 0,
    vgpr := Vector.ofFn fun r => match index r.val with
      | some k => Vector.ofFn fun l => (w.vgpr.getD k #[]).getD l.val 0
      | none => WaveState.zeroVgpr _ }
  let s := s.writeCell (c.vccCell false) (w.vcc.extractLsb' 0 32)
  let s := s.writeCell (c.vccCell true) (w.vcc.extractLsb' 32 32)
  let s := s.writeCell (c.flatScratchCell false) (w.flatScratch.extractLsb' 0 32)
  return s.writeCell (c.flatScratchCell true) (w.flatScratch.extractLsb' 32 32)

/-- The observed declared regions of a launch after a run, read from the machine's memory one
byte at a time (`read addr`); regions whose bytes did not change are `unchanged`. `observed`
names the regions the recording reads back (its `memory` list). -/
def finalRegions (l : Launch) (observed : Array String) (read : Nat → UInt8) : Array FinalRegion :=
  l.memory.filterMap fun r =>
    if observed.contains r.name then
      let now : ByteArray := (List.range r.bytes.size).foldl (fun b i => b.push (read (r.addr + i)))
        ByteArray.empty
      some { name := r.name, addr := r.addr, bytes := if bytesEq now r.bytes then none else some now }
    else none

end RjIsaTest.O3
