-- SPDX-License-Identifier: MIT
import RjIsa.State.Wave
import RjIsaTest.O1.Background
import RjIsaTest.O1.Record

/-!
# O1 record ↔ `WaveState`

`preState` builds the full Lean pre-state of a record: the background (`Background`), the
pre-slice words, the frame (PC, EXEC, VCC, M0, STATUS, MODE, TRAPSTS, FLAT_SCRATCH, VGPR write
mask) and the wave execution fields (run state, sleep, wait counters and targets, trap state, end
reason). `postState` applies the record's full-state diff to it, and the wave's execution error
from the record's effects. `render*` turn states back into record fields; the round trip compares
them with the record (`roundTrip`).
-/

namespace RjIsaTest.O1

open Lean RjIsa

def semanticsOf : Nat → Except String RjArith.Semantics
  | 0 => .ok .loose
  | 1 => .ok .bitExactBestEffort
  | 2 => .ok .bitExactStrict
  | 3 => .ok .bitExactStrictWithFpStatus
  | 7 => .ok .compatibility
  | m => .error s!"semantics mode {m}"

/-- The record's wave configuration; its arithmetic flags must equal the recorded effective
flags (`ComputeUnitCore::arithmetic_flags()`). -/
def configOf (r : Rec) : Except String ValidConfig := do
  let c : WaveConfig := {
    arch := .gfx950, waveSize := .w64, numSgprs := r.sgprs, numVgprs := r.vgprs,
    accumOffset := r.accum, semantics := ← semanticsOf r.mode, hostFlags := r.flags.setWidth 16 }
  let vc ← c.validate
  unless c.arithmeticFlags == r.flags do
    throw s!"arithmetic flags {hex64 c.arithmeticFlags} != recorded {hex64 r.flags}"
  pure vc

def runOf : String → Except String RunState
  | "halted" => .ok .halted | "running" => .ok .running | "waitcnt" => .ok .waitcnt
  | "vmRetry" => .ok .vmRetry | "barrier" => .ok .barrier | "gwsWait" => .ok .gwsWait
  | "ending" => .ok .ending | "exportWait" => .ok .exportWait | "paramWait" => .ok .paramWait
  | "memoryTrap" => .ok .memoryTrap | s => .error s!"run state {s}"

def runName : RunState → String
  | .halted => "halted" | .running => "running" | .waitcnt => "waitcnt" | .vmRetry => "vmRetry"
  | .barrier => "barrier" | .gwsWait => "gwsWait" | .ending => "ending"
  | .exportWait => "exportWait" | .paramWait => "paramWait" | .memoryTrap => "memoryTrap"

def endOf : String → Except String EndReason
  | "none" => .ok .none | "normal" => .ok .normal | "saved" => .ok .saved
  | "orderedPsDone" => .ok .orderedPsDone | s => .error s!"end reason {s}"

def endName : EndReason → String
  | .none => "none" | .normal => "normal" | .saved => "saved" | .orderedPsDone => "orderedPsDone"

def execErrorOf : String → Except String (Option ExecError)
  | "none" => .ok none
  | "invalidInstructionEncoding" => .ok (some .invalidInstructionEncoding)
  | "unsupportedOperandValue" => .ok (some .unsupportedOperandValue)
  | "missingExecutionBackend" => .ok (some .missingExecutionBackend)
  | "invalidRegisterAccess" => .ok (some .invalidRegisterAccess)
  | "unimplementedInstruction" => .ok (some .unimplementedInstruction)
  | "decodeFailure" => .ok (some .decodeFailure)
  | "illegalInstruction" => .ok (some .illegalInstruction)
  | "pluginFailure" => .ok (some .pluginFailure)
  | "gwsFailure" => .ok (some .gwsFailure)
  | s => .error s!"execution error {s}"

def execErrorName : Option ExecError → String
  | none => "none"
  | some .invalidInstructionEncoding => "invalidInstructionEncoding"
  | some .unsupportedOperandValue => "unsupportedOperandValue"
  | some .missingExecutionBackend => "missingExecutionBackend"
  | some .invalidRegisterAccess => "invalidRegisterAccess"
  | some .unimplementedInstruction => "unimplementedInstruction"
  | some .decodeFailure => "decodeFailure"
  | some .illegalInstruction => "illegalInstruction"
  | some .pluginFailure => "pluginFailure"
  | some .gwsFailure => "gwsFailure"

def counters (w : WaitCounters) : Array (BitVec 8) :=
  #[w.vmcnt, w.lgkmcnt, w.expcnt, w.vscnt, w.dscnt, w.kmcnt, w.tensorcnt, w.asynccnt,
    w.samplecnt, w.bvhcnt]

def targets (w : WaitTarget) : Array (BitVec 8) :=
  #[w.vmcnt, w.lgkmcnt, w.expcnt, w.vscnt, w.dscnt, w.kmcnt, w.tensorcnt, w.asynccnt,
    w.samplecnt, w.bvhcnt]

def byte (a : Array Nat) (i : Nat) : Except String (BitVec 8) := do
  let v := a.getD i 256
  if v < 256 then pure (BitVec.ofNat 8 v) else throw s!"wait field {i} = {v}"

def countersOf (a : Array Nat) : Except String WaitCounters := do
  unless a.size = 10 do throw "wait counters: 10 fields"
  pure { vmcnt := ← byte a 0, lgkmcnt := ← byte a 1, expcnt := ← byte a 2, vscnt := ← byte a 3,
         dscnt := ← byte a 4, kmcnt := ← byte a 5, tensorcnt := ← byte a 6,
         asynccnt := ← byte a 7, samplecnt := ← byte a 8, bvhcnt := ← byte a 9 }

def targetsOf (a : Array Nat) : Except String WaitTarget := do
  unless a.size = 10 do throw "wait targets: 10 fields"
  pure { vmcnt := ← byte a 0, lgkmcnt := ← byte a 1, expcnt := ← byte a 2, vscnt := ← byte a 3,
         dscnt := ← byte a 4, kmcnt := ← byte a 5, tensorcnt := ← byte a 6,
         asynccnt := ← byte a 7, samplecnt := ← byte a 8, bvhcnt := ← byte a 9 }

variable {c : WaveConfig}

/-- Frame fields in record order. -/
def frameFields (s : WaveState c) : List (String × Json) :=
  [("pc", .str (hex64 s.pc)), ("exec", .str (hex64 s.exec)), ("vcc", .str (hex64 s.vcc)),
   ("m0", .str (hex32 s.m0)), ("status", .str (hex32 s.status)), ("mode", .str (hex32 s.mode)),
   ("trapsts", .str (hex32 s.trapsts)), ("flat_scratch", .str (hex64 s.scratch.flatScratch)),
   ("vgpr_write_mask", .str (hex64 s.vgprWriteMask))]

def miscFields (s : WaveState c) : List (String × Json) :=
  [("run", .str (runName s.run)), ("sleep_cycles", toJson s.sleep.cycles.toNat),
   ("wait", toJson ((counters s.wait).map (·.toNat))),
   ("wait_target", toJson ((targets s.waitTarget).map (·.toNat))),
   ("in_trap_handler", .bool s.trap.inTrapHandler), ("trap_id", .str (hex32 s.trap.trapId)),
   ("trap_saved_status", .str (hex32 s.trap.savedStatus)),
   ("trap_saved_exec", .str (hex64 s.trap.savedExec)),
   ("pending_alu", .str (hex32 s.trap.pendingAluCauses)),
   ("end_reason", .str (endName s.endReason)), ("self_halted", .bool s.trap.selfHalted),
   ("debug_halted", .bool s.trap.debugHalted),
   ("trap_interrupt_sent", .bool s.trap.interruptSent),
   ("debug_single_step", .bool s.trap.singleStep)]

/-- Set one frame or misc field from its record value. -/
def setField (s : WaveState c) (k : String) (v : Json) : Except String (WaveState c) := do
  let str ← v.getStr?
  match k with
  | "pc" => pure { s with pc := ← hexBV 64 str }
  | "exec" => pure { s with exec := ← hexBV 64 str }
  | "vcc" => pure { s with vcc := ← hexBV 64 str }
  | "m0" => pure { s with m0 := ← hexBV 32 str }
  | "status" => pure { s with status := ← hexBV 32 str }
  | "mode" => pure { s with mode := ← hexBV 32 str }
  | "trapsts" => pure { s with trapsts := ← hexBV 32 str }
  | "flat_scratch" => pure { s with scratch := { s.scratch with flatScratch := ← hexBV 64 str } }
  | "vgpr_write_mask" => pure { s with vgprWriteMask := ← hexBV 64 str }
  | "run" => pure { s with run := ← runOf str }
  | "trap_id" => pure { s with trap := { s.trap with trapId := ← hexBV 32 str } }
  | "trap_saved_status" => pure { s with trap := { s.trap with savedStatus := ← hexBV 32 str } }
  | "trap_saved_exec" => pure { s with trap := { s.trap with savedExec := ← hexBV 64 str } }
  | "pending_alu" => pure { s with trap := { s.trap with pendingAluCauses := ← hexBV 32 str } }
  | "end_reason" => pure { s with endReason := ← endOf str }
  | _ => throw s!"unknown field {k}"

def setMiscNonString (s : WaveState c) (k : String) (v : Json) : Except String (WaveState c) := do
  match k with
  | "sleep_cycles" =>
    let n ← fromJson? (α := Nat) v
    unless n < 2 ^ 32 do throw "sleep_cycles"
    pure { s with sleep := { s.sleep with cycles := BitVec.ofNat 32 n } }
  | "wait" => pure { s with wait := ← countersOf (← fromJson? v) }
  | "wait_target" => pure { s with waitTarget := ← targetsOf (← fromJson? v) }
  | "in_trap_handler" => pure { s with trap := { s.trap with inTrapHandler := ← fromJson? v } }
  | "self_halted" => pure { s with trap := { s.trap with selfHalted := ← fromJson? v } }
  | "debug_halted" => pure { s with trap := { s.trap with debugHalted := ← fromJson? v } }
  | "trap_interrupt_sent" => pure { s with trap := { s.trap with interruptSent := ← fromJson? v } }
  | "debug_single_step" => pure { s with trap := { s.trap with singleStep := ← fromJson? v } }
  | _ => setField s k v

def frameKeys : List String :=
  ["pc", "exec", "vcc", "m0", "status", "mode", "trapsts", "flat_scratch", "vgpr_write_mask"]
def miscKeys : List String :=
  ["run", "sleep_cycles", "wait", "wait_target", "in_trap_handler", "trap_id",
   "trap_saved_status", "trap_saved_exec", "pending_alu", "end_reason", "self_halted"]
/-- Misc keys added with the U-SCTRL budgets; a record without them (the memory recorder's)
keeps the default `false`. -/
def optionalMiscKeys : List String := ["debug_halted", "trap_interrupt_sent", "debug_single_step"]

/-- Apply the frame and misc objects; with `onlyPresent`, absent keys keep their value. -/
def applyFields (s : WaveState c) (frame misc : Json) (onlyPresent : Bool) :
    Except String (WaveState c) := do
  let mut s := s
  for k in frameKeys do
    match frame.getObjVal? k with
    | .ok v => s ← setField s k v
    | .error _ => if !onlyPresent then throw s!"frame lacks {k}"
  for k in miscKeys do
    match misc.getObjVal? k with
    | .ok v => s ← setMiscNonString s k v
    | .error _ => if !onlyPresent then throw s!"misc lacks {k}"
  for k in optionalMiscKeys do
    if let .ok v := misc.getObjVal? k then s ← setMiscNonString s k v
  pure s

def slot (j : Json) (k : String) (i : Nat) : Option Json :=
  match j.getObjVal? k with
  | .ok o => (o.getObjVal? (toString i)).toOption
  | .error _ => none

/-- The recorder's trap handler (`TrapHandlerConfig{kTba, kTma, false}` when `trap_handler`). -/
def recTba : BitVec 64 := 0x200000
def recTma : BitVec 64 := 0x300000

/-- What the CU supplies to the recorded wave: the trap handler addresses and the clocks the
instruction read (`env`; 0 when the record has none). -/
def cuOf (r : Rec) : Except String CuView := do
  let th := (r.json.getObjValAs? Bool "trap_handler").toOption.getD false
  let env := r.json.getObjValD "env"
  let clock (k : String) : Except String (BitVec 64) :=
    match env.getObjVal? k with
    | .ok v => do hexBV 64 (← v.getStr?)
    | .error _ => pure 0
  pure { tba := if th then recTba else 0, tma := if th then recTma else 0,
         shaderCycles := ← clock "shader_cycles", realtime := ← clock "realtime" }

/-- The full pre-state of a record. -/
def preState (c : WaveConfig) (r : Rec) : Except String (WaveState c) := do
  let pre ← r.json.getObjVal? "pre"
  let mut sg : Array (Option (BitVec 32)) := Array.replicate c.sgprBlock none
  let mut tt : Array (Option (BitVec 32)) := Array.replicate 16 none
  let mut vg : Array (Option (Array (BitVec 32))) := Array.replicate c.vgprBlock none
  for l in r.locs do
    let key := toString l.idx
    match l.cls with
    | 's' =>
      unless l.idx < c.sgprBlock do throw s!"s{l.idx} outside the SGPR block"
      sg := sg.set! l.idx (some (← hexBV 32 (← (← pre.getObjVal? "s").getObjValAs? String key)))
    | 't' =>
      unless l.idx < 16 do throw s!"t{l.idx}"
      tt := tt.set! l.idx (some (← hexBV 32 (← (← pre.getObjVal? "t").getObjValAs? String key)))
    | _ =>
      unless l.idx < c.vgprBlock do throw s!"v{l.idx} outside the VGPR block"
      vg := vg.set! l.idx (some (← parseLanes (← (← pre.getObjVal? "v").getObjValAs? String key)))
  let seed := r.seed
  let sgpr : Vector (BitVec 32) c.sgprBlock :=
    Vector.ofFn fun i => (sg.getD i.val none).getD (background seed (keySgpr i.val))
  let ttmp : Vector (BitVec 32) 16 :=
    Vector.ofFn fun i => (tt.getD i.val none).getD (background seed (keyTtmp i.val))
  let vgpr : Vector (RjArith.Vgpr c.vgprLanes) c.vgprBlock := Vector.ofFn fun reg =>
    match vg.getD reg.val none with
    | some lanes => Vector.ofFn fun l => lanes.getD l.val 0
    | none => Vector.ofFn fun l => background seed (keyVgpr reg.val l.val)
  let base := { WaveState.dispatchRaw c {} 0 with cu := ← cuOf r }
  applyFields { base with sgpr, ttmp, vgpr } (← pre.getObjVal? "frame") (← pre.getObjVal? "misc")
    false

/-- The post-state: the pre-state with the record's full-state diff and execution error. -/
def postState (c : WaveConfig) (r : Rec) (pre : WaveState c) : Except String (WaveState c) := do
  let d ← r.json.getObjVal? "diff"
  let mut s ← applyFields pre (← d.getObjVal? "frame") (← d.getObjVal? "misc") true
  for i in [0:c.sgprBlock] do
    if let some v := slot d "s" i then s := s.writeCell (.sgpr i) (← hexBV 32 (← v.getStr?))
  for i in [0:16] do
    if let some v := slot d "t" i then s := s.writeCell (.ttmp i) (← hexBV 32 (← v.getStr?))
  for reg in [0:c.vgprBlock] do
    if let some v := slot d "v" reg then
      let lanes ← parseLanes (← v.getStr?)
      s := { s with vgpr := s.vgpr.setIfInBounds reg (Vector.ofFn fun l => lanes.getD l.val 0) }
  let fx ← r.json.getObjVal? "effects"
  pure { s with execError := ← execErrorOf (← fx.getObjValAs? String "exec_error") }

def vgprLanesOf (s : WaveState c) (reg : Nat) : Array (BitVec 32) :=
  (List.range c.vgprLanes).toArray.map fun l => s.readCell (.vgpr reg l)

/-- The misc fields of a record side: the optional keys only when the record's pre side has them
(the memory recorder's records have none). -/
def recMiscFields (r : Rec) (s : WaveState c) : List (String × Json) :=
  let has (k : String) : Bool :=
    match r.json.getObjVal? "pre" >>= (·.getObjVal? "misc") >>= (·.getObjVal? k) with
    | .ok _ => true
    | .error _ => false
  (miscFields s).filter fun (k, _) => !optionalMiscKeys.contains k || has k

/-- A record side (`pre`/`post`) rendered from a state over the record's locations. -/
def renderSide (r : Rec) (s : WaveState c) : Json :=
  let pick (k : Char) := (r.locs.filter (·.cls == k)).map (·.idx)
  let sObj := (pick 's').toList.map fun i => (toString i, Json.str (hex32 (s.readCell (.sgpr i))))
  let tObj := (pick 't').toList.map fun i => (toString i, Json.str (hex32 (s.readCell (.ttmp i))))
  let vObj := (pick 'v').toList.map fun i => (toString i, Json.str (renderLanes (vgprLanesOf s i)))
  Json.mkObj [("frame", Json.mkObj (frameFields s)), ("misc", Json.mkObj (recMiscFields r s)),
    ("s", Json.mkObj sObj), ("t", Json.mkObj tObj), ("v", Json.mkObj vObj)]

/-- The full-state diff of two states (changed cells, post values). -/
def renderDiff (a b : WaveState c) : Json :=
  let changed (x y : List (String × Json)) :=
    (x.zip y).filterMap fun (p, q) => if p.2.compress == q.2.compress then none else some q
  let sObj := (List.range c.sgprBlock).filterMap fun i =>
    if a.readCell (.sgpr i) == b.readCell (.sgpr i) then none
    else some (toString i, Json.str (hex32 (b.readCell (.sgpr i))))
  let tObj := (List.range 16).filterMap fun i =>
    if a.readCell (.ttmp i) == b.readCell (.ttmp i) then none
    else some (toString i, Json.str (hex32 (b.readCell (.ttmp i))))
  let vObj := (List.range c.vgprBlock).filterMap fun reg =>
    let la := vgprLanesOf a reg
    let lb := vgprLanesOf b reg
    if la == lb then none else some (toString reg, Json.str (renderLanes lb))
  Json.mkObj [("frame", Json.mkObj (changed (frameFields a) (frameFields b))),
    ("misc", Json.mkObj (changed (miscFields a) (miscFields b))),
    ("s", Json.mkObj sObj), ("t", Json.mkObj tObj), ("v", Json.mkObj vObj)]

/-- Record → Lean states → record fields: the rendered pre side, post side, diff and execution
error must equal the record's. Returns the states. -/
def roundTrip (c : WaveConfig) (r : Rec) : Except String (WaveState c × WaveState c) := do
  let pre ← preState c r
  let post ← postState c r pre
  unless jeq (renderSide r pre) (← r.json.getObjVal? "pre") do throw "pre side differs"
  unless jeq (renderSide r post) (← r.json.getObjVal? "post") do throw "post side differs"
  unless jeq (renderDiff pre post) (← r.json.getObjVal? "diff") do throw "full-state diff differs"
  let fx ← r.json.getObjVal? "effects"
  unless execErrorName post.execError == (← fx.getObjValAs? String "exec_error") do
    throw "execution error differs"
  pure (pre, post)

end RjIsaTest.O1
