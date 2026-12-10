-- SPDX-License-Identifier: MIT
import RjIsa.State.Cdna5
import RjIsaTest.O1.State

/-!
# cdna5 O1 records ↔ `WaveState`

The gfx1250 (`cdna5`) counterpart of `RjIsaTest.O1.State` (`oracle/isarec/README.md`, "cdna5
(gfx1250)", "Record format additions"), shared by the ALU replay (`isatest_o1_cdna5`) and the
memory replay (`isatest_o1_mem_cdna5`):

* the wave configuration: gfx1250, wave32, the record's allocation (106 SGPRs and 1,024 VGPRs,
  or 106/256 for an unallocated destination), no AccVGPRs, the record's semantics mode, and the
  arithmetic flags must equal the recorded effective flags;
* a VGPR is 32 lanes (256 hex digits); a background word of VGPR `r` lane `l` has key
  `0x10000 + 32 r + l`; the SGPR block is 128 words, the VGPR block 1,024 registers;
* `frame` adds `trap_ctrl`, `excp_flag_user_extra`, `xnack_state_priv`, `xnack_mask` and
  `sched_mode` (`WaveState.ext`); `misc` adds `setreg_msb_hazard` (`ext.setregVgprMsbHazard`,
  the `S_SETREG_IMM32_B32` / `S_SET_VGPR_MSB` latch) and always carries the debugger keys (an ALU
  record; a memory record has none: `mem := true`, `memMiscKeys`).

MODE (with the VGPR-MSB selectors in bits 19:12), EXEC and VCC (raw 64-bit pairs, whose upper
halves are wave32 scalar scratch), TRAP_CTRL and the latch are loaded from the record like every
other field, so the round trip checks them. The cluster placement is rocjitsu's default (rank 0,
size 1); the memory replay sets it from a deferred-gate record's `deferred.cluster`.
-/

namespace RjIsaTest.O1.Cdna5

open Lean RjIsa RjIsaTest.O1

/-- Lanes of a gfx1250 VGPR (`Isa::WF_SIZE_MAX`). -/
def lanes : Nat := 32

/-- Background key of VGPR `r` lane `l` (`isarec5::background`). -/
def keyVgpr (r l : Nat) : UInt64 := 0x10000 + (32 * r + l).toUInt64

/-- The 32 lanes of a VGPR string (256 hex digits). -/
def parseLanes (s : String) : Except String (Array (BitVec 32)) := do
  let cs := s.toList.toArray
  unless cs.size = 8 * lanes do throw s!"VGPR string of {cs.size} digits"
  let mut out := #[]
  for l in [0:lanes] do
    let w := String.ofList (cs.extract (8 * l) (8 * l + 8)).toList
    out := out.push (← hexBV 32 w)
  pure out

/-- The record's gfx1250 wave configuration; its arithmetic flags must equal the recorded
effective flags (`ComputeUnitCore::arithmetic_flags()`). -/
def configOf (r : Rec) : Except String ValidConfig := do
  let c : WaveConfig := {
    arch := .gfx1250, waveSize := .w32, numSgprs := r.sgprs, numVgprs := r.vgprs,
    accumOffset := r.accum, semantics := ← semanticsOf r.mode, hostFlags := r.flags.setWidth 16 }
  let vc ← c.validate
  unless c.arithmeticFlags == r.flags do
    throw s!"arithmetic flags {hex64 c.arithmeticFlags} != recorded {hex64 r.flags}"
  pure vc

variable {c : WaveConfig}

/-- The keys `frame` adds on cdna5, after the cdna4 ones. -/
def extFrameKeys : List String :=
  ["trap_ctrl", "excp_flag_user_extra", "xnack_state_priv", "xnack_mask", "sched_mode"]

/-- Frame fields in record order. -/
def frameFields (s : WaveState c) : List (String × Json) :=
  O1.frameFields s ++
  [("trap_ctrl", .str (hex32 s.ext.gfx12TrapCtrl)),
   ("excp_flag_user_extra", .str (hex32 s.ext.gfx12ExcpFlagUserExtra)),
   ("xnack_state_priv", .str (hex32 s.ext.gfx1250XnackStatePriv)),
   ("xnack_mask", .str (hex32 s.ext.gfx1250XnackMask)),
   ("sched_mode", .str (hex32 s.ext.waveSchedMode))]

/-- Misc fields in record order: the cdna4 keys with the debugger keys, then the latch. -/
def miscFields (s : WaveState c) : List (String × Json) :=
  O1.miscFields s ++ [("setreg_msb_hazard", .bool s.ext.setregVgprMsbHazard)]

def frameKeys : List String := O1.frameKeys ++ extFrameKeys
def miscKeys : List String := O1.miscKeys ++ O1.optionalMiscKeys ++ ["setreg_msb_hazard"]
/-- The misc keys of a memory record (`oracle/isarec/mem/cdna5`): no debugger keys. -/
def memMiscKeys : List String := O1.miscKeys ++ ["setreg_msb_hazard"]

/-- The misc keys of an ALU (`mem = false`) or memory record. -/
def miscKeysOf (mem : Bool) : List String := if mem then memMiscKeys else miscKeys

/-- The misc fields a record of that kind carries. -/
def recMiscFields (mem : Bool) (s : WaveState c) : List (String × Json) :=
  if mem then (miscFields s).filter fun (k, _) => memMiscKeys.contains k else miscFields s

/-- Set one frame or misc field from its record value. -/
def setField (s : WaveState c) (k : String) (v : Json) : Except String (WaveState c) := do
  let hex32Of : Except String (BitVec 32) := do hexBV 32 (← v.getStr?)
  match k with
  | "trap_ctrl" => pure { s with ext := { s.ext with gfx12TrapCtrl := ← hex32Of } }
  | "excp_flag_user_extra" =>
    pure { s with ext := { s.ext with gfx12ExcpFlagUserExtra := ← hex32Of } }
  | "xnack_state_priv" => pure { s with ext := { s.ext with gfx1250XnackStatePriv := ← hex32Of } }
  | "xnack_mask" => pure { s with ext := { s.ext with gfx1250XnackMask := ← hex32Of } }
  | "sched_mode" => pure { s with ext := { s.ext with waveSchedMode := ← hex32Of } }
  | "setreg_msb_hazard" => pure { s with ext := { s.ext with setregVgprMsbHazard := ← fromJson? v } }
  | _ => setMiscNonString s k v

/-- Apply the frame and misc objects; with `onlyPresent`, absent keys keep their value (a diff),
otherwise every key is required and no other key is allowed (`mem`: a memory record's keys). -/
def applyFields (s : WaveState c) (frame misc : Json) (onlyPresent : Bool) (mem : Bool := false) :
    Except String (WaveState c) := do
  let mut s := s
  for (obj, keys, name) in [(frame, frameKeys, "frame"), (misc, miscKeysOf mem, "misc")] do
    let .ok kv := obj.getObj? | throw s!"{name}: not an object"
    for (k, _) in kv.toList do
      unless keys.contains k do throw s!"{name} has an unknown key {k}"
    for k in keys do
      match obj.getObjVal? k with
      | .ok v => s ← setField s k v
      | .error _ => if !onlyPresent then throw s!"{name} lacks {k}"
  pure s

/-- The full pre-state of a cdna5 record: background, pre-slice, frame and misc. -/
def preState (c : WaveConfig) (r : Rec) (mem : Bool := false) : Except String (WaveState c) := do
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
    | some ls => Vector.ofFn fun l => ls.getD l.val 0
    | none => Vector.ofFn fun l => background seed (keyVgpr reg.val l.val)
  let base := { WaveState.dispatchRaw c {} 0 with cu := ← cuOf r }
  applyFields { base with sgpr, ttmp, vgpr } (← pre.getObjVal? "frame") (← pre.getObjVal? "misc")
    false mem

/-- Apply a full-state diff object (`frame`, `misc`, `s`, `t`, `v`: changed cells with their new
values) to a state. -/
def applyDiff (c : WaveConfig) (s : WaveState c) (d : Json) (mem : Bool := false) :
    Except String (WaveState c) := do
  let mut s ← applyFields s (← d.getObjVal? "frame") (← d.getObjVal? "misc") true mem
  for i in [0:c.sgprBlock] do
    if let some v := slot d "s" i then s := s.writeCell (.sgpr i) (← hexBV 32 (← v.getStr?))
  for i in [0:16] do
    if let some v := slot d "t" i then s := s.writeCell (.ttmp i) (← hexBV 32 (← v.getStr?))
  for reg in [0:c.vgprBlock] do
    if let some v := slot d "v" reg then
      let ls ← parseLanes (← v.getStr?)
      s := { s with vgpr := s.vgpr.setIfInBounds reg (Vector.ofFn fun l => ls.getD l.val 0) }
  pure s

/-- The post-state: the pre-state with the record's full-state diff and execution error. -/
def postState (c : WaveConfig) (r : Rec) (pre : WaveState c) (mem : Bool := false) :
    Except String (WaveState c) := do
  let s ← applyDiff c pre (← r.json.getObjVal? "diff") mem
  let fx ← r.json.getObjVal? "effects"
  pure { s with execError := ← execErrorOf (← fx.getObjValAs? String "exec_error") }

/-- A record side (`pre`/`post`) rendered from a state over the record's locations. -/
def renderSide (r : Rec) (s : WaveState c) (mem : Bool := false) : Json :=
  let pick (k : Char) := (r.locs.filter (·.cls == k)).map (·.idx)
  let sObj := (pick 's').toList.map fun i => (toString i, Json.str (hex32 (s.readCell (.sgpr i))))
  let tObj := (pick 't').toList.map fun i => (toString i, Json.str (hex32 (s.readCell (.ttmp i))))
  let vObj := (pick 'v').toList.map fun i => (toString i, Json.str (renderLanes (vgprLanesOf s i)))
  Json.mkObj [("frame", Json.mkObj (frameFields s)), ("misc", Json.mkObj (recMiscFields mem s)),
    ("s", Json.mkObj sObj), ("t", Json.mkObj tObj), ("v", Json.mkObj vObj)]

/-- The full-state diff of two states (changed cells, post values). -/
def renderDiff (a b : WaveState c) (mem : Bool := false) : Json :=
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
    ("misc", Json.mkObj (changed (recMiscFields mem a) (recMiscFields mem b))),
    ("s", Json.mkObj sObj), ("t", Json.mkObj tObj), ("v", Json.mkObj vObj)]

/-- Record → Lean states → record fields: the rendered pre side, post side, diff and execution
error must equal the record's. Returns the states. -/
def roundTrip (c : WaveConfig) (r : Rec) (mem : Bool := false) :
    Except String (WaveState c × WaveState c) := do
  let pre ← preState c r mem
  let post ← postState c r pre mem
  unless jeq (renderSide r pre mem) (← r.json.getObjVal? "pre") do throw "pre side differs"
  unless jeq (renderSide r post mem) (← r.json.getObjVal? "post") do throw "post side differs"
  unless jeq (renderDiff pre post mem) (← r.json.getObjVal? "diff") do
    throw "full-state diff differs"
  let fx ← r.json.getObjVal? "effects"
  unless execErrorName post.execError == (← fx.getObjValAs? String "exec_error") do
    throw "execution error differs"
  pure (pre, post)

-- The VGPR background keys follow the wave32 layout (`0x10000 + 32 r + l`).
#guard keyVgpr 0 0 == 0x10000 && keyVgpr 1 0 == 0x10020 && keyVgpr 1023 31 == 0x10000 + 32767
#guard frameKeys.length == 14 && miscKeys.length == 15

end RjIsaTest.O1.Cdna5
