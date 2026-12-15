-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.Cdna5State
import RjIsaTest.O1.Compare
import RjIsa.Exec.Families.Cdna5Step
import RjIsa.Decode.Cdna5.Disasm

/-!
# cdna5 O1 comparison driver

The Lean side of a cdna5 (gfx1250) ALU record (`oracle/isarec/README.md`, "cdna5 (gfx1250)") at
its boundary, on a cdna5 class table (`RjIsa.Exec.Table.forms5` by default):

* `callback`: decode the record's words with the Lean gfx1250 decoder (padded with `s_nop` as
  the recorder pads them) and run `Step.Cdna5.executeInstruction`
  (`ComputeUnitCore::execute_instruction`);
* `issue`: fetch four words at the wave's PC from the recorder's code (the record's words at
  `0x100000`, then eight `s_nop`; eight `s_nop` at the trap handler `0x200000`) and run
  `Step.Cdna5.issueWords` (decode, `executeLocked`, PC advance; `ComputeUnitCore::step()` of a
  one-wave CU);
* `sequence`: the issue step once per recorded step (`sequence.steps`), each step fetching at
  the PC the previous one left; the per-step summary `{step, run, pc, exec, vcc, mode,
  setreg_msb_hazard}` (`run` = `released` with zero fields once the wave halted or was
  cancelled, when the recorder stops stepping), plus `isa_diagnostics` (the step's
  `Event.undefinedBehavior` count, the CU's `isa_diagnostic_count` delta of that step) when it is
  not 0, is compared with the record's, and the effects are
  accumulated as the recorder does (`halted`/`cancelled` once set, trap entries and the UB count
  summed, messages and ALU exceptions appended, `step` the last step's). The CU cycle counter an
  instruction of step `k` reads is `k + 1` (`env.shader_cycles` is the count after the boundary).

Comparison (`verdict`): the full post-state (the cdna5 frame and misc, the execution error,
every SGPR, TTMP and VGPR word, NaN allowance as in cdna4: `RjIsaTest.O1.NanHook`), every
recorded effect key (`RjIsaTest.O1.compareEffects`: `isa_diagnostics` is the number of
`Event.undefinedBehavior` the replay reports; `detail` and `load_mismatch` as in cdna4), and for
a sequence the step summaries. A class without a form in the table is a `gap` (`noForm`), never a
`fail`; a form that does not execute the input is a `gap` with the model's reason.
-/

namespace RjIsaTest.O1.Cdna5

open Lean RjIsa RjIsaTest.O1

/-- A cdna5 class table. -/
abbrev Table := Nat → Option Exec.Cdna5.Form

/-- The recorder's program counter, trap handler address and code fill
(`oracle/isarec/src/cdna5/isarec.h`: `kCodePc`, `kTba`, `kSNop`). -/
def codePc : Nat := 0x100000
def tba : Nat := 0x200000
def sNop : BitVec 32 := 0xbf800000

/-- Four words at `base + off` of a code image (zero past its end). -/
def windowAt (code : Array (BitVec 32)) (base pc : Nat) : Option (Array (BitVec 32)) :=
  if pc < base || (pc - base) % 4 != 0 || (pc - base) / 4 ≥ code.size then none
  else
    let k := (pc - base) / 4
    some ((code.extract k (k + 4)) ++ Array.replicate 4 0 |>.extract 0 4)

/-- The four words the wave fetches at `pc`: the record's words at `codePc` then eight `s_nop`,
or the trap handler's eight `s_nop`; `none` elsewhere. -/
def fetchWindow (words : Array (BitVec 32)) (pc : BitVec 64) : Option (Array (BitVec 32)) :=
  (windowAt (words ++ Array.replicate 8 sNop) codePc pc.toNat).orElse fun _ =>
    windowAt (Array.replicate 8 sNop) tba pc.toNat

/-- The Lean gfx1250 decode of the first instruction of `ws` (padded with `s_nop`, as
`isarec5::Harness::decode` pads). -/
def decodeFirst (ws : Array (BitVec 32)) : Except String (Decode.Cdna5.DecodedInst × Nat) :=
  Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (ws ++ Array.replicate 4 sNop)

/-- The decode check of one instruction against a recorded `{id, size, dis}`: the Lean gfx1250
decoder's class, size and disassembly. -/
def checkDecode (ws : Array (BitVec 32)) (want : Json) : Except String Unit := do
  let id ← want.getObjValAs? Int "id"
  let size ← want.getObjValAs? Nat "size"
  let dis ← want.getObjValAs? String "dis"
  match decodeFirst ws with
  | .error e => throw s!"Lean decode failed: {e} (record class {id})"
  | .ok (d, _) =>
    unless (d.cls : Int) == id && d.size == size do
      throw s!"Lean decodes class {d.cls} size {d.size}, record {id} size {size}"
    unless d.disasm == dis do throw s!"Lean disassembles \"{d.disasm}\", record \"{dis}\""

/-- The modifier path of a decoded instruction (`tools/isa_status.py` path names): the DPP16 or
DPP8 encodings reach `execute_modifier_impl`. -/
def pathOf (d : Decode.Cdna5.DecodedInst) : String :=
  if d.isDpp16 then "modifier:dpp" else if d.isDpp8 then "modifier:dpp8" else "execute_impl"

/-- The reason of the gap of a class without a form. -/
def noForm : String := "no form"

variable {c : WaveConfig}

/-- The replay of one record: the outcome and, at the sequence boundary, the step summaries. -/
structure Replay (c : WaveConfig) where
  outcome : Exec.Outcome c
  steps : Array Json := #[]

/-- The callback boundary. -/
def callback (table : Table) (c : WaveConfig) (words : Array (BitVec 32)) (s : WaveState c) :
    Exec.Outcome c :=
  match decodeFirst words with
  | .error e => .gap { reason := s!"cdna5 decode: {e}" }
  | .ok (d, _) => Step.Cdna5.executeInstruction c (Step.Cdna5.instOfDecoded d) s table

/-- One issue step at the wave's PC. -/
def issueAt (table : Table) (c : WaveConfig) (words : Array (BitVec 32)) (s : WaveState c) :
    Exec.Outcome c :=
  match fetchWindow words s.pc with
  | none => .gap { reason := s!"fetch at {hex64 s.pc} is outside the recorded code" }
  | some w => Step.Cdna5.issueWords c w s table

/-- A step summary (`StepSummary` of the recorder): the wave's run state, PC, EXEC, VCC, MODE and
latch after the step, or `released` with zero fields once it halted or was cancelled, and the
step's UB report count `ub` when it is not 0 (`oracle/isarec/src/cdna5/record.cpp`). -/
def stepJson (ret : Bool) (s : Option (WaveState c)) (ub : Nat := 0) : Json :=
  let (run, pc, exec, vcc, mode, hz) := match s with
    | some t => (runName t.run, t.pc, t.exec, t.vcc, t.mode, t.ext.setregVgprMsbHazard)
    | none => ("released", 0, 0, 0, 0, false)
  Json.mkObj ([("step", .bool ret), ("run", .str run), ("pc", .str (hex64 pc)),
    ("exec", .str (hex64 exec)), ("vcc", .str (hex64 vcc)), ("mode", .str (hex32 mode)),
    ("setreg_msb_hazard", .bool hz)] ++
    (if ub == 0 then [] else [("isa_diagnostics", toJson ub)]))

/-- The effects of a sequence after one more step, accumulated as the recorder does. -/
def andThenFx (a b : Exec.Effects) : Exec.Effects :=
  { a with halted := a.halted || b.halted, cancelled := a.cancelled || b.cancelled,
           trapEntries := a.trapEntries + b.trapEntries, sendmsg := a.sendmsg ++ b.sendmsg,
           aluExceptions := a.aluExceptions ++ b.aluExceptions, step := b.step,
           events := a.events ++ b.events }

/-- Restrict a writer to its surviving bits. Reconstruct the other bits at that write's
representative before checking the original single-word predicate. -/
def restrictAllow (a : Exec.Allow) (mask rep : BitVec 32) : Option Exec.Allow :=
  if mask == 0 then none
  else if mask == a.mask && mask == BitVec.allOnes 32 then some a
  else some { a with mask, ok := fun w => a.ok ((w &&& mask) ||| (rep &&& ~~~mask)) }

/-- Ownership changes on a write even if it stores the same value. -/
def nextAllow (k : Nat) (pre post : WaveState c) (writes : List Operand.Write)
    (old fresh : List Exec.Allow) : List Exec.Allow :=
  let written := fun x => writes.foldl (fun m w => match w with
    | .bits y bits _ => if y == x then m ||| bits else m
    | _ => m) (0#32)
  (old.filterMap fun a => restrictAllow a (a.mask &&& ~~~(written a.cell)) (pre.readCell a.cell)) ++
    (fresh.filterMap fun a =>
      restrictAllow { a with writer := k } (written a.cell) (post.readCell a.cell))

/-- Try the recorded payloads as one concrete witness. Only fresh VGPR write bits can
change. Check the complete candidate together, including multi-register elements, before
any consumer sees it. An overwritten value need not have a witness in the final state. -/
def choosePayloads (accept : List Exec.Allow → Cell → (Cell → BitVec 32) → BitVec 32 → Bool)
    (want t : WaveState c) (fresh : List Exec.Allow) : WaveState c := Id.run do
  let mut chosen := t
  for a in fresh do
    let .vgpr _ _ := a.cell | continue
    let w := (chosen.readCell a.cell &&& ~~~a.mask) ||| (want.readCell a.cell &&& a.mask)
    chosen := chosen.writeCell a.cell w
  for a in fresh do
    let g := t.readCell a.cell
    if chosen.readCell a.cell != g && !accept fresh a.cell chosen.readCell g then return t
  return chosen

/-- Commit each choice before a possible consumer. The ordinary replay uses representatives.
An optional witness replay instantiates fresh writes from the recorded post-state. -/
def sequence (table : Table) (c : WaveConfig) (words : Array (BitVec 32)) (n : Nat)
    (s0 : WaveState c)
    (choose : WaveState c → List Exec.Allow → WaveState c := fun t _ => t) : Replay c := Id.run do
  let mut s := s0
  let mut fx : Exec.Effects := {}
  let mut allow : List Exec.Allow := []
  let mut steps : Array Json := #[]
  for k in [0:n] do
    let sk := { s with cu := { s.cu with shaderCycles := BitVec.ofNat 64 (k + 1) } }
    match issueAt table c words sk with
    | .gap g => return { outcome := .gap { reason := s!"step {k}: {g.reason}" }, steps }
    | .done t f al =>
      if !allow.isEmpty && ((fetchWindow words sk.pc).bind (·[0]?)) != some sNop then
        allow := []
      allow := nextAllow k sk t f.writes allow al
      fx := andThenFx fx f
      let released := f.halted || f.cancelled
      steps := steps.push (stepJson f.step (if released then none else some t) (ubCount f.events))
      s := choose t (allow.filter fun a => a.writer == k)
      if released then break
  return { outcome := .done s fx allow, steps }

/-- The Lean replay of a record's boundary (`steps`: the number of sequence steps). -/
def replay (table : Table) (c : WaveConfig) (boundary : String) (words : Array (BitVec 32))
    (steps : Nat) (s : WaveState c) : Replay c :=
  match boundary with
  | "callback" => { outcome := callback table c words s }
  | "issue" => { outcome := issueAt table c words s }
  | "sequence" => sequence table c words steps s
  | b => { outcome := .gap { reason := s!"unknown boundary {b}" } }

/-- First difference between the recorded and the replayed post-state, if any. -/
def compareStates (cmp : Comparator) (hook : NanHook) (r : Rec) (allow : List Exec.Allow)
    (want got : WaveState c) : Option String := Id.run do
  let fw := Json.mkObj (frameFields want)
  let fg := Json.mkObj (frameFields got)
  if !jeq fw fg then return some s!"frame: want {fw.compress} got {fg.compress}"
  let mw := Json.mkObj (miscFields want)
  let mg := Json.mkObj (miscFields got)
  if !jeq mw mg then return some s!"wave state: want {mw.compress} got {mg.compress}"
  if want.execError != got.execError then
    return some s!"execution error: want {execErrorName want.execError} got {execErrorName got.execError}"
  for i in [0:c.sgprBlock] do
    if want.readCell (.sgpr i) != got.readCell (.sgpr i) then
      return some s!"s{i}: want {hex32 (want.readCell (.sgpr i))} got {hex32 (got.readCell (.sgpr i))}"
  for i in [0:16] do
    if want.readCell (.ttmp i) != got.readCell (.ttmp i) then
      return some s!"ttmp{i}: want {hex32 (want.readCell (.ttmp i))} got {hex32 (got.readCell (.ttmp i))}"
  let allowNan := !cmp.exactModes.contains r.mode && cmp.nanModes.contains r.mode
  for reg in [0:c.vgprBlock] do
    for l in [0:c.vgprLanes] do
      let w := want.readCell (.vgpr reg l)
      let g := got.readCell (.vgpr reg l)
      if w != g && !(allowNan && hook r.cls r.mode allow (.vgpr reg l) want.readCell g) then
        return some s!"v{reg} lane {l}: want {hex32 w} got {hex32 g}"
  return none

/-- First difference between the recorded and the replayed step summaries. -/
def compareSteps (r : Rec) (got : Array Json) : Option String := Id.run do
  let want := ((r.json.getObjVal? "sequence" >>= (·.getObjValAs? (Array Json) "steps")).toOption).getD #[]
  if want.size != got.size then
    return some s!"sequence.steps: want {want.size} steps got {got.size}"
  for k in [0:want.size] do
    if !jeq want[k]! got[k]! then
      return some s!"sequence.steps[{k}]: want {want[k]!.compress} got {got[k]!.compress}"
  return none

/-- The verdict of a record: `gap` (`noForm`) when the record's class has no form, the model's
gap, or the comparison of post-state, effects and (sequence) step summaries. -/
def compareReplay (cmp : Comparator) (hook : NanHook) (r : Rec) (post : WaveState c)
    (rp : Replay c) : Verdict :=
  match rp.outcome with
  | .gap g => .gap g.reason
  | .done got fx allow =>
    match compareStates cmp hook r allow post got with
    | some d => .fail d
    | none =>
      match compareEffects r fx got with
      | some d => .fail d
      | none =>
        if r.boundary == "sequence" then
          match compareSteps r rp.steps with
          | some d => .fail d
          | none => .pass
        else .pass

def verdict (cmp : Comparator) (hook : NanHook) (table : Table) (r : Rec) (steps : Nat)
    (pre post : WaveState c) : Verdict :=
  if (table r.cls).isNone then .gap noForm else
  let first := compareReplay cmp hook r post (replay table c r.boundary r.words steps pre)
  match first with
  | .fail _ =>
    if r.boundary == "sequence" && !cmp.exactModes.contains r.mode && cmp.nanModes.contains r.mode then
      let choose := choosePayloads (hook r.cls r.mode) post
      match compareReplay cmp noNanAllowance r post (sequence table c r.words steps pre choose) with
      | .pass => .pass
      | _ => first
    else first
  | _ => first

/-! ## Seeded faults (`isatest_o1_cdna5 --seed`), for the comparator self-test -/

/-- `v_mov_b32` (class 292) runs on every lane of the wave, ignoring EXEC: a wrong write mask,
detected at a VGPR word of a record with inactive lanes. -/
def seedWrongMask (table : Table) : Table := fun cls =>
  match table cls with
  | some f =>
    if cls == 292 then
      let run : (c : WaveConfig) → Exec.Cdna5.Inst → WaveState c →
          Except Exec.Gap (WaveState c × Exec.Result) := fun c i s =>
        match f.kernel with
        | .body b => Exec.runBody (b c i) s
        | .full k => k c i s
      let k : (c : WaveConfig) → Exec.Cdna5.Inst → WaveState c →
          Except Exec.Gap (WaveState c × Exec.Result) := fun c i s =>
        (run c i { s with exec := s.exec ||| c.laneMask }).map
          fun (t, r) => ({ t with exec := s.exec }, r)
      some { f with kernel := .full k }
    else some f
  | none => none

/-- `s_set_vgpr_msb` (class 142) is never dropped: the setreg hazard latch is ignored, detected
by the gate sequences that arm it. -/
def seedNoHazardDrop (table : Table) : Table := fun cls =>
  (table cls).map fun f => if cls == 142 then { f with setVgprMsb := false } else f

-- The code image: the record's words, then `s_nop`; the trap handler's `s_nop`; nothing else.
#guard fetchWindow #[1, 2] 0x100000 == some #[1, 2, sNop, sNop]
#guard fetchWindow #[1, 2] 0x100004 == some #[2, sNop, sNop, sNop]
#guard (fetchWindow #[1] 0x100024).isNone
#guard fetchWindow #[1] 0x100020 == some #[sNop, 0, 0, 0]
#guard fetchWindow #[1] 0x200000 == some #[sNop, sNop, sNop, sNop]
#guard (fetchWindow #[1] 0x100002).isNone && (fetchWindow #[1] 0).isNone
-- A step's UB count appears only when it is not 0 (`record.cpp`, the sequence steps).
#guard (stepJson (c := WaveConfig.gfx1250Full) true none).compress ==
  "{\"exec\":\"0x0000000000000000\",\"mode\":\"0x00000000\",\"pc\":\"0x0000000000000000\",\"run\":\"released\",\"setreg_msb_hazard\":false,\"step\":true,\"vcc\":\"0x0000000000000000\"}"
#guard ((stepJson (c := WaveConfig.gfx1250Full) true none 2).getObjValAs? Nat
  "isa_diagnostics").toOption == some 2

-- A same-value write removes freedom only from the bits and lane it writes.
#guard Id.run do
  let s := WaveState.dispatchRaw WaveConfig.gfx1250Full {} 0
  let x := Cell.vgpr 0 0
  let old : Exec.Allow := { cell := x, ok := fun _ => true }
  let accepts := fun writes w =>
    mirrorAllowance 0 0 (nextAllow 1 s s writes [old] []) x (fun _ => w) 0
  return accepts [] 1 && accepts [.word (.vgpr 0 1) 0] 1 && !accepts [.word x 0] 1 &&
    !accepts [.bits x 1 0] 1 && accepts [.bits x 1 0] 2

-- v_add_f32 may vary the payload. A following v_mov_b32 from an independent register
-- fixes it even when the move writes exactly the add's representative.
#guard Id.run do
  let c := { WaveConfig.gfx1250Full with semantics := .loose, hostFlags := 0 }
  let s := { WaveState.dispatchRaw c {} 0x100000 with exec := 1, mode := 0x3f0 }
  let s := (s.setVgprLaneRaw 0 0 0x7fc12345).setVgprLaneRaw 1 0 0x3f800000
  let s := s.setVgprLaneRaw 2 0 0x7fc12345
  let add := 0x06000300#32
  let mov := 0x7e000302#32
  -- A copy to v2 must also commit v0, even though it leaves v0 untouched.
  let copy := 0x7e040300#32
  for (ws, expected) in [(#[mov], false), (#[add, sNop], true), (#[add, mov], false),
      (#[add, copy], false)] do
    let .done t _ al := (sequence Exec.Table.forms5 c ws ws.size s).outcome | return false
    if t.readVgprLane 0 0 != 0x7fc12345 then return false
    if mirrorAllowance 565 0 al (.vgpr 0 0) (fun _ => 0x7fc12344) 0x7fc12345 != expected then
      return false
  -- A different NaN must be chosen before the copy and agree in both registers.
  let words := #[add, copy]
  let rp := sequence Exec.Table.forms5 c words 2 s
  let .done t fx _ := rp.outcome | return false
  let json := Json.mkObj [("effects", Json.mkObj (effectsJson fx t)),
                          ("sequence", Json.mkObj [("steps", .arr rp.steps)])]
  let r : Rec := { json, corpus := "", cls := 565, mnemonic := "V_ADD_F32", index := 0,
                   seed := 0, control := "", boundary := "sequence", mode := 0, sgprs := 0,
                   vgprs := 3, accum := 0, flags := 0, words, decodeId := 565, decodeSize := 4,
                   locs := #[] }
  let cmp : Comparator := { exactModes := #[], nanModes := #[0] }
  for x in [0x7fc12345#32, 0x7fc12344, 0x3f800000] do
    for y in [0x7fc12345#32, 0x7fc12344, 0x3f800000] do
      let want := (t.setVgprLaneRaw 0 0 x).setVgprLaneRaw 2 0 y
      let passes := fun hook => match verdict cmp hook Exec.Table.forms5 r 2 s want with
        | .pass => true
        | _ => false
      if passes mirrorAllowance != (x == y && x != 0x3f800000) then return false
      if passes noNanAllowance != (x == y && x == 0x7fc12345) then return false
  return true

end RjIsaTest.O1.Cdna5
