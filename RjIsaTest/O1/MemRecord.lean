-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.MemCompare

/-!
# O1 memory records

Parsing of the memory parts of an O1 memory record (`docs/memory_oracle.md`): the case's memory
setup (`mem`) and the memory part of each boundary (`callback`, `issue`): request, routed
observations, backing accesses, faults, memory-violation offers, steps, counts and the final
byte runs of the touched pages and of the LDS. Every part has a `render` that turns it back into
the record's JSON; `isatest_o1_mem` checks the round trip.
-/

namespace RjIsaTest.O1.Mem

open Lean RjIsaTest.O1

/-- A run of bytes at an address (global memory) or a CU LDS offset. -/
structure ByteRun where
  at_ : Nat
  bytes : ByteArray
  deriving Inhabited

def toBytes (a : Array Nat) : ByteArray := ⟨a.map (·.toUInt8)⟩

def parseRun (key : String) (digits : Nat) (j : Json) : Except String ByteRun := do
  let o ← parseObj [⟨key, if digits == 16 then .hex64 else .hex32⟩, ⟨"bytes", .bytes⟩] j
  let some a := (o.get? key).bind Val.num? | throw s!"run {key}"
  let some b := (o.get? "bytes").bind Val.nats? | throw "run bytes"
  pure { at_ := a, bytes := toBytes b }

def renderRun (key : String) (digits : Nat) (r : ByteRun) : Json :=
  Json.mkObj [(key, hexStr digits r.at_),
    ("bytes", .str (renderElems 2 (r.bytes.data.map (·.toNat))))]

structure PageRun where
  base : Nat
  pages : Nat
  perm : String

/-- The address-space layout (`mem.layout`). -/
structure Layout where
  runs : Array PageRun
  pageBytes : Nat
  vmid : Nat
  shared : Nat × Nat
  priv : Nat × Nat
  ldsBytes : Nat

def pageRunMembers : List Member := [⟨"base", .hex64⟩, ⟨"pages", .nat⟩, ⟨"perm", .str⟩]

def num (o : Obj) (k : String) : Except String Nat :=
  match (o.get? k).bind Val.num? with
  | some n => .ok n
  | none => .error s!"{k}: not a number"

def Layout.parse (j : Json) : Except String Layout := do
  let keys ← objKeys j
  let want := ["pages", "page_bytes", "vmid", "shared_aperture", "private_aperture", "lds_bytes"]
  unless keys.all want.contains && want.all keys.contains do throw s!"layout keys {keys}"
  let runs ← (← (← j.getObjVal? "pages").getArr?).mapM fun p => do
    let o ← parseObj pageRunMembers p
    pure { base := ← num o "base", pages := ← num o "pages",
           perm := ((o.get? "perm").bind Val.str?).getD "" : PageRun }
  let pair (k : String) : Except String (Nat × Nat) := do
    let a ← (← j.getObjVal? k).getArr?
    unless a.size == 2 do throw s!"{k}: pair"
    pure (← hexPrefixed 16 (← a[0]!.getStr?), ← hexPrefixed 16 (← a[1]!.getStr?))
  pure { runs, pageBytes := ← (← j.getObjVal? "page_bytes").getNat?,
         vmid := ← (← j.getObjVal? "vmid").getNat?, shared := ← pair "shared_aperture",
         priv := ← pair "private_aperture", ldsBytes := ← (← j.getObjVal? "lds_bytes").getNat? }

def Layout.render (l : Layout) : Json :=
  Json.mkObj [
    ("pages", .arr (l.runs.map fun r => Json.mkObj [("base", hexStr 16 r.base),
      ("pages", toJson r.pages), ("perm", .str r.perm)])),
    ("page_bytes", toJson l.pageBytes), ("vmid", toJson l.vmid),
    ("shared_aperture", .arr #[hexStr 16 l.shared.1, hexStr 16 l.shared.2]),
    ("private_aperture", .arr #[hexStr 16 l.priv.1, hexStr 16 l.priv.2]),
    ("lds_bytes", toJson l.ldsBytes)]

/-- The case's memory setup (`mem`). -/
structure MemSetup where
  layout : Layout
  ldsBase : BitVec 32
  ldsSize : BitVec 32
  scratchLaneSize : Nat
  maxSteps : Nat
  /-- Global-memory overrides, ascending addresses (`std::map` order). -/
  init : Array ByteRun
  /-- LDS overrides, ascending offsets. -/
  ldsInit : Array ByteRun
  /-- Injected backing responses: data-access index, outcome. -/
  script : Array (Nat × String)

def MemSetup.parse (j : Json) : Except String MemSetup := do
  let keys ← objKeys j
  let want := ["layout", "lds_window", "scratch_lane_size", "max_steps", "init", "lds_init",
    "script"]
  unless keys.all want.contains && want.all keys.contains do throw s!"mem keys {keys}"
  let win ← parseObj [⟨"base", .hex32⟩, ⟨"size", .hex32⟩] (← j.getObjVal? "lds_window")
  let script ← (← (← j.getObjVal? "script").getArr?).mapM fun e => do
    let o ← parseObj [⟨"index", .nat⟩, ⟨"outcome", .str⟩] e
    pure (← num o "index", ((o.get? "outcome").bind Val.str?).getD "")
  pure {
    layout := ← Layout.parse (← j.getObjVal? "layout")
    ldsBase := BitVec.ofNat 32 (← num win "base")
    ldsSize := BitVec.ofNat 32 (← num win "size")
    scratchLaneSize := ← (← j.getObjVal? "scratch_lane_size").getNat?
    maxSteps := ← (← j.getObjVal? "max_steps").getNat?
    init := ← (← (← j.getObjVal? "init").getArr?).mapM (parseRun "addr" 16)
    ldsInit := ← (← (← j.getObjVal? "lds_init").getArr?).mapM (parseRun "off" 8)
    script }

def MemSetup.render (m : MemSetup) : Json :=
  Json.mkObj [
    ("layout", m.layout.render),
    ("lds_window", Json.mkObj [("base", hexStr 8 m.ldsBase.toNat),
      ("size", hexStr 8 m.ldsSize.toNat)]),
    ("scratch_lane_size", toJson m.scratchLaneSize), ("max_steps", toJson m.maxSteps),
    ("init", .arr (m.init.map (renderRun "addr" 16))),
    ("lds_init", .arr (m.ldsInit.map (renderRun "off" 8))),
    ("script", .arr (m.script.map fun (i, o) =>
      Json.mkObj [("index", toJson i), ("outcome", .str o)]))]

/-- One `step()` of the issue boundary. -/
structure StepInfo where
  ret : Bool
  run : String
  pc : Nat
  wait : Array Nat

def stepMembers : List Member :=
  [⟨"ret", .bool⟩, ⟨"run", .str⟩, ⟨"pc", .hex64⟩, ⟨"wait", .natList⟩]
def faultMembers : List Member := [⟨"addr", .hex64⟩, ⟨"kind", .str⟩]
def memviolMembers : List Member := [⟨"addr", .hex64⟩, ⟨"is_write", .bool⟩, ⟨"issue_pc", .hex64⟩]

/-- The memory part of a boundary. `request` is the full request at the callback boundary and the
delta against it at the issue boundary. -/
structure BoundaryMem where
  requestTag : String
  request : Fields
  isDelta : Bool
  routed : Array Fields
  accesses : Array Fields
  faults : Array Obj
  memviol : Array Obj
  steps : Array Obj
  fetches : Nat
  translationFaults : Nat
  executionFailures : Nat
  apertureViolations : Nat
  pagesTouched : Array Nat
  pages : Array ByteRun
  lds : Array ByteRun

def memKeys : List String :=
  ["request_tag", "routed", "accesses", "faults", "memviol", "steps", "fetches",
   "translation_faults", "execution_failures", "aperture_violations", "pages_touched", "pages",
   "lds"]

/-- The key set of a boundary object: the memory keys, `request` or `request_delta`, and for the
callback the register part (`post`, `diff`, `effects`). -/
def boundaryKeys (callback : Bool) : List String :=
  memKeys ++ (if callback then ["request", "post", "diff", "effects"] else ["request_delta"])

/-- Parse a boundary's memory part. `base`: the callback request when parsing the issue boundary
(the delta is a full request when the tag or field count differs from it). -/
def BoundaryMem.parse (j : Json) (callback : Bool) : Except String BoundaryMem := do
  let keys ← objKeys j
  let want := boundaryKeys callback
  unless keys.all want.contains && want.all keys.contains do throw s!"boundary keys {keys}"
  let tag ← (← j.getObjVal? "request_tag").getStr?
  let some schema := requestSchema tag | throw s!"request tag {tag}"
  let request ← if callback then parseFields schema (← j.getObjVal? "request")
    else parseFields schema (← j.getObjVal? "request_delta") (partial_ := true)
  let arr (k : String) : Except String (Array Json) := do (← j.getObjVal? k).getArr?
  let nat (k : String) : Except String Nat := do (← j.getObjVal? k).getNat?
  pure {
    requestTag := tag, request, isDelta := !callback
    routed := ← (← arr "routed").mapM (parseFields observationFields)
    accesses := ← (← arr "accesses").mapM (parseFields accessFields)
    faults := ← (← arr "faults").mapM (parseObj faultMembers)
    memviol := ← (← arr "memviol").mapM (parseObj memviolMembers)
    steps := ← (← arr "steps").mapM (parseObj stepMembers)
    fetches := ← nat "fetches", translationFaults := ← nat "translation_faults"
    executionFailures := ← nat "execution_failures"
    apertureViolations := ← nat "aperture_violations"
    pagesTouched := ← (← arr "pages_touched").mapM fun x => do hexPrefixed 16 (← x.getStr?)
    pages := ← (← arr "pages").mapM (parseRun "addr" 16)
    lds := ← (← arr "lds").mapM (parseRun "off" 8) }

/-- The boundary's memory fields in record form (without the callback's register part). -/
def BoundaryMem.toJsonFields (b : BoundaryMem) : List (String × Json) :=
  let schema := (requestSchema b.requestTag).getD []
  [("request_tag", .str b.requestTag),
   (if b.isDelta then "request_delta" else "request", renderFields schema b.request),
   ("routed", .arr (b.routed.map (renderFields observationFields))),
   ("accesses", .arr (b.accesses.map (renderFields accessFields))),
   ("faults", .arr (b.faults.map (renderObj faultMembers))),
   ("memviol", .arr (b.memviol.map (renderObj memviolMembers))),
   ("steps", .arr (b.steps.map (renderObj stepMembers))),
   ("fetches", toJson b.fetches), ("translation_faults", toJson b.translationFaults),
   ("execution_failures", toJson b.executionFailures),
   ("aperture_violations", toJson b.apertureViolations),
   ("pages_touched", .arr (b.pagesTouched.map (hexStr 16))),
   ("pages", .arr (b.pages.map (renderRun "addr" 16))),
   ("lds", .arr (b.lds.map (renderRun "off" 8)))]

/-- A boundary's effects (`effectsMembers`). -/
def parseEffects (j : Json) : Except String Obj := parseObj effectsMembers j

/-- The whole memory record: setup and both boundaries' memory parts and effects. -/
structure MemRec where
  setup : MemSetup
  callback : BoundaryMem
  issue : BoundaryMem
  callbackEffects : Obj
  issueEffects : Obj

def MemRec.parse (j : Json) : Except String MemRec := do
  let cb ← j.getObjVal? "callback"
  pure {
    setup := ← (MemSetup.parse (← j.getObjVal? "mem")).mapError (s!"mem: {·}")
    callback := ← (BoundaryMem.parse cb true).mapError (s!"callback: {·}")
    issue := ← (BoundaryMem.parse (← j.getObjVal? "issue") false).mapError (s!"issue: {·}")
    callbackEffects := ← (parseEffects (← cb.getObjVal? "effects")).mapError
      (s!"callback effects: {·}")
    issueEffects := ← (parseEffects (← j.getObjVal? "effects")).mapError (s!"effects: {·}") }

/-- The record's JSON with the callback boundary's register part (`callback.post`, `.diff`,
`.effects`) in place of the issue boundary's top-level `post`, `diff`, `effects`, and
`boundary` = `callback`: an O1 record of the callback boundary for `RjIsaTest.O1.roundTrip`. -/
def callbackView (j : Json) : Except String Json := do
  let cb ← j.getObjVal? "callback"
  pure ((((j.setObjVal! "post" (← cb.getObjVal? "post")).setObjVal! "diff"
    (← cb.getObjVal? "diff")).setObjVal! "effects" (← cb.getObjVal? "effects")).setObjVal!
    "boundary" (.str "callback"))

end RjIsaTest.O1.Mem
