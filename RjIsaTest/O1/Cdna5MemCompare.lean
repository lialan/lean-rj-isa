-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.MemImage
import RjIsaTest.O1.Cdna5MemRequest
import RjIsaTest.O1.Cdna5MemIssue
import RjIsaTest.O1.Cdna5MemTensor

/-!
# cdna5 O1 memory records: round trip and callback verdict

The gfx1250 counterpart of `RjIsaTest.O1.MemMain`'s record checks (`docs/memory_oracle.md`,
"cdna5 (gfx1250)"). A cdna5 memory record is a cdna4 memory record with `"arch":"cdna5"`, the
cdna5 register shapes (`RjIsaTest.O1.Cdna5`, memory misc keys: no debugger keys) and, on the
`gate_deferred` cases, a `deferred` object; `mem`, the boundaries' memory parts, the request
schema and the effects are cdna4's (`RjIsaTest.O1.Mem`), so their parsers and renderers are
reused unchanged.

* `memRoundTrip`: the record's key set, `mem` and both boundaries' memory parts and effects
  render back, the LDS window, scratch lane size and apertures go through `WaveState`, the
  callback request's `pipeline` fields are at their reset values, `load_mismatch` is empty, the
  page and LDS images round-trip, and a `deferred` object has the recorded key sets;
* `callbackRoundTrip`: the callback boundary's register part renders back from the issue
  boundary's pre-state;
* `verdictCallback`: no form, `gap` (`noForm`); otherwise `Step.Cdna5.executeInstruction` on the
  pre-state with the case's memory setup and the comparison of the full register post-state, the
  effects and the handed-over request (`handedOver`, the locked kernel's `Result.mem`, rendered
  by `replayRequest`; every `exact` field, all lanes).
-/

namespace RjIsaTest.O1.Cdna5.Mem

open Lean RjIsa RjIsaTest.O1 RjIsaTest.O1.Mem

/-- Top-level keys of a cdna5 memory record (`deferred` only on `gate_deferred` cases). -/
def recordKeys (deferred : Bool) : List String :=
  ["v", "arch", "corpus", "class", "mnemonic", "family", "index", "seed", "control", "boundary",
   "mode", "trap_handler", "cfg", "flags", "words", "decode", "decl", "implicit", "pre", "post",
   "diff", "effects", "mem", "callback", "issue"] ++ (if deferred then ["deferred"] else [])

/-- Keys of a `deferred` object and of one held submission (`oracle/isarec/mem/cdna5`). -/
def deferredKeys : List String :=
  ["cluster", "tail", "targets_calls", "submits", "wait_steps", "at_wait", "at_wait_diff",
   "lds_at_wait", "delivered", "bytes_written", "after_steps", "after", "after_diff", "lds_after"]
def submitKeys : List String :=
  ["dispatch_id", "source_wg_id", "source_cluster_rank", "source_lds_base", "mcast_mask",
   "source_rank_selected", "wait_counter_type", "bytes_per_lane", "wf_size", "lane_mask",
   "per_lane_addr", "per_lane_global_addr", "per_lane_lds_addr", "payload", "targets",
   "completion"]

def sameKeys (got want : List String) : Bool := got.all want.contains && want.all got.contains

/-- Whether a record is a deferred-gate case (it carries `deferred`). -/
def isDeferred (j : Json) : Bool := (j.getObjVal? "deferred").toOption.isSome

/-- The deferred gate's cluster placement (`deferred.cluster`: rank, size). -/
def clusterOf (j : Json) : Option (Nat × Nat) := do
  let cl ← (j.getObjVal? "deferred" >>= (·.getObjVal? "cluster")).toOption
  pure ((cl.getObjValAs? Nat "rank").toOption.getD 0, (cl.getObjValAs? Nat "size").toOption.getD 1)

/-- The structure of a `deferred` object: its keys, the cluster, the submissions' keys. -/
def checkDeferred (d : Json) : Except String Unit := do
  unless sameKeys (← objKeys d) deferredKeys do throw s!"deferred keys {← objKeys d}"
  let cl ← d.getObjVal? "cluster"
  unless sameKeys (← objKeys cl) ["rank", "size"] do throw "deferred.cluster keys"
  for s in ← d.getObjValAs? (Array Json) "submits" do
    unless sameKeys (← objKeys s) submitKeys do throw s!"deferred.submits keys {← objKeys s}"

variable {c : WaveConfig}

/-- The case's memory setup, the process id the recorder gives the wave (the VMID, as
`RjIsaTest.O1.Mem.withIssue` on cdna4) and, on a deferred gate, its cluster placement, in a wave
state. -/
def withSetup (j : Json) (s : WaveState c) (m : MemSetup) : WaveState c :=
  let s := withMem s m
  let s := { s with ident := { s.ident with processId := BitVec.ofNat 32 m.layout.vmid } }
  match clusterOf j with
  | some (rank, size) =>
    { s with ident := s.ident.setClusterInfo (BitVec.ofNat 32 rank) (BitVec.ofNat 32 size) }
  | none => s

/-- The callback boundary's register part (`callbackView`) from the issue boundary's pre-state:
its post side, full-state diff and execution error render back. -/
def callbackRoundTrip (cr : Rec) (pre : WaveState c) : Except String Unit := do
  let post ← Cdna5.postState c cr pre true
  unless jeq (Cdna5.renderSide cr post true) (← cr.json.getObjVal? "post") do
    throw "post side differs"
  unless jeq (Cdna5.renderDiff pre post true) (← cr.json.getObjVal? "diff") do
    throw "full-state diff differs"
  let fx ← cr.json.getObjVal? "effects"
  unless execErrorName post.execError == (← fx.getObjValAs? String "exec_error") do
    throw "execution error differs"

/-- The request tag of a request that is neither a vector nor a scalar `MemRequest`: the tensor
DMA (`TENSOR_LOAD_TO_LDS`, `TENSOR_STORE_FROM_LDS`) records it with no fields
(`oracle/isarec/comparator_mem_cdna5.json`). -/
def otherTag : String := "other"

/-- The tensor DMA classes: their callback request is the `other` request, and
`isatest_o1_mem_cdna5` tallies their `tensorVerdict` under boundary `tensor`. -/
def tensorClasses : List Nat := [1447, 1448]

#guard tensorClasses.map (fun k => Decode.Cdna5.Gen.classes[k]?.map (·.ir)) ==
  [some "TENSOR_LOAD_TO_LDS", some "TENSOR_STORE_FROM_LDS"]

/-- `MemRec.parse` for a cdna5 record: a boundary whose request tag is `other` must have an empty
request (resp. request delta) and parses as a field-less request of that tag. -/
def parseMemRec (j : Json) : Except String MemRec := do
  let field (b key : String) (j : Json) : Except String (Json × Bool) := do
    let bj ← j.getObjVal? b
    if (bj.getObjValAs? String "request_tag").toOption != some otherTag then return (j, false)
    unless jeq (← bj.getObjVal? key) (Json.mkObj []) do
      throw s!"{b}: a request of tag {otherTag} has fields"
    pure (j.setObjVal! b (bj.setObjVal! "request_tag" (.str "none")), true)
  let (j, cbOther) ← field "callback" "request" j
  let (j, isOther) ← field "issue" "request_delta" j
  let m ← MemRec.parse j
  pure { m with
    callback := if cbOther then { m.callback with requestTag := otherTag } else m.callback
    issue := if isOther then { m.issue with requestTag := otherTag } else m.issue }

/-- The memory round trip of a parsed cdna5 record. -/
def memRoundTrip (j : Json) (r : Rec) (pre : WaveState c) : Except String Unit := do
  let deferred := isDeferred j
  unless sameKeys (← objKeys j) (recordKeys deferred) do throw s!"record keys {← objKeys j}"
  unless (j.getObjValAs? String "arch").toOption == some "cdna5" do throw "not a cdna5 record"
  if deferred then
    unless r.control.startsWith "gate_deferred/" do throw "deferred outside a gate_deferred case"
    checkDeferred (← j.getObjVal? "deferred")
  let m ← parseMemRec j
  let memJ ← j.getObjVal? "mem"
  unless jeq m.setup.render memJ do throw "mem does not round-trip"
  unless jeq (Json.mkObj (memSide (withMem pre m.setup))) (Json.mkObj (← memSideOf memJ)) do
    throw "LDS window, scratch lane size or apertures do not round-trip through WaveState"
  let cbJ ← j.getObjVal? "callback"
  let cbR := Json.mkObj (m.callback.toJsonFields ++
    [("post", ← cbJ.getObjVal? "post"), ("diff", ← cbJ.getObjVal? "diff"),
     ("effects", renderObj effectsMembers m.callbackEffects)])
  unless jeq cbR cbJ do throw "callback memory part does not round-trip"
  unless jeq (Json.mkObj m.issue.toJsonFields) (← j.getObjVal? "issue") do
    throw "issue memory part does not round-trip"
  unless jeq (renderObj effectsMembers m.issueEffects) (← j.getObjVal? "effects") do
    throw "effects do not round-trip"
  for (name, fx) in [("callback", m.callbackEffects), ("issue", m.issueEffects)] do
    unless (fx.get? "load_mismatch") == some (.str "") do
      throw s!"{name}: recorder load mismatch {(fx.get? "load_mismatch").map repr}"
  if m.callback.requestTag != otherTag then
    if let some e := checkPipelineReset m.callback.requestTag m.callback.request then
      throw s!"callback request: {e}"
  unless m.issue.isDelta && !m.callback.isDelta do throw "request kinds"
  let ldsPre := ldsInitial r.seed m.setup.layout.ldsBytes m.setup.ldsInit
  discard <| (roundTripImages r.seed m.setup m.callback ldsPre).mapError (s!"callback: {·}")
  discard <| (roundTripImages r.seed m.setup m.issue ldsPre).mapError (s!"issue: {·}")

/-- First difference between the record's callback request and the replay's (`replayRequest`):
the tag, then every `exact` field. -/
def compareReplayRequest (wantTag : String) (want : Fields) (got : String × Fields) :
    Option String :=
  let (tag, fields) := got
  if tag != wantTag then some s!"request tag: want {wantTag} got {tag}"
  else if tag == otherTag then none
  else match requestSchema tag with
    | some schema => compareFields schema .exact want fields
    | none => some s!"request tag {tag}"

/-- The request a form hands over at the callback boundary: `Result.mem` of its locked kernel on
`pre` (`Step.Cdna5.executeLocked`; a cdna5 memory form puts its request's cdna4 projection
there), `none` on a gap. `Step.Cdna5.executeInstruction`'s effects do not carry it
(`Step.bodyEffects`). -/
def handedOver (c : WaveConfig) (f : Exec.Cdna5.Form) (i : Exec.Cdna5.Inst) (pre : WaveState c) :
    Option RjIsa.Mem.MemRequest :=
  match Step.Cdna5.executeLocked c f i pre with
  | .ok (_, r) => r.mem
  | .error _ => none

/-- The callback-boundary verdict of a cdna5 memory record: `gap` (`noForm`) without a form, the
model's gap, else the register part (`Cdna5.compareStates`, `compareEffects`) and the request
(`compareReplayRequest` on `replayRequest` of the effects with the form's `handedOver` request).
`pre` is the state with the case's memory setup (`withSetup`), `post` the recorded callback
post-state on it, `cb` the callback view. -/
def verdictCallback (cmp : Comparator) (hook : NanHook) (table : Table) (cb : Rec)
    (wantTag : String) (want : Fields) (pre post : WaveState c) : Verdict :=
  if (table cb.cls).isNone then .gap noForm else
  match decodeFirst cb.words with
  | .error e => .gap s!"cdna5 decode: {e}"
  | .ok (d, _) =>
    let i := Step.Cdna5.instOfDecoded d
    match table i.cls with
    | none => .gap noForm
    | some f =>
      match Step.Cdna5.executeInstruction c i pre table with
      | .gap g => .gap g.reason
      | .done got fx allow =>
        match Cdna5.compareStates cmp hook cb allow post got with
        | some d => .fail d
        | none =>
          match compareEffects cb fx got with
          | some d => .fail d
          | none =>
            let fx := { fx with mem := handedOver c f i pre }
            match compareReplayRequest wantTag want (replayRequest c f i cb pre fx) with
            | some d => .fail d
            | none => .pass

#guard (recordKeys false).length == 25 && (recordKeys true).length == 26
#guard deferredKeys.length == 14 && submitKeys.length == 16
#guard Cdna5.memMiscKeys.length == 12

end RjIsaTest.O1.Cdna5.Mem
