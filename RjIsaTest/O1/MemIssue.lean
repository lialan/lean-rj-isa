-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.MemImage
import RjIsaTest.O1.MemCompare
import RjIsa.Mem.Issue

/-!
# O1 memory records: the issue boundary

The issue-boundary verdict of a memory record (`docs/memory_oracle.md`): the case's memory
(`MemSetup`) as a `RjIsa.Mem.MemSys` (the recorder's address space: its page runs, code pages,
pre-images and injected outcomes, `memSysOf`), `RjIsa.Mem.Issue.issue` on the pre-state for at
most `max_steps` steps, and a comparison of everything the record holds:

* the register post-state and the effects (`compareStates`, `compareEffects`);
* the request tag and delta at the routing hook, the routed-access observations, the backing
  accesses in order with their data and counters, the fault-reporter calls, the
  memory-violation offers, the per-step run state, PC and counters, the fetch, translation-fault,
  execution-failure and aperture-violation counts, the touched data pages, and the final bytes of
  the touched pages and of the LDS (as runs against the pre-images).

The effects members beyond the Lean `Effects` are compared as the issue model determines them
(`compareExtraEffects`): `detail` (the pipeline's execution-error detail, empty without an error;
not compared after a class body's execution error, whose detail the model does not carry),
`slot_released` (an issue never releases the wave's slot) and `isa_diagnostics`. The model
does not count ISA diagnostics: the class bodies' undefined-behavior reports (the negative SMEM
offset, the DS transpose EXEC and alignment checks) are not modeled, and completion reports none,
so the issue count must equal the record's callback count. `load_mismatch` is the recorder's own
pre-state check, required empty by the memory round trip.

`outcomeOf` classifies a record for the counts: `complete`, `retry` (a step waited in
`vmRetry`), `fault` (a fault was reported or offered) or `cancel` (cancelled otherwise).
-/

namespace RjIsaTest.O1.Mem

open Lean RjIsa RjIsa.Mem RjIsaTest.O1

/-- The recorder's code pages (`memrec.h`): the program, the trap handler and its memory. -/
def kCodePc : Nat := 0x100000
def kTba : Nat := 0x200000
def kTma : Nat := 0x300000
/-- `s_nop 0`, the fill of the code pages. -/
def kSNop : Nat := 0xbf800000

def codePages : List Nat := [kCodePc, kTba, kTma]


def permOf (p : String) : Perm :=
  { readable := p.contains 'r', writable := p.contains 'w', executable := p.contains 'x' }

/-- `MemModel::initial_byte`: the code pages hold the instruction words, then `s_nop`; other
bytes are the greatest-start override containing them, else the background. -/
def initialByte (seed : UInt64) (code : Array (BitVec 32)) (init : Array ByteRun)
    (pageBytes a : Nat) : BitVec 8 :=
  let page := a - a % pageBytes
  if codePages.contains page then
    let k := (a - kCodePc) / 4
    let w := if page == kCodePc && k < code.size then code[k]!.toNat else kSNop
    BitVec.ofNat 8 (w >>> (8 * (a % 4)))
  else
    let hit := init.foldl (fun acc e => if e.at_ ≤ a then some e else acc) none
    match hit with
    | some e => if a - e.at_ < e.bytes.size then BitVec.ofNat 8 e.bytes[a - e.at_]!.toNat
      else BitVec.ofNat 8 (bgByte seed memKey a).toNat
    | none => BitVec.ofNat 8 (bgByte seed memKey a).toNat

/-- The case's memory as the recorder builds it. -/
def memSysOf (seed : UInt64) (code : Array (BitVec 32)) (m : MemSetup) : MemSys :=
  let pb := m.layout.pageBytes
  { vm := { layout := { runs := m.layout.runs.toList.map fun r => ⟨r.base, r.pages, permOf r.perm⟩,
                        pageBytes := pb, codePages }
            mem := { init := initialByte seed code m.init pb }
            script := fun n => match m.script.find? (·.1 == n) with
              | some (_, "unavailable") => .unavailable
              | some _ => .faulted
              | none => .complete }
    lds := (ldsInitial seed m.layout.ldsBytes m.ldsInit).data.map fun b => BitVec.ofNat 8 b.toNat
    vmid := m.layout.vmid }

variable {c : WaveConfig}

/-- The issue pre-state: the memory setup (`withMem`) and the process id the recorder gives the
wave (the VMID). -/
def withIssue (s : WaveState c) (m : MemSetup) : WaveState c :=
  let s := withMem s m
  { s with ident := { s.ident with processId := BitVec.ofNat 32 m.layout.vmid } }

private def fNum (n : Nat) : FieldVal := .scalar (.num n)
private def fFlag (b : Bool) : FieldVal := .scalar (.bool b)
private def fNats (a : Array Nat) : FieldVal := .scalar (.nats a)
private def fStr (s : String) : FieldVal := .scalar (.str s)

/-- An observation in the record's schema (`observationFields`). -/
def observationVals (o : Observation) : Fields :=
  #[("mnemonic", fStr o.mnemonic), ("operation", fNum o.operation),
    ("addressing", fNum o.addressing), ("pc", fNum o.pc), ("process_id", fNum o.processId),
    ("wavefront_id", fNum o.wavefrontId), ("route", fStr o.route),
    ("decoded_space", fStr o.decodedSpace), ("normalized_to_local", fFlag o.normalizedToLocal),
    ("is_load", fFlag o.isLoad), ("atomic_op", fStr o.atomicOp.name), ("mtype", fNum o.mtype),
    ("wait_counter", fNum o.waitCounter), ("wavefront_size", fNum o.wavefrontSize),
    ("element_size_bytes", fNum o.elementSizeBytes), ("elements_per_lane", fNum o.elementsPerLane),
    ("active_lane_mask", fNum o.activeLaneMask),
    ("architectural_exec_lane_mask", fNum o.archExecLaneMask),
    ("valid_lane_mask", fNum o.validLaneMask), ("request_lane_mask", fNum o.requestLaneMask),
    ("ordered_count_result_lane_mask", .scalar .none),
    ("scratch_lane_mask", fNum o.scratchLaneMask),
    ("flat_local_lane_mask", fNum o.flatLocalLaneMask), ("flat_dds_lane_mask", fNum 0),
    ("flat_local_oob_lane_mask", fNum o.flatLocalOobLaneMask),
    ("flat_local_allocation_end", match o.flatLocalAllocationEnd with
      | some e => fNum e | none => .scalar .none),
    ("scratch_element_stride_bytes", fNum o.scratchElementStrideBytes),
    ("non_temporal", fFlag o.nonTemporal), ("force_l1_bypass", fFlag false),
    ("lds_destination", fFlag o.ldsDestination), ("addresses", fNats o.addresses),
    ("pre_routing_addresses", fNats o.preRoutingAddresses),
    ("element_lane_masks", fNats o.elementLaneMasks),
    ("secondary_addresses", fNats o.secondaryAddresses), ("image_sample_footprints", fNum 0),
    ("lds_allocation", match o.ldsAllocation with
      | some (b, e) => .obj #[("begin", .num b), ("end", .num e)]
      | none => .null),
    ("lds_source_addresses", fNats o.ldsSourceAddresses),
    ("ds_suppressed_lanes", fNum o.dsSuppressedLanes),
    ("ds2_suppressed_lanes", fNum o.ds2SuppressedLanes)]

/-- `outcome_name`. -/
def outcomeName : VmOutcome → String
  | .complete => "complete" | .unavailable => "unavailable" | .faulted => "faulted"
  | .malformed => "malformed" | .revoked => "revoked"

/-- A backing access in the record's schema (`accessFields`). -/
def accessVals (a : Access) : Fields :=
  #[("op", fStr a.op.name), ("kind", fStr ((a.kind.map (·.name)).getD "")), ("addr", fNum a.addr),
    ("size", fNum a.size), ("outcome", fStr (outcomeName a.outcome)), ("injected", fFlag a.injected),
    ("data", fNats (a.data.map (·.toNat))), ("data2", fNats (a.data2.map (·.toNat))),
    ("expected", fNum a.expected), ("exchanged", fFlag a.exchanged), ("vmcnt", fNum a.vmcnt),
    ("lgkmcnt", fNum a.lgkmcnt)]

def stepVals (s : Issue.StepRec) : Obj :=
  #[("ret", .bool s.ret),
    ("run", .str (match s.run with | .state r => runName r | .cancelled => "cancelled")),
    ("pc", .num s.pc.toNat), ("wait", .nats ((counters s.wait).map (·.toNat)))]

/-- First difference between two lists of schema rows. -/
def compareRows {α : Type} (what : String) (want got : Array α) (cmp : α → α → Option String) :
    Option String :=
  if want.size != got.size then some s!"{what}: want {want.size} got {got.size}"
  else (want.zip got).zipIdx.findSome? fun ((w, g), k) => (cmp w g).map (s!"{what}[{k}].{·}")

def compareObj (schema : List Member) (want got : Obj) : Option String :=
  schema.findSome? fun m =>
    let w := want.get? m.key
    let g := got.get? m.key
    if w == g then none
    else
      let show_ (v : Option Val) := (v.map fun x => (renderVal m.kind x).compress).getD "<absent>"
      some s!"{m.key}: want {show_ w} got {show_ g}"

/-- Every field (both rules). -/
def compareAll (schema : List Field) (want got : Fields) : Option String :=
  (compareFields schema .exact want got).orElse fun _ => compareFields schema .pipeline want got

/-- The final bytes of the touched data pages as runs against their pre-images. -/
def pageRuns (seed : UInt64) (m : MemSetup) (vm : Vm) (pages : Array Nat) : Array ByteRun :=
  let pb := m.layout.pageBytes
  let over := vm.mem.over.toArray
  pages.foldl (fun acc base =>
    let pre := (pageInitial seed m.init pb base).bytes
    let post := over.foldl (fun b (a, v) =>
      if base ≤ a && a < base + pb then b.set! (a - base) v.toNat.toUInt8 else b) pre
    acc ++ diffRuns base pre post) #[]

/-- The issue memory part of a Lean issue, compared with the record's (`want`). -/
def compareIssueMem (seed : UInt64) (setup : MemSetup) (want : BoundaryMem) (ldsPre : ByteArray)
    (t : Issue.Trace) (ms : MemSys) : Option String := Id.run do
  if want.requestTag != t.requestTag then
    return some s!"request_tag: want {want.requestTag} got {t.requestTag}"
  let delta : Fields := match t.issuePc with
    | some pc => #[("issue_pc", fNum pc.toNat)]
    | none => #[]
  if let some schema := requestSchema want.requestTag then
    if let some d := compareAll schema want.request delta then return some s!"request_delta.{d}"
  if let some d := compareRows "routed" want.routed (t.routed.map observationVals)
      (compareFields observationFields .exact) then return some d
  if let some d := compareRows "accesses" want.accesses (ms.vm.log.map accessVals)
      (compareFields accessFields .exact) then return some d
  if let some d := compareRows "faults" want.faults
      (ms.vm.faults.map fun (a, k) => #[("addr", .num a), ("kind", .str k.name)])
      (compareObj faultMembers) then return some d
  if let some d := compareRows "memviol" want.memviol
      (t.memviol.map fun (a, w, pc) => #[("addr", .num a), ("is_write", .bool w), ("issue_pc", .num pc)])
      (compareObj memviolMembers) then return some d
  if let some d := compareRows "steps" want.steps (t.steps.map stepVals) (compareObj stepMembers) then
    return some d
  for (k, w, g) in [("fetches", want.fetches, ms.vm.fetches),
      ("translation_faults", want.translationFaults, ms.vm.translationFaults),
      ("execution_failures", want.executionFailures, t.executionFailures),
      ("aperture_violations", want.apertureViolations, 0)] do
    if w != g then return some s!"{k}: want {w} got {g}"
  let touched := ms.vm.pages.qsort (· < ·)
  if want.pagesTouched != touched then
    return some s!"pages_touched: want {want.pagesTouched.map (hex64 ∘ BitVec.ofNat 64)} got {touched.map (hex64 ∘ BitVec.ofNat 64)}"
  let runs := pageRuns seed setup ms.vm touched
  unless runsEq runs want.pages do
    return some s!"pages: want {want.pages.size} runs got {runs.size} (first differing run {(((runs.zip want.pages).find? fun (a, b) => a.at_ != b.at_ || a.bytes != b.bytes).map (hex64 ∘ BitVec.ofNat 64 ∘ (·.1.at_)))})"
  let ldsPost : ByteArray := ⟨ms.lds.map (·.toNat.toUInt8)⟩
  let ldsRuns := diffRuns 0 ldsPre ldsPost
  unless runsEq ldsRuns want.lds do
    return some s!"lds: want {want.lds.size} runs got {ldsRuns.size} (first {(ldsRuns[0]?.map (·.at_))} vs {(want.lds[0]?.map (·.at_))})"
  return none

/-- The record's effects members beyond the Lean `Effects` (module docstring); `cb` is the
record's callback effects. -/
def compareExtraEffects (fx cb : Obj) (t : Issue.Trace) : Option String :=
  let check (k : String) (want : Option Val) : Option String :=
    if fx.get? k == want then none
    else some s!"effects.{k}: want {repr (fx.get? k)} got {repr want}"
  let detail := match t.detail with
    | some d => check "detail" (some (.str d))
    | none => none
  detail.orElse fun _ => (check "slot_released" (some (.bool false))).orElse fun _ =>
    check "isa_diagnostics" (cb.get? "isa_diagnostics")

/-- The record's issue outcome for the counts. -/
def outcomeOf (b : BoundaryMem) (fx : Obj) : String :=
  if fx.get? "cancelled" == some (.bool true) then
    if b.faults.isEmpty && b.memviol.isEmpty then "cancel" else "fault"
  else if b.steps.any fun s => s.get? "run" == some (.str "vmRetry") then "retry"
  else "complete"

/-- The issue-boundary verdict of a memory record: `not-started` without a form; a gap; else the
register post-state, the effects and the memory part (module docstring). `pre` is the issue
pre-state and `post` the recorded issue post-state on it (both with `withIssue`). -/
def verdictMemIssue (cmp : Comparator) (hook : NanHook) (table : Nat → Option Exec.Cdna4.Form)
    (r : Rec) (m : MemRec) (pre post : WaveState c) : Verdict :=
  let padded := r.words ++ Array.replicate (4 - min 4 r.words.size) 0
  match Decode.decodeWindow padded with
  | .error _ => .notStarted
  | .ok (i, _) =>
    if (table i.cls).isNone then .notStarted
    else
      match Issue.issue c table m.setup.maxSteps pre (memSysOf r.seed r.words m.setup) with
      | .error g => .gap g.reason
      | .ok d =>
        match compareStates cmp hook r d.allow post d.post with
        | some e => .fail s!"state: {e}"
        | none =>
          match (compareEffects r d.fx d.post).orElse fun _ =>
              compareExtraEffects m.issueEffects m.callbackEffects d.trace with
          | some e => .fail e
          | none =>
            let ldsPre := ldsInitial r.seed m.setup.layout.ldsBytes m.setup.ldsInit
            match compareIssueMem r.seed m.setup m.issue ldsPre d.trace d.mem with
            | some e => .fail e
            | none => .pass

end RjIsaTest.O1.Mem
