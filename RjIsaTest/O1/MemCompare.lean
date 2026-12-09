-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.MemField
import RjIsaTest.O1.Compare

/-!
# O1 memory records: the `MemRequest` comparison schema

The field lists of a prepared memory request (`VectorMemState`, `ScalarMemState`), a routed-access
observation (`MemoryAccessObservation`) and a backing access, as data: key, encoding
(`MemField.FieldKind`) and comparison rule. `docs/memory_oracle.md` describes them; the recorder
writes them in `oracle/isarec/mem/request.cpp` and `record.cpp`.

Rules:
* `exact`: prepared by the class body (`execute_impl`); a Lean `MemRequest`, rendered to this
  schema (fields it does not model at their member initializers), must equal the record's
  callback request, every lane of per-lane arrays included.
* `pipeline`: set by the CU or the memory pipeline after the body (routing, translation,
  residency, completion data), not part of the Lean `MemRequest`. At the callback boundary it must
  be at its reset value; the issue boundary records it in `request_delta`.

`compareFields` is the field-by-field comparison. `renderRequest` writes a Lean request
(`RjIsa.Mem.MemRequest`) in this schema and `verdictMemCallback` is a memory record's verdict at
the callback boundary: the register part as in the ALU replay and the request, tag and every
`exact` field. The issue boundary is `not-started` for every memory class.
-/

namespace RjIsaTest.O1.Mem

open Lean RjIsa RjIsaTest.O1

inductive Rule where
  | exact
  | pipeline
  deriving BEq, Repr, Inhabited

structure Field where
  key : String
  kind : FieldKind
  rule : Rule := .exact
  deriving Repr, Inhabited

private def s (k : String) (kind : Kind) (rule : Rule := .exact) : Field :=
  { key := k, kind := .scalar kind, rule }

private def lanes (k : String) (digits : Nat) : Field := s k (.elems (some 64) digits)

def issueInfoMembers : List Member :=
  [⟨"obligations", .natTriples⟩, ⟨"exec_masked", .bool⟩, ⟨"counts_with_empty_exec", .bool⟩]
def ldsRangeMembers : List Member := [⟨"begin", .hex32⟩, ⟨"end", .hex64⟩]
def gdsRegisterMembers : List Member :=
  [⟨"operand", .hex32⟩, ⟨"logical_wave", .nat⟩, ⟨"index", .nat⟩, ⟨"flags", .nat⟩,
   ⟨"crawler_increment", .nat⟩, ⟨"ordered", .bool⟩, ⟨"subtract", .bool⟩]
def orderedCountMembers : List Member :=
  [⟨"result_lanes", .hex64⟩, ⟨"address", .hex32⟩, ⟨"value", .hex32⟩, ⟨"exchange", .bool⟩,
   ⟨"release", .bool⟩]
def bufferFormatMembers : List Member := [⟨"widths", .natList⟩, ⟨"number", .nat⟩]
def translatedMembers : List Member :=
  [⟨"initialized", .bool⟩, ⟨"requests", .nat⟩, ⟨"access", .bool⟩]

/-- `VectorMemState` (request tags `global`, `local`), record order
(`oracle/isarec/mem/request.cpp`, `vector_fields`). -/
def vectorFields : List Field := [
  s "lane_mask" .hex64, s "block_dword_mask" .hex32, s "is_block_transfer" .bool,
  s "exec_mask" .hex64, s "wf_size" .nat, s "dst_reg_base" .nat, s "elem_size" .nat,
  s "num_elems" .nat, s "is_load" .bool, s "mtype" .nat, s "wait_counter_type" .nat,
  { key := "routed_issue_info", kind := .obj issueInfoMembers true, rule := .pipeline },
  s "flat_local_lane_mask" .hex64, s "flat_dds_lane_mask" .hex64,
  s "flat_local_oob_lane_mask" .hex64, s "ds_oob_lane_mask" .hex64, s "ds2_oob_lane_mask" .hex64,
  s "flat_memory_violation" .bool, s "flat_aperture_offset" .int,
  s "flat_local_allocation_end" .optHex64,
  { key := "lds_allocation", kind := .obj ldsRangeMembers true },
  s "gds" .bool, s "gds_addresses_normalized" .bool, s "ds_memviol" .bool,
  { key := "gds_register", kind := .obj gdsRegisterMembers true },
  s "buffer_missing_lanes" .hex64 .pipeline, s "buffer_residency_checked" .bool .pipeline,
  s "buffer_tfe" .bool, s "non_temporal" .bool, s "request_force_l1_bypass" .bool,
  s "sign_extend" .bool, s "buffer_format" .hex32,
  { key := "decoded_buffer_format", kind := .obj bufferFormatMembers false },
  s "buffer_format_encoding" .nat, s "buffer_selectors" .hex32, s "buffer_components" .nat,
  s "buffer_d16" .bool, s "check_texel_residency" .bool, s "image_store_component_mask" .hex32,
  s "image_srgb" .bool, s "image_bc_format" .bool, s "image_sampling" .bool,
  s "scratch_swizzle" .bool, s "requires_scratch_backing" .bool, s "scratch_lane_mask" .hex64,
  s "scratch_addr_stride" .nat, s "scratch_swizzle_unit" .nat, s "scratch_addr_base_offset" .nat,
  s "d16_hi" .bool, s "d16_lo" .bool, s "atomic_op" .atomicOp, s "packed_denorm_mode" .nat,
  s "atomic_denorm_mode" .nat, s "atomic_lds_denorm_mode" .nat, s "atomic_legacy_minmax" .bool,
  s "atomic_minmax_snan_wins" .bool, s "atomic_source_nan_first" .bool,
  s "lds_dword_extend" .bool, s "lds_dst" .bool, s "lds_base" .hex32, s "lds_src" .bool,
  s "lds_per_lane_addr" .bool, s "cluster_multicast" .bool, s "cluster_mcast_mask" .hex32,
  s "issue_pc" .hex64 .pipeline, s "wg_id" .nat, s "wf_id" .nat, s "transpose" .nat,
  s "lds_stack_inputs" .nat, s "lds_stack_size" .nat, s "lds_stack_flags" .nat,
  s "gds_m0" .optHex32,
  { key := "ordered_count", kind := .obj orderedCountMembers true },
  s "ds_src2" .bool, s "ds2_active" .bool, s "ds2_dst_reg_base" .nat,
  s "address_range_violation_lanes" .hex64,
  lanes "per_lane_addr" 16, lanes "image_bc_texels" 2, lanes "per_lane_lds_addr" 8,
  lanes "per_lane_lds_src_bytes" 2, lanes "ds2_per_lane_addr" 16,
  s "element_lane_masks" .hex64List, s "aux_state" .strList,
  s "response_data" .bytes .pipeline, s "store_data" .bytes, s "ds2_store_data" .bytes,
  s "ds2_response_data" .bytes .pipeline,
  { key := "translated", kind := .obj translatedMembers false, rule := .pipeline }]

def dstRegisterMembers : List Member := [⟨"storage", .nat⟩, ⟨"index", .nat⟩, ⟨"width", .nat⟩]

/-- `ScalarMemState` (request tag `scalar`), record order (`scalar_fields`). -/
def scalarFields : List Field := [
  s "addr" .hex64, s "request_force_l1_bypass" .bool, s "translation_probe" .bool,
  s "memviol" .bool, { key := "dst_register", kind := .obj dstRegisterMembers false },
  s "num_dwords" .nat, s "elem_size" .nat, s "sign_extend" .bool, s "is_load" .bool,
  s "atomic_op" .atomicOp, s "mtype" .nat, s "wait_counter_type" .nat,
  s "load_dword_mask" .hex32, s "response_data" (.elems (some 16) 8) .pipeline,
  s "store_data" (.elems (some 16) 8),
  { key := "translated", kind := .obj translatedMembers false, rule := .pipeline }]

/-- The request schema of a request tag; `none` and `other` have no fields. -/
def requestSchema : String → Option (List Field)
  | "global" | "local" => some vectorFields
  | "scalar" => some scalarFields
  | "none" => some []
  | _ => none

/-- `MemoryAccessObservation` (`observation_fields`). -/
def observationFields : List Field := [
  s "mnemonic" .str, s "operation" .nat, s "addressing" .nat, s "pc" .hex64, s "process_id" .nat,
  s "wavefront_id" .nat, s "route" .str, s "decoded_space" .str, s "normalized_to_local" .bool,
  s "is_load" .bool, s "atomic_op" .atomicOp, s "mtype" .nat, s "wait_counter" .nat,
  s "wavefront_size" .nat, s "element_size_bytes" .nat, s "elements_per_lane" .nat,
  s "active_lane_mask" .hex64, s "architectural_exec_lane_mask" .hex64,
  s "valid_lane_mask" .hex64, s "request_lane_mask" .hex64,
  s "ordered_count_result_lane_mask" .optHex64, s "scratch_lane_mask" .hex64,
  s "flat_local_lane_mask" .hex64, s "flat_dds_lane_mask" .hex64,
  s "flat_local_oob_lane_mask" .hex64, s "flat_local_allocation_end" .optHex64,
  s "scratch_element_stride_bytes" .nat, s "non_temporal" .bool, s "force_l1_bypass" .bool,
  s "lds_destination" .bool, s "addresses" (.elems none 16),
  s "pre_routing_addresses" (.elems none 16), s "element_lane_masks" .hex64List,
  s "secondary_addresses" (.elems none 16), s "image_sample_footprints" .nat,
  { key := "lds_allocation", kind := .obj ldsRangeMembers true },
  s "lds_source_addresses" (.elems none 8), s "ds_suppressed_lanes" .hex64,
  s "ds2_suppressed_lanes" .hex64]

/-- A backing access (`record.cpp`, `access_json`). -/
def accessFields : List Field := [
  s "op" .str, s "kind" .str, s "addr" .hex64, s "size" .nat, s "outcome" .str,
  s "injected" .bool, s "data" .bytes, s "data2" .bytes, s "expected" .hex64,
  s "exchanged" .bool, s "vmcnt" .nat, s "lgkmcnt" .nat]

/-- Boundary effects (`record.cpp`, `effects_json`): the O1 effects plus `detail`,
`slot_released`, `isa_diagnostics` and `load_mismatch`. -/
def effectsMembers : List Member :=
  [⟨"result", .str⟩, ⟨"exec_error", .str⟩, ⟨"detail", .str⟩, ⟨"halted", .bool⟩,
   ⟨"cancelled", .bool⟩, ⟨"slot_released", .bool⟩, ⟨"trap_entries", .nat⟩,
   ⟨"sendmsg", .hex32Pairs⟩, ⟨"alu_exceptions", .hex32List⟩, ⟨"isa_diagnostics", .nat⟩,
   ⟨"step", .bool⟩, ⟨"load_mismatch", .str⟩]

/-- A parsed field list (request, observation, access), in schema order. -/
abbrev Fields := Array (String × FieldVal)

def Fields.get? (f : Fields) (k : String) : Option FieldVal := (f.find? (·.1 == k)).map (·.2)

/-- Parse every field of a schema (`partial_`: only the present ones, as in `request_delta`);
the object's keys must be schema keys. -/
def parseFields (schema : List Field) (j : Json) (partial_ : Bool := false) :
    Except String Fields := do
  let keys ← objKeys j
  for k in keys do
    unless schema.any (·.key == k) do throw s!"unknown field {k}"
  let mut out : Fields := #[]
  for f in schema do
    match j.getObjVal? f.key with
    | .ok v => out := out.push (f.key, ← (parseField f.kind v).mapError fun e => s!"{f.key}: {e}")
    | .error _ => if !partial_ then throw s!"missing field {f.key}"
  pure out

def renderFields (schema : List Field) (f : Fields) : Json :=
  Json.mkObj (f.toList.map fun (k, v) =>
    (k, renderField ((schema.find? (·.key == k)).map (·.kind) |>.getD (.scalar .str)) v))

/-- First field where `got` differs from `want` among the fields of `rule`
(a field missing on one side differs). -/
def compareFields (schema : List Field) (rule : Rule) (want got : Fields) : Option String :=
  schema.findSome? fun f =>
    if f.rule != rule then none
    else
      let w := want.get? f.key
      let g := got.get? f.key
      if w == g then none
      else
        let show_ (v : Option FieldVal) : String :=
          match v with
          | some x => (renderField f.kind x).compress
          | none => "<absent>"
        some s!"{f.key}: want {show_ w} got {show_ g}"

/-- Reset values of the `pipeline` fields at the callback boundary. -/
def pipelineReset : List (String × Json) :=
  [("routed_issue_info", .null), ("buffer_missing_lanes", .str "0x0000000000000000"),
   ("buffer_residency_checked", .bool false), ("issue_pc", .str "0x0000000000000000"),
   ("response_data", .str ""), ("ds2_response_data", .str ""),
   ("translated", Json.mkObj [("initialized", .bool false), ("requests", toJson (0 : Nat)),
     ("access", .bool false)])]

def scalarResponseReset : Json := .str (String.ofList (List.replicate 128 '0'))

/-- The callback request's `pipeline` fields are at their reset values. -/
def checkPipelineReset (tag : String) (f : Fields) : Option String := Id.run do
  let some schema := requestSchema tag | return some s!"request tag {tag}"
  for fld in schema do
    if fld.rule != .pipeline then continue
    let want : Json :=
      if tag == "scalar" && fld.key == "response_data" then scalarResponseReset
      else (pipelineReset.lookup fld.key).getD .null
    match f.get? fld.key with
    | none => return some s!"{fld.key} absent"
    | some v =>
      let got := renderField fld.kind v
      if got.compress != want.compress then
        return some s!"pipeline field {fld.key} = {got.compress} at the callback boundary"
  return none

/-! ## The Lean request in the schema

`renderRequest` writes a Lean `MemRequest` (`RjIsa.Mem.MemRequest`) as the record's request tag
and `exact` fields, in schema order: the modelled fields from the request, the fields the model
leaves out (`docs/memory.md`) at their C++ member initializers. VGPR bases are relative to the
wave's allocation in Lean and absolute in the record (`vgprBase`). -/

section Render

open RjIsa.Mem

private def num (n : Nat) : FieldVal := .scalar (.num n)
private def flag (b : Bool) : FieldVal := .scalar (.bool b)
private def lanesOf {w : Nat} (v : Vector (BitVec w) 64) : FieldVal :=
  .scalar (.nats (v.toArray.map (·.toNat)))
private def zeros (n : Nat) : FieldVal := .scalar (.nats (Array.replicate n 0))
private def bytesOf (a : Array (BitVec 8)) : FieldVal := .scalar (.nats (a.map (·.toNat)))

/-- Every `exact` field of a vector request, in schema order. -/
def vectorFieldVals (vgprBase : Nat) (r : VectorReq) : List (String × FieldVal) :=
  [("lane_mask", num r.laneMask.toNat), ("block_dword_mask", num 0xFFFFFFFF),
   ("is_block_transfer", flag false), ("exec_mask", num r.execMask.toNat),
   ("wf_size", num r.wfSize), ("dst_reg_base", num ((r.dstRegBase.map (vgprBase + ·)).getD 0)),
   ("elem_size", num r.elemSize), ("num_elems", num r.numElems), ("is_load", flag r.isLoad),
   ("mtype", num r.mtype.value), ("wait_counter_type", num (waitCounterValue r.waitCounterType)),
   ("flat_local_lane_mask", num 0), ("flat_dds_lane_mask", num 0),
   ("flat_local_oob_lane_mask", num 0), ("ds_oob_lane_mask", num 0),
   ("ds2_oob_lane_mask", num 0), ("flat_memory_violation", flag false),
   ("flat_aperture_offset", .scalar (.int 0)), ("flat_local_allocation_end", .scalar .none),
   ("lds_allocation", .null), ("gds", flag false), ("gds_addresses_normalized", flag false),
   ("ds_memviol", flag false), ("gds_register", .null), ("buffer_tfe", flag false),
   ("non_temporal", flag r.nonTemporal), ("request_force_l1_bypass", flag false),
   ("sign_extend", flag r.signExtend), ("buffer_format", num r.bufferFormat.toNat),
   ("decoded_buffer_format", .obj #[("widths", .nats r.decodedBufferFormat.widths.toArray),
     ("number", .num r.decodedBufferFormat.number.value)]),
   ("buffer_format_encoding", num r.bufferFormatEncoding.value),
   ("buffer_selectors", num r.bufferSelectors.toNat), ("buffer_components", num r.bufferComponents),
   ("buffer_d16", flag r.bufferD16), ("check_texel_residency", flag false),
   ("image_store_component_mask", num 0), ("image_srgb", flag false),
   ("image_bc_format", flag false), ("image_sampling", flag false),
   ("scratch_swizzle", flag r.scratchSwizzle),
   ("requires_scratch_backing", flag r.requiresScratchBacking),
   ("scratch_lane_mask", num r.scratchLaneMask.toNat),
   ("scratch_addr_stride", num r.scratchAddrStride), ("scratch_swizzle_unit", num 4),
   ("scratch_addr_base_offset", num r.scratchAddrBaseOffset), ("d16_hi", flag r.d16Hi),
   ("d16_lo", flag r.d16Lo), ("atomic_op", .scalar (.str r.atomicOp.name)),
   ("packed_denorm_mode", num r.packedDenormMode), ("atomic_denorm_mode", num r.atomicDenormMode),
   ("atomic_lds_denorm_mode", num r.atomicLdsDenormMode),
   ("atomic_legacy_minmax", flag r.atomicLegacyMinmax),
   ("atomic_minmax_snan_wins", flag r.atomicMinmaxSnanWins),
   ("atomic_source_nan_first", flag r.atomicSourceNanFirst),
   ("lds_dword_extend", flag r.ldsDwordExtend), ("lds_dst", flag r.ldsDst),
   ("lds_base", num r.ldsBase.toNat), ("lds_src", flag false),
   ("lds_per_lane_addr", flag r.ldsPerLaneAddr), ("cluster_multicast", flag false),
   ("cluster_mcast_mask", num 0), ("wg_id", num r.wgId), ("wf_id", num r.wfId),
   ("transpose", num r.transpose), ("lds_stack_inputs", num 0), ("lds_stack_size", num 0),
   ("lds_stack_flags", num 0), ("gds_m0", .scalar .none), ("ordered_count", .null),
   ("ds_src2", flag false), ("ds2_active", flag r.ds2Active),
   ("ds2_dst_reg_base", num ((r.ds2DstRegBase.map (vgprBase + ·)).getD 0)),
   ("address_range_violation_lanes", num 0), ("per_lane_addr", lanesOf r.perLaneAddr),
   ("image_bc_texels", zeros 64), ("per_lane_lds_addr", lanesOf r.perLaneLdsAddr),
   ("per_lane_lds_src_bytes", zeros 64), ("ds2_per_lane_addr", lanesOf r.ds2PerLaneAddr),
   ("element_lane_masks", .scalar (.nats (r.elementLaneMasks.map (·.toNat)))),
   ("aux_state", .scalar (.strs #[])), ("store_data", bytesOf r.storeData),
   ("ds2_store_data", bytesOf r.ds2StoreData)]

/-- Every `exact` field of a scalar request, in schema order. -/
def scalarFieldVals (r : ScalarReq) : List (String × FieldVal) :=
  [("addr", num r.addr.toNat), ("request_force_l1_bypass", flag false),
   ("translation_probe", flag false), ("memviol", flag false),
   ("dst_register", .obj #[("storage", .num r.dstRegister.storage.value),
     ("index", .num r.dstRegister.index), ("width", .num r.dstRegister.width)]),
   ("num_dwords", num r.numDwords), ("elem_size", num r.elemSize),
   ("sign_extend", flag r.signExtend), ("is_load", flag r.isLoad),
   ("atomic_op", .scalar (.str r.atomicOp.name)), ("mtype", num r.mtype.value),
   ("wait_counter_type", num (waitCounterValue r.waitCounterType)),
   ("load_dword_mask", num r.loadDwordMask.toNat),
   ("store_data", .scalar (.nats (r.storeData.toArray.map (·.toNat))))]

/-- The request tag and `exact` fields of a Lean request (`none`: tag `none`, no fields). -/
def renderRequest (vgprBase : Nat) : Option MemRequest → String × Fields
  | none => ("none", #[])
  | some (.scalar r) => ("scalar", (scalarFieldVals r).toArray)
  | some (.global r) => ("global", (vectorFieldVals vgprBase r).toArray)
  | some (.local r) => ("local", (vectorFieldVals vgprBase r).toArray)

-- The rendered requests have exactly the schema's `exact` fields, in schema order.
#guard ((vectorFieldVals 0 {}).map (·.1)) ==
  ((vectorFields.filter (·.rule == .exact)).map (·.key))
#guard ((scalarFieldVals {}).map (·.1)) ==
  ((scalarFields.filter (·.rule == .exact)).map (·.key))

/-- First difference between the record's callback request and the Lean request: the tag, then
every `exact` field (all lanes of the per-lane arrays). -/
def compareRequest (wantTag : String) (want : Fields) (vgprBase : Nat)
    (got : Option MemRequest) : Option String :=
  let (tag, fields) := renderRequest vgprBase got
  if tag != wantTag then some s!"request tag: want {wantTag} got {tag}"
  else match requestSchema tag with
    | some schema => compareFields schema .exact want fields
    | none => some s!"request tag {tag}"

end Render

/-- The callback-boundary verdict of a memory record: no form, `not-started`; a gap; otherwise
the register part (`RjIsaTest.O1.compareStates`, `compareEffects`: full post-state, execution
error, effects) and the request (`compareRequest`). `pre` is the wave state with the record's
memory setup (`withMem`), `post` the recorded callback post-state on it, `cb` the callback view
of the record. The issue boundary is `not-started` for every memory class. -/
def verdictMemCallback {c : WaveConfig} (cmp : Comparator) (hook : NanHook) (exe : ExecFn)
    (cb : Rec) (wantTag : String) (want : Fields) (pre post : WaveState c) : Verdict :=
  match exe c "callback" cb.words pre with
  | none => .notStarted
  | some (.gap g) => .gap g.reason
  | some (.done got fx allow) =>
    match compareStates cmp hook cb allow post got with
    | some d => .fail d
    | none =>
      match compareEffects cb fx got with
      | some d => .fail d
      | none =>
        match compareRequest wantTag want pre.ident.vgprBase fx.mem with
        | some d => .fail d
        | none => .pass

-- Schema sanity: unique keys, counts as recorded (89 vector, 16 scalar, 39 observation fields).
#guard vectorFields.length == 89 && scalarFields.length == 16 && observationFields.length == 39
#guard (vectorFields.map (·.key)).eraseDups.length == vectorFields.length
#guard (scalarFields.map (·.key)).eraseDups.length == scalarFields.length
#guard (observationFields.map (·.key)).eraseDups.length == observationFields.length
#guard (vectorFields.filter (·.rule == .pipeline)).length == 7
-- compareFields reports the first differing exact field and ignores pipeline fields.
#guard compareFields vectorFields .exact #[("lane_mask", .scalar (.num 1))]
  #[("lane_mask", .scalar (.num 1))] == none
#guard (compareFields vectorFields .exact #[("lane_mask", .scalar (.num 1))]
  #[("lane_mask", .scalar (.num 3))]).isSome
#guard compareFields vectorFields .exact #[("issue_pc", .scalar (.num 1))]
  #[("issue_pc", .scalar (.num 3))] == none

end RjIsaTest.O1.Mem
