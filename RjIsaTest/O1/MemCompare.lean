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

`compareFields` is the field-by-field comparison; `verdictMem` is the memory records' verdict:
`not-started` until a Phase 3 unit gives memory classes an `ExecFn` form.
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

/-- The verdict of a memory record: the Lean executor must not cover memory classes yet
(`ExecFn` stays `not-started`); a form for a memory class needs this comparison wired first. -/
def verdictMem {c : WaveConfig} (exe : ExecFn) (r : Rec) (pre : WaveState c) : Verdict :=
  match exe c r.boundary r.words pre with
  | none => .notStarted
  | some _ => .error s!"class {r.cls} has an ExecFn form; the MemRequest comparison is not wired"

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
