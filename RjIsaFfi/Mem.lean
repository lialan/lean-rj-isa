-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Request
import RjIsaFfi.Slice

/-!
# Memory request records (wire version 2 and later, schema 1)

`records m` encodes the request a class body hands over (`RjIsa.Exec.Result.mem`, a
`RjIsa.Mem.MemRequest`) as the reply's memory request record (docs/ffi.md, "Memory requests").
The adapter builds the native `VectorMemState`/`ScalarMemState` from it and attaches it to the
instruction (`set_data`), so rocjitsu's own pipeline routes, translates, completes and writes it
back; shadow mode compares it field by field with the native callback's request.

**Fields.** Every field of `VectorReq` and `ScalarReq` is sent, always (`vectorFields`,
`scalarFields`); the schema's other `exact` fields are absent, which means their member
initializer, as in the Lean type (docs/memory.md, "Fields not in the Lean type"). The exceptions
are `dst_reg_base` and `ds2_dst_reg_base`: `none` (the body did not set it) is absent, i.e. the
initializer 0, and `some n` is `n` **relative to the wave's VGPR allocation** (AccVGPR `k` is
`256 + k`), as in the Lean model; the adapter adds `vgpr_alloc().base`. The scalar `dst_register`
index is the register selector, as in C++. `carriedVector_eq` and `carriedScalar_eq` fail
the build when `VectorReq` or `ScalarReq` gains a field this module does not send.

**Model gaps.** A value the record or the C++ member cannot hold is a model gap, never a silent
drop: a `nat` above its member's width (`u32` for most, `u16`/`u8` for the scalar destination
index/width, `u8` for `transpose`), a decoded buffer format without exactly four channel widths,
or a field value over `maxFieldBytes`.
-/

namespace RjIsaFfi.Mem

open RjIsa RjIsa.Mem RjIsaFfi.Slice

/-- Value encodings (`wire::MemEnc`; `code` is the wire value). -/
inductive Enc where
  | u64 | i64 | u32 | bool | atomicOp | optU64 | optU32 | lanes64 | lanes32 | lanes8 | words16
  | bytes | u64List | strList | object
  deriving DecidableEq, Repr, Inhabited

def Enc.code (e : Enc) : UInt8 := e.ctorIdx.toUInt8 + 1

#guard Enc.object.code == 15 && Enc.u64.code == 1 && Enc.words16.code == 11

/-- Schema 1 for `VectorMemState` (kinds `memGlobal`, `memLocal`): key, encoding and whether the
field is `exact`, in record order (`RjIsaTest.O1.Mem.vectorFields`; `tools/ffi/check_mem_schema.py`
checks the list). -/
def vectorSchema : Array (String × Enc × Bool) := #[
  ("lane_mask", .u64, true), ("block_dword_mask", .u32, true), ("is_block_transfer", .bool, true),
  ("exec_mask", .u64, true), ("wf_size", .u64, true), ("dst_reg_base", .u64, true),
  ("elem_size", .u64, true), ("num_elems", .u64, true), ("is_load", .bool, true),
  ("mtype", .u64, true), ("wait_counter_type", .u64, true), ("routed_issue_info", .object, false),
  ("flat_local_lane_mask", .u64, true), ("flat_dds_lane_mask", .u64, true),
  ("flat_local_oob_lane_mask", .u64, true), ("ds_oob_lane_mask", .u64, true),
  ("ds2_oob_lane_mask", .u64, true), ("flat_memory_violation", .bool, true),
  ("flat_aperture_offset", .i64, true), ("flat_local_allocation_end", .optU64, true),
  ("lds_allocation", .object, true), ("gds", .bool, true), ("gds_addresses_normalized", .bool, true),
  ("ds_memviol", .bool, true), ("gds_register", .object, true),
  ("buffer_missing_lanes", .u64, false), ("buffer_residency_checked", .bool, false),
  ("buffer_tfe", .bool, true), ("non_temporal", .bool, true),
  ("request_force_l1_bypass", .bool, true), ("sign_extend", .bool, true),
  ("buffer_format", .u32, true), ("decoded_buffer_format", .object, true),
  ("buffer_format_encoding", .u64, true), ("buffer_selectors", .u32, true),
  ("buffer_components", .u64, true), ("buffer_d16", .bool, true),
  ("check_texel_residency", .bool, true), ("image_store_component_mask", .u32, true),
  ("image_srgb", .bool, true), ("image_bc_format", .bool, true), ("image_sampling", .bool, true),
  ("scratch_swizzle", .bool, true), ("requires_scratch_backing", .bool, true),
  ("scratch_lane_mask", .u64, true), ("scratch_addr_stride", .u64, true),
  ("scratch_swizzle_unit", .u64, true), ("scratch_addr_base_offset", .u64, true),
  ("d16_hi", .bool, true), ("d16_lo", .bool, true), ("atomic_op", .atomicOp, true),
  ("packed_denorm_mode", .u64, true), ("atomic_denorm_mode", .u64, true),
  ("atomic_lds_denorm_mode", .u64, true), ("atomic_legacy_minmax", .bool, true),
  ("atomic_minmax_snan_wins", .bool, true), ("atomic_source_nan_first", .bool, true),
  ("lds_dword_extend", .bool, true), ("lds_dst", .bool, true), ("lds_base", .u32, true),
  ("lds_src", .bool, true), ("lds_per_lane_addr", .bool, true), ("cluster_multicast", .bool, true),
  ("cluster_mcast_mask", .u32, true), ("issue_pc", .u64, false), ("wg_id", .u64, true),
  ("wf_id", .u64, true), ("transpose", .u64, true), ("lds_stack_inputs", .u64, true),
  ("lds_stack_size", .u64, true), ("lds_stack_flags", .u64, true), ("gds_m0", .optU32, true),
  ("ordered_count", .object, true), ("ds_src2", .bool, true), ("ds2_active", .bool, true),
  ("ds2_dst_reg_base", .u64, true), ("address_range_violation_lanes", .u64, true),
  ("per_lane_addr", .lanes64, true), ("image_bc_texels", .lanes8, true),
  ("per_lane_lds_addr", .lanes32, true), ("per_lane_lds_src_bytes", .lanes8, true),
  ("ds2_per_lane_addr", .lanes64, true), ("element_lane_masks", .u64List, true),
  ("aux_state", .strList, true), ("response_data", .bytes, false), ("store_data", .bytes, true),
  ("ds2_store_data", .bytes, true), ("ds2_response_data", .bytes, false),
  ("translated", .object, false)]

/-- Schema 1 for `ScalarMemState` (kind `memScalar`), as `vectorSchema`
(`RjIsaTest.O1.Mem.scalarFields`). -/
def scalarSchema : Array (String × Enc × Bool) := #[
  ("addr", .u64, true), ("request_force_l1_bypass", .bool, true),
  ("translation_probe", .bool, true), ("memviol", .bool, true), ("dst_register", .object, true),
  ("num_dwords", .u64, true), ("elem_size", .u64, true), ("sign_extend", .bool, true),
  ("is_load", .bool, true), ("atomic_op", .atomicOp, true), ("mtype", .u64, true),
  ("wait_counter_type", .u64, true), ("load_dword_mask", .u32, true),
  ("response_data", .words16, false), ("store_data", .words16, true), ("translated", .object, false)]

#guard vectorSchema.size == 89 && scalarSchema.size == 16

/-- The largest field value a record carries (`wire::kMaxMemFieldBytes`). -/
def maxFieldBytes : Nat := 65536

/-! ## Values -/

def le64 (n : Nat) : ByteArray := putU64 .empty n.toUInt64
def le32 (n : Nat) : ByteArray := putU32 .empty n.toUInt32
def flag (b : Bool) : ByteArray := putU8 .empty (if b then 1 else 0)

/-- A `nat` field (8 bytes) whose C++ member has `bits` bits; a larger value is a model gap. -/
def natIn (key : String) (bits : Nat) (n : Nat) : Except String ByteArray :=
  if n < 2 ^ bits then .ok (le64 n)
  else .error s!"memory request field {key} = {n} does not fit its {bits}-bit member"

def lanes64 (v : Vector (BitVec 64) 64) : ByteArray :=
  v.toArray.foldl (fun b x => putU64 b x.toNat.toUInt64) (.emptyWithCapacity 512)

def lanes32 (v : Vector (BitVec 32) 64) : ByteArray :=
  v.toArray.foldl (fun b x => putU32 b x.toNat.toUInt32) (.emptyWithCapacity 256)

def words16 (v : Vector (BitVec 32) 16) : ByteArray :=
  v.toArray.foldl (fun b x => putU32 b x.toNat.toUInt32) (.emptyWithCapacity 64)

def bytesOf (a : Array (BitVec 8)) : ByteArray := ⟨a.map (·.toNat.toUInt8)⟩

def u64List (a : Array (BitVec 64)) : ByteArray :=
  a.foldl (fun b x => putU64 b x.toNat.toUInt64) .empty

/-- `decoded_buffer_format`: `widths` (u32 count, then u64 each) and `number`. The C++ member is
`std::array<uint32_t, 4>`. -/
def bufferFormat (f : BufFmt.Format) : Except String ByteArray := do
  unless f.widths.length == 4 do
    throw s!"memory request field decoded_buffer_format has {f.widths.length} channel widths, \
      its member 4"
  let mut b := putU32 .empty 4
  for w in f.widths do b := b ++ (← natIn "decoded_buffer_format.widths" 32 w)
  return b ++ le64 f.number.value

/-- Field `i` of `schema`, which must be `key` (the field lists below name each field by its
index and key; a key that is not the schema's at that index, a `pipeline` field or a value over
`maxFieldBytes` is a model gap). Indexing replaces a search of the schema by key per field. -/
def field (schema : Array (String × Enc × Bool)) (i : Nat) (key : String) (value : ByteArray) :
    Except String MemField := do
  let some (k, enc, exact) := schema[i]?
    | throw s!"memory request field {key} is not in schema {memSchema}"
  unless k == key do throw s!"memory request field {key} is not field {i} of schema {memSchema}"
  unless exact do throw s!"memory request field {key} is a pipeline field"
  unless value.size ≤ maxFieldBytes do
    throw s!"memory request field {key} has {value.size} bytes, a record field at most \
      {maxFieldBytes}"
  return { field := i.toUInt16, enc := enc.code, value }

/-! ## Requests -/

/-- The fields of a vector request, in schema order (module doc). -/
def vectorFields (r : VectorReq) : Except String (Array MemField) := do
  let f := field vectorSchema
  let reg (i : Nat) (key : String) : Option Nat → Except String (Array MemField)
    | none => pure #[]
    | some n => return #[← f i key (← natIn key 32 n)]
  return #[
      ← f 0 "lane_mask" (le64 r.laneMask.toNat),
      ← f 3 "exec_mask" (le64 r.execMask.toNat),
      ← f 4 "wf_size" (← natIn "wf_size" 32 r.wfSize)] ++
    (← reg 5 "dst_reg_base" r.dstRegBase) ++ #[
      ← f 6 "elem_size" (← natIn "elem_size" 32 r.elemSize),
      ← f 7 "num_elems" (← natIn "num_elems" 32 r.numElems),
      ← f 8 "is_load" (flag r.isLoad),
      ← f 9 "mtype" (le64 r.mtype.value),
      ← f 10 "wait_counter_type" (le64 (waitCounterValue r.waitCounterType)),
      ← f 28 "non_temporal" (flag r.nonTemporal),
      ← f 30 "sign_extend" (flag r.signExtend),
      ← f 31 "buffer_format" (le32 r.bufferFormat.toNat),
      ← f 32 "decoded_buffer_format" (← bufferFormat r.decodedBufferFormat),
      ← f 33 "buffer_format_encoding" (le64 r.bufferFormatEncoding.value),
      ← f 34 "buffer_selectors" (le32 r.bufferSelectors.toNat),
      ← f 35 "buffer_components" (← natIn "buffer_components" 32 r.bufferComponents),
      ← f 36 "buffer_d16" (flag r.bufferD16),
      ← f 42 "scratch_swizzle" (flag r.scratchSwizzle),
      ← f 43 "requires_scratch_backing" (flag r.requiresScratchBacking),
      ← f 44 "scratch_lane_mask" (le64 r.scratchLaneMask.toNat),
      ← f 45 "scratch_addr_stride" (← natIn "scratch_addr_stride" 32 r.scratchAddrStride),
      ← f 47 "scratch_addr_base_offset" (← natIn "scratch_addr_base_offset" 32 r.scratchAddrBaseOffset),
      ← f 48 "d16_hi" (flag r.d16Hi),
      ← f 49 "d16_lo" (flag r.d16Lo),
      ← f 50 "atomic_op" (putU8 .empty r.atomicOp.value.toUInt8),
      ← f 51 "packed_denorm_mode" (← natIn "packed_denorm_mode" 32 r.packedDenormMode),
      ← f 52 "atomic_denorm_mode" (← natIn "atomic_denorm_mode" 32 r.atomicDenormMode),
      ← f 53 "atomic_lds_denorm_mode" (← natIn "atomic_lds_denorm_mode" 32 r.atomicLdsDenormMode),
      ← f 54 "atomic_legacy_minmax" (flag r.atomicLegacyMinmax),
      ← f 55 "atomic_minmax_snan_wins" (flag r.atomicMinmaxSnanWins),
      ← f 56 "atomic_source_nan_first" (flag r.atomicSourceNanFirst),
      ← f 57 "lds_dword_extend" (flag r.ldsDwordExtend),
      ← f 58 "lds_dst" (flag r.ldsDst),
      ← f 59 "lds_base" (le32 r.ldsBase.toNat),
      ← f 61 "lds_per_lane_addr" (flag r.ldsPerLaneAddr),
      ← f 65 "wg_id" (← natIn "wg_id" 32 r.wgId),
      ← f 66 "wf_id" (← natIn "wf_id" 32 r.wfId),
      ← f 67 "transpose" (← natIn "transpose" 8 r.transpose),
      ← f 74 "ds2_active" (flag r.ds2Active)] ++
    (← reg 75 "ds2_dst_reg_base" r.ds2DstRegBase) ++ #[
      ← f 77 "per_lane_addr" (lanes64 r.perLaneAddr),
      ← f 79 "per_lane_lds_addr" (lanes32 r.perLaneLdsAddr),
      ← f 81 "ds2_per_lane_addr" (lanes64 r.ds2PerLaneAddr),
      ← f 82 "element_lane_masks" (u64List r.elementLaneMasks),
      ← f 85 "store_data" (bytesOf r.storeData),
      ← f 86 "ds2_store_data" (bytesOf r.ds2StoreData)]

/-- The fields of a scalar request, in schema order. -/
def scalarFields (r : ScalarReq) : Except String (Array MemField) := do
  let f := field scalarSchema
  let d := r.dstRegister
  return #[
    ← f 0 "addr" (le64 r.addr.toNat),
    ← f 4 "dst_register" (le64 d.storage.value ++ (← natIn "dst_register.index" 16 d.index) ++
      (← natIn "dst_register.width" 8 d.width)),
    ← f 5 "num_dwords" (← natIn "num_dwords" 32 r.numDwords),
    ← f 6 "elem_size" (← natIn "elem_size" 32 r.elemSize),
    ← f 7 "sign_extend" (flag r.signExtend),
    ← f 8 "is_load" (flag r.isLoad),
    ← f 9 "atomic_op" (putU8 .empty r.atomicOp.value.toUInt8),
    ← f 10 "mtype" (le64 r.mtype.value),
    ← f 11 "wait_counter_type" (le64 (waitCounterValue r.waitCounterType)),
    ← f 12 "load_dword_mask" (le32 r.loadDwordMask.toNat),
    ← f 14 "store_data" (words16 r.storeData)]

/-- The memory request record of a request, or why it cannot be carried (a model gap). -/
def record : MemRequest → Except String MemRecord
  | .scalar r => return { kind := memScalar, fields := ← scalarFields r }
  | .global r => return { kind := memGlobal, fields := ← vectorFields r }
  | .local r => return { kind := memLocal, fields := ← vectorFields r }

/-- The reply's memory request records of a callback result (`Result.mem`): none or one. -/
def records : Option MemRequest → Except String (Array MemRecord)
  | none => pure #[]
  | some m => return #[← record m]

/-! ## Checks -/

/-- A vector request rebuilt from the fields `vectorFields` sends. -/
def carriedVector (r : VectorReq) : VectorReq :=
  { laneMask := r.laneMask, execMask := r.execMask, wfSize := r.wfSize, dstRegBase := r.dstRegBase,
    elemSize := r.elemSize, numElems := r.numElems, isLoad := r.isLoad, mtype := r.mtype,
    waitCounterType := r.waitCounterType, nonTemporal := r.nonTemporal, signExtend := r.signExtend,
    bufferFormat := r.bufferFormat, decodedBufferFormat := r.decodedBufferFormat,
    bufferFormatEncoding := r.bufferFormatEncoding, bufferSelectors := r.bufferSelectors,
    bufferComponents := r.bufferComponents, bufferD16 := r.bufferD16,
    scratchSwizzle := r.scratchSwizzle, requiresScratchBacking := r.requiresScratchBacking,
    scratchLaneMask := r.scratchLaneMask, scratchAddrStride := r.scratchAddrStride,
    scratchAddrBaseOffset := r.scratchAddrBaseOffset, d16Hi := r.d16Hi, d16Lo := r.d16Lo,
    atomicOp := r.atomicOp, packedDenormMode := r.packedDenormMode,
    atomicDenormMode := r.atomicDenormMode, atomicLdsDenormMode := r.atomicLdsDenormMode,
    atomicLegacyMinmax := r.atomicLegacyMinmax, atomicMinmaxSnanWins := r.atomicMinmaxSnanWins,
    atomicSourceNanFirst := r.atomicSourceNanFirst, ldsDwordExtend := r.ldsDwordExtend,
    ldsDst := r.ldsDst, ldsBase := r.ldsBase, ldsPerLaneAddr := r.ldsPerLaneAddr, wgId := r.wgId,
    wfId := r.wfId, transpose := r.transpose, ds2Active := r.ds2Active,
    ds2DstRegBase := r.ds2DstRegBase, perLaneAddr := r.perLaneAddr,
    perLaneLdsAddr := r.perLaneLdsAddr, ds2PerLaneAddr := r.ds2PerLaneAddr,
    elementLaneMasks := r.elementLaneMasks, storeData := r.storeData,
    ds2StoreData := r.ds2StoreData }

/-- A scalar request rebuilt from the fields `scalarFields` sends. -/
def carriedScalar (r : ScalarReq) : ScalarReq :=
  { addr := r.addr, dstRegister := r.dstRegister, numDwords := r.numDwords,
    elemSize := r.elemSize, signExtend := r.signExtend, isLoad := r.isLoad,
    atomicOp := r.atomicOp, mtype := r.mtype, waitCounterType := r.waitCounterType,
    loadDwordMask := r.loadDwordMask, storeData := r.storeData }

/-- The record sends every field of a vector request. A field added to `VectorReq` takes its
default in `carriedVector`, so this fails to build until `vectorFields` and `carriedVector` send
it. -/
theorem carriedVector_eq (r : VectorReq) : carriedVector r = r := by cases r; rfl

/-- The record sends every field of a scalar request (as `carriedVector_eq`). -/
theorem carriedScalar_eq (r : ScalarReq) : carriedScalar r = r := by cases r; rfl

private def sample : VectorReq :=
  { laneMask := 0b101, execMask := 0b111, dstRegBase := some 3, elemSize := 4, numElems := 1,
    perLaneAddr := (Vector.replicate 64 0).set 2 0x1000, storeData := #[1, 2, 3, 4],
    ds2DstRegBase := some 260 }

-- Field indices strictly increase, every one is `exact`, and the encodings are the schema's.
#guard match vectorFields sample with
  | .ok fs => (fs.toList.zip fs.toList.tail).all (fun (a, b) => a.field < b.field) &&
      fs.all fun x => match vectorSchema[x.field.toNat]? with
        | some (_, e, ex) => ex && e.code == x.enc
        | none => false
  | .error _ => false
#guard match vectorFields sample with
  | .ok fs => fs.size == 46 && (fs.map (·.field.toNat)).toList.take 4 == [0, 3, 4, 5]
  | .error _ => false
#guard match vectorFields {} with
  | .ok fs => fs.size == 44 && !(fs.any (·.field == 5)) && !(fs.any (·.field == 75))
  | .error _ => false
#guard match scalarFields {} with
  | .ok fs => (fs.map (·.field.toNat)).toList == [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] &&
      fs.all fun x => match scalarSchema[x.field.toNat]? with
        | some (_, e, ex) => ex && e.code == x.enc
        | none => false
  | .error _ => false
-- Values a C++ member cannot hold are model gaps.
#guard (vectorFields { transpose := 256 }).toOption.isNone
#guard (vectorFields { dstRegBase := some (2 ^ 32) }).toOption.isNone
#guard (vectorFields { decodedBufferFormat := { widths := [8] } }).toOption.isNone
#guard (vectorFields { storeData := Array.replicate (maxFieldBytes + 1) 0 }).toOption.isNone
#guard (scalarFields { dstRegister := { index := 65536 } }).toOption.isNone
-- The record bytes of a scalar request: kind 3, schema 1, 11 fields.
#guard match record (.scalar {}) with
  | .ok m => (encodeMemRecord .empty m).toList.take 12 == [3, 0, 1, 0, 0xEC, 0, 0, 0, 11, 0, 0, 0]
  | .error _ => false

end RjIsaFfi.Mem
