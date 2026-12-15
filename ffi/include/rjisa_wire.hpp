// SPDX-License-Identifier: MIT
// C++ codec of the FFI wire formats (docs/ffi.md): Level A frames and replies, Level B requests
// and replies. Header-only and independent of rocjitsu, so the rocjitsu adapter, the Level A
// shims and the contract tests share one parser. Every parser validates the complete reply
// before returning it; callers apply effects only after a successful parse and check.
#ifndef RJISA_WIRE_HPP_
#define RJISA_WIRE_HPP_

#include "rjisa_ffi.h"

#include <algorithm>
#include <bit>
#include <iterator>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>

namespace rjisa::wire {

// ---------------------------------------------------------------------------------------------
// Bytes

// The wire formats are little-endian; the codec copies host words as they are.
static_assert(std::endian::native == std::endian::little, "the FFI codec needs a little-endian host");

class Writer {
public:
  std::vector<uint8_t> bytes;
  void u8(uint8_t v) { bytes.push_back(v); }
  void u16(uint16_t v) { put(&v, 2); }
  void u32(uint32_t v) { put(&v, 4); }
  void u64(uint64_t v) { put(&v, 8); }
  void raw(const void *p, size_t n) { put(p, n); }
  void words(const uint32_t *w, size_t n) { put(w, 4 * n); }
  // Patch a u32 written earlier (count fields filled in after the records).
  void patch_u32(size_t at, uint32_t v) { std::memcpy(bytes.data() + at, &v, 4); }

private:
  void put(const void *p, size_t n) {
    const size_t at = bytes.size();
    bytes.resize(at + n);
    if (n) {
      std::memcpy(bytes.data() + at, p, n);
    }
  }
};

// Stores into a buffer sized beforehand (the request encoder).
struct Put {
  uint8_t *p;
  void u8(uint8_t v) { *p++ = v; }
  void u16(uint16_t v) { raw(&v, 2); }
  void u32(uint32_t v) { raw(&v, 4); }
  void u64(uint64_t v) { raw(&v, 8); }
  void raw(const void *src, size_t n) {
    if (n) {
      std::memcpy(p, src, n);
    }
    p += n;
  }
};

class Reader {
public:
  Reader(const uint8_t *p, size_t n) : p_(p), n_(n) {}
  bool ok() const { return ok_; }
  size_t pos() const { return pos_; }
  size_t left() const { return n_ - pos_; }
  uint8_t u8() { return static_cast<uint8_t>(get(1)); }
  uint16_t u16() { return static_cast<uint16_t>(get(2)); }
  uint32_t u32() { return static_cast<uint32_t>(get(4)); }
  uint64_t u64() { return get(8); }
  bool raw(void *out, size_t n) {
    if (!take(n)) {
      return false;
    }
    if (n) {
      std::memcpy(out, p_ + pos_ - n, n);
    }
    return true;
  }
  bool words(std::vector<uint32_t> &out, size_t n) {
    if (n > left() / 4) {
      ok_ = false;
      return false;
    }
    out.resize(n);
    return raw(out.data(), 4 * n);
  }

private:
  bool take(size_t n) {
    if (!ok_ || n > n_ - pos_) {
      ok_ = false;
      return false;
    }
    pos_ += n;
    return true;
  }
  uint64_t get(int n) {
    uint64_t v = 0;
    raw(&v, static_cast<size_t>(n));
    return v;
  }
  const uint8_t *p_;
  size_t n_;
  size_t pos_ = 0;
  bool ok_ = true;
};

inline uint64_t fnv1a64(const char *const *names, size_t n) {
  uint64_t h = 0xcbf29ce484222325ull;
  for (size_t i = 0; i < n; ++i) {
    for (const char *c = names[i];; ++c) {
      h = (h ^ static_cast<uint8_t>(*c)) * 0x100000001b3ull;
      if (*c == 0) {
        break;
      }
    }
  }
  return h;
}

// ---------------------------------------------------------------------------------------------
// Level B (wire version 4)

// Write kinds (RjIsaFfi.Slice.k*).
enum Kind : uint8_t {
  kNone = 0,
  kSgpr = 1,
  kVgpr = 2,
  kAccVgpr = 3,
  kExec = 4,
  kVcc = 5,
  kScc = 6,
  kM0 = 7,
  kFlatScratch = 8,
  kTtmp = 9,
  kPc = 10,
  kConst = 11,
  kMode = 12,
  kTrapsts = 13,
  kStatus = 14,
};

inline bool is_vector(uint8_t k) { return k == kVgpr || k == kAccVgpr; }

enum Status : uint8_t { kServed = 0, kNotCovered = 1, kModelGap = 2, kRejected = 3 };

constexpr uint16_t kRequestHeaderBytes = 256;
constexpr uint16_t kReplyHeaderBytes = 40;
// Reply flag bit 0 (byte 14): the model gap is a batch miss, a read of a register outside the
// request's batch (RjIsaFfi.Slice.replyBatchMiss).
constexpr uint8_t kReplyBatchMiss = 1;
// Most registers of each class in a request's batch; bound on unified VGPR keys (v[n] is n,
// a[n] is 256 + n).
constexpr uint32_t kMaxBatchRegs = 512;
constexpr uint32_t kVgprKeyBound = 512;
// Wire version 5 (cdna5): a vector key is the physical VGPR, four VGPR-MSB banks of 256.
constexpr uint32_t kVgprKeyBound5 = 1024;
constexpr uint16_t kAccKeyBase = 256;
constexpr uint32_t kMaxWrites = 64;
constexpr uint32_t kMaxWidth = 32;
constexpr uint32_t kMaxAllowances = 8192;
constexpr uint32_t kMaxEvents = 64;
constexpr uint32_t kMaxEventWords = 64;
constexpr uint32_t kMaxMemRecords = 4;
// Highest amdgpu::InstructionExecutionError value a reply may carry (GwsFailure,
// vm/amdgpu/wavefront.h:80-91 at e74d2436).
constexpr uint8_t kMaxExecError = 9;

// Allowance descriptor kinds and element formats (RjIsaFfi.Exec.formatCode, the constructor
// order of RjArith.ElemFormat).
constexpr uint8_t kAllowNanElems = 1;
enum Format : uint8_t {
  kF16 = 0,
  kBf16 = 1,
  kF32 = 2,
  kF64 = 3,
  kFp8E4M3 = 4,
  kBf8E5M2 = 5,
  kFp8E4M3Fnuz = 6,
  kBf8E5M2Fnuz = 7,
  kFp6 = 8,
  kFp4 = 9,
  kInt = 10,
};
constexpr uint32_t kMaxAllowWords = 8;
constexpr uint32_t kMaxAllowElems = 64;

// Memory request records (docs/ffi.md, "Memory requests"; reserved in wire version 2, filled in
// Phase 3). Kinds are the O1 memory oracle's request tags; the payload is the request's `exact`
// fields (RjIsaTest/O1/MemCompare.lean, docs/memory_oracle.md) as (field, encoding, bytes)
// entries in schema order. Schema 1 is the field lists below (tools/ffi/check_mem_schema.py checks
// them against MemCompare.lean).
enum MemKind : uint16_t { kMemGlobal = 1, kMemLocal = 2, kMemScalar = 3 };
constexpr uint16_t kMemSchema = 1;
enum MemEnc : uint8_t {
  kEncU64 = 1,     // hex64, nat: 8 bytes
  kEncI64 = 2,     // int: 8 bytes, two's complement
  kEncU32 = 3,     // hex32: 4 bytes
  kEncBool = 4,    // 1 byte, 0 or 1
  kEncAtomicOp = 5, // 1 byte, the AtomicOp index (atomic_op.h order, < kAtomicOps)
  kEncOptU64 = 6,  // 0 bytes (null) or 8
  kEncOptU32 = 7,  // 0 bytes (null) or 4
  kEncLanes64 = 8, // 64 lanes x 8 bytes, lane 0 first
  kEncLanes32 = 9, // 64 lanes x 4 bytes
  kEncLanes8 = 10, // 64 lanes x 1 byte
  kEncWords16 = 11, // 16 x 4 bytes
  kEncBytes = 12,  // any number of bytes
  kEncU64List = 13, // n x 8 bytes
  kEncStrList = 14, // NUL-terminated UTF-8 strings, concatenated
  kEncObject = 15, // members in order (hex64/nat 8, hex32 4, bool 1, lists u32 count + items);
                   // 0 bytes is null for a nullable object
};
constexpr uint32_t kAtomicOps = 30;
constexpr uint32_t kMaxMemFieldBytes = 1u << 16;

struct MemFieldInfo {
  const char *key;
  uint8_t enc;
  bool exact;         // rule `exact`; `pipeline` fields may not appear in a record
  bool nullable;      // objects: 0 bytes is null
  uint16_t obj_bytes; // objects: fixed size, 0 when variable
};

// RjIsaTest.O1.Mem.vectorFields (VectorMemState, kinds kMemGlobal and kMemLocal).
inline constexpr MemFieldInfo kVectorMemFields[89] = {
    {"lane_mask", kEncU64, true, false, 0},
    {"block_dword_mask", kEncU32, true, false, 0},
    {"is_block_transfer", kEncBool, true, false, 0},
    {"exec_mask", kEncU64, true, false, 0},
    {"wf_size", kEncU64, true, false, 0},
    {"dst_reg_base", kEncU64, true, false, 0},
    {"elem_size", kEncU64, true, false, 0},
    {"num_elems", kEncU64, true, false, 0},
    {"is_load", kEncBool, true, false, 0},
    {"mtype", kEncU64, true, false, 0},
    {"wait_counter_type", kEncU64, true, false, 0},
    {"routed_issue_info", kEncObject, false, true, 0},
    {"flat_local_lane_mask", kEncU64, true, false, 0},
    {"flat_dds_lane_mask", kEncU64, true, false, 0},
    {"flat_local_oob_lane_mask", kEncU64, true, false, 0},
    {"ds_oob_lane_mask", kEncU64, true, false, 0},
    {"ds2_oob_lane_mask", kEncU64, true, false, 0},
    {"flat_memory_violation", kEncBool, true, false, 0},
    {"flat_aperture_offset", kEncI64, true, false, 0},
    {"flat_local_allocation_end", kEncOptU64, true, false, 0},
    {"lds_allocation", kEncObject, true, true, 12},
    {"gds", kEncBool, true, false, 0},
    {"gds_addresses_normalized", kEncBool, true, false, 0},
    {"ds_memviol", kEncBool, true, false, 0},
    {"gds_register", kEncObject, true, true, 38},
    {"buffer_missing_lanes", kEncU64, false, false, 0},
    {"buffer_residency_checked", kEncBool, false, false, 0},
    {"buffer_tfe", kEncBool, true, false, 0},
    {"non_temporal", kEncBool, true, false, 0},
    {"request_force_l1_bypass", kEncBool, true, false, 0},
    {"sign_extend", kEncBool, true, false, 0},
    {"buffer_format", kEncU32, true, false, 0},
    {"decoded_buffer_format", kEncObject, true, false, 0},
    {"buffer_format_encoding", kEncU64, true, false, 0},
    {"buffer_selectors", kEncU32, true, false, 0},
    {"buffer_components", kEncU64, true, false, 0},
    {"buffer_d16", kEncBool, true, false, 0},
    {"check_texel_residency", kEncBool, true, false, 0},
    {"image_store_component_mask", kEncU32, true, false, 0},
    {"image_srgb", kEncBool, true, false, 0},
    {"image_bc_format", kEncBool, true, false, 0},
    {"image_sampling", kEncBool, true, false, 0},
    {"scratch_swizzle", kEncBool, true, false, 0},
    {"requires_scratch_backing", kEncBool, true, false, 0},
    {"scratch_lane_mask", kEncU64, true, false, 0},
    {"scratch_addr_stride", kEncU64, true, false, 0},
    {"scratch_swizzle_unit", kEncU64, true, false, 0},
    {"scratch_addr_base_offset", kEncU64, true, false, 0},
    {"d16_hi", kEncBool, true, false, 0},
    {"d16_lo", kEncBool, true, false, 0},
    {"atomic_op", kEncAtomicOp, true, false, 0},
    {"packed_denorm_mode", kEncU64, true, false, 0},
    {"atomic_denorm_mode", kEncU64, true, false, 0},
    {"atomic_lds_denorm_mode", kEncU64, true, false, 0},
    {"atomic_legacy_minmax", kEncBool, true, false, 0},
    {"atomic_minmax_snan_wins", kEncBool, true, false, 0},
    {"atomic_source_nan_first", kEncBool, true, false, 0},
    {"lds_dword_extend", kEncBool, true, false, 0},
    {"lds_dst", kEncBool, true, false, 0},
    {"lds_base", kEncU32, true, false, 0},
    {"lds_src", kEncBool, true, false, 0},
    {"lds_per_lane_addr", kEncBool, true, false, 0},
    {"cluster_multicast", kEncBool, true, false, 0},
    {"cluster_mcast_mask", kEncU32, true, false, 0},
    {"issue_pc", kEncU64, false, false, 0},
    {"wg_id", kEncU64, true, false, 0},
    {"wf_id", kEncU64, true, false, 0},
    {"transpose", kEncU64, true, false, 0},
    {"lds_stack_inputs", kEncU64, true, false, 0},
    {"lds_stack_size", kEncU64, true, false, 0},
    {"lds_stack_flags", kEncU64, true, false, 0},
    {"gds_m0", kEncOptU32, true, false, 0},
    {"ordered_count", kEncObject, true, true, 18},
    {"ds_src2", kEncBool, true, false, 0},
    {"ds2_active", kEncBool, true, false, 0},
    {"ds2_dst_reg_base", kEncU64, true, false, 0},
    {"address_range_violation_lanes", kEncU64, true, false, 0},
    {"per_lane_addr", kEncLanes64, true, false, 0},
    {"image_bc_texels", kEncLanes8, true, false, 0},
    {"per_lane_lds_addr", kEncLanes32, true, false, 0},
    {"per_lane_lds_src_bytes", kEncLanes8, true, false, 0},
    {"ds2_per_lane_addr", kEncLanes64, true, false, 0},
    {"element_lane_masks", kEncU64List, true, false, 0},
    {"aux_state", kEncStrList, true, false, 0},
    {"response_data", kEncBytes, false, false, 0},
    {"store_data", kEncBytes, true, false, 0},
    {"ds2_store_data", kEncBytes, true, false, 0},
    {"ds2_response_data", kEncBytes, false, false, 0},
    {"translated", kEncObject, false, false, 10},
};

// RjIsaTest.O1.Mem.scalarFields (ScalarMemState, kind kMemScalar).
inline constexpr MemFieldInfo kScalarMemFields[16] = {
    {"addr", kEncU64, true, false, 0},
    {"request_force_l1_bypass", kEncBool, true, false, 0},
    {"translation_probe", kEncBool, true, false, 0},
    {"memviol", kEncBool, true, false, 0},
    {"dst_register", kEncObject, true, false, 24},
    {"num_dwords", kEncU64, true, false, 0},
    {"elem_size", kEncU64, true, false, 0},
    {"sign_extend", kEncBool, true, false, 0},
    {"is_load", kEncBool, true, false, 0},
    {"atomic_op", kEncAtomicOp, true, false, 0},
    {"mtype", kEncU64, true, false, 0},
    {"wait_counter_type", kEncU64, true, false, 0},
    {"load_dword_mask", kEncU32, true, false, 0},
    {"response_data", kEncWords16, false, false, 0},
    {"store_data", kEncWords16, true, false, 0},
    {"translated", kEncObject, false, false, 10},
};

inline const MemFieldInfo *mem_schema(uint16_t kind, uint32_t &count) {
  switch (kind) {
  case kMemGlobal:
  case kMemLocal:
    count = std::size(kVectorMemFields);
    return kVectorMemFields;
  case kMemScalar:
    count = std::size(kScalarMemFields);
    return kScalarMemFields;
  default:
    count = 0;
    return nullptr;
  }
}

// Whether `n` bytes `v` are a value of field `f` (fixed sizes, bool/atomic ranges, list framing).
inline bool mem_value_ok(const MemFieldInfo &f, const uint8_t *v, uint32_t n) {
  switch (f.enc) {
  case kEncU64:
  case kEncI64: return n == 8;
  case kEncU32: return n == 4;
  case kEncBool: return n == 1 && v[0] <= 1;
  case kEncAtomicOp: return n == 1 && v[0] < kAtomicOps;
  case kEncOptU64: return n == 0 || n == 8;
  case kEncOptU32: return n == 0 || n == 4;
  case kEncLanes64: return n == 64 * 8;
  case kEncLanes32: return n == 64 * 4;
  case kEncLanes8: return n == 64;
  case kEncWords16: return n == 16 * 4;
  case kEncBytes: return true;
  case kEncU64List: return n % 8 == 0;
  case kEncStrList: return n == 0 || v[n - 1] == 0;
  case kEncObject: return (f.nullable && n == 0) || f.obj_bytes == 0 || n == f.obj_bytes;
  default: return false;
  }
}

// Request header flag bits (since wire version 3): `trap_flags` and `cu_flags`.
constexpr uint8_t kTrapResumeExecEdited = 1u, kTrapSelfHalted = 2u, kTrapDebugHalted = 4u,
                  kTrapInterruptSent = 8u;
constexpr uint8_t kCuXccPresent = 1u, kCuMultiwaveWorkgroup = 2u, kCuTrapDebugEnabled = 4u;

struct RequestHeader {
  uint32_t target = RJISA_TARGET_GFX950;
  uint32_t class_id = 0;
  uint32_t flags = 0;
  uint8_t wave_size = 64;
  uint8_t nwords = 0;
  bool in_trap_handler = false;
  uint64_t exec = 0, vcc = 0, vgpr_write_mask = 0, arithmetic_flags = 0, pc = 0, flat_scratch = 0;
  uint32_t m0 = 0, status = 0, mode = 0, trapsts = 0;
  uint16_t num_sgprs = 0, num_vgprs = 0, accum_offset = 0;
  uint16_t sgprs_per_wf = 0; // the CU's SGPR block (required: a request with 0 is rejected)
  uint64_t shared_aperture_base = 0, shared_aperture_limit = 0;
  uint64_t private_aperture_base = 0, private_aperture_limit = 0;
  uint64_t code_load_bias = 0;
  uint32_t lds_base = 0, lds_size = 0, process_id = 0, wg_id = 0, wave_slot = 0;
  // Wire version 5: the wave's scratch lane size (`scratch_lane_size`, the private FLAT
  // translation). Reserved (0) in versions 3 and 4.
  uint32_t scratch_lane_size = 0;
  // Wire version 3: the run state (WfState), the wait counters (vmcnt, lgkmcnt, expcnt, vscnt,
  // dscnt, kmcnt, tensorcnt, asynccnt, samplecnt, bvhcnt), the trap fields, the register block
  // bases and the CU view (topology, trap handler, multiwave flag, the clocks at the call).
  uint8_t run = 1, trap_flags = 0, cu_flags = 0;
  uint8_t wait[10] = {};
  uint32_t trap_saved_status = 0, sgpr_base = 0, vgpr_base = 0;
  uint32_t shader_engine_id = 0, shader_array_cu_id = 0, cus_per_shader_array = 0;
  uint32_t shader_engine_cu_count = 0, xcc_id = 0;
  uint64_t trap_saved_exec = 0, tba = 0, tma = 0, shader_cycles = 0, realtime = 0;
};

// The scalar key of SGPR i (2 i) and of TTMP i (2 i + 1) in a batch.
constexpr uint16_t sgpr_key(uint32_t i) { return static_cast<uint16_t>(2 * i); }
constexpr uint16_t ttmp_key(uint32_t i) { return static_cast<uint16_t>(2 * i + 1); }

// A request's register batch (wire version 4): the registers the instruction names, each once.
// Vector registers by unified key with `lanes` words each (register-major), scalar words by
// scalar key. The adapter fills it from the operand map; Lean reads its registers from it and
// reports a read of any other register as a batch miss.
struct Batch {
  uint32_t lanes = 64;
  std::vector<uint16_t> vkeys;
  std::vector<uint32_t> vdata;
  std::vector<uint16_t> skeys;
  std::vector<uint32_t> sdata;

  void clear(uint32_t wave_size) {
    lanes = wave_size;
    vkeys.clear();
    vdata.clear();
    skeys.clear();
    sdata.clear();
  }
  bool has_vector(uint16_t key) const {
    return std::find(vkeys.begin(), vkeys.end(), key) != vkeys.end();
  }
  bool has_scalar(uint16_t key) const {
    return std::find(skeys.begin(), skeys.end(), key) != skeys.end();
  }
  // The lanes of a new vector register to fill in, or nullptr when the batch holds the key, the
  // key is at or above `bound` (kVgprKeyBound5 for wire version 5) or the batch is full. Valid
  // until the next add.
  uint32_t *add_vector(uint16_t key, uint32_t bound = kVgprKeyBound) {
    if (key >= bound || vkeys.size() >= kMaxBatchRegs || has_vector(key)) {
      return nullptr;
    }
    vkeys.push_back(key);
    vdata.resize(vdata.size() + lanes);
    return vdata.data() + vdata.size() - lanes;
  }
  void add_scalar(uint16_t key, uint32_t value) {
    if (skeys.size() < kMaxBatchRegs && !has_scalar(key)) {
      skeys.push_back(key);
      sdata.push_back(value);
    }
  }
};

// Bytes of a request with batch `b`.
inline size_t request_bytes(const Batch &b) {
  const size_t nv = b.vkeys.size(), ns = b.skeys.size();
  return kRequestHeaderBytes + 2 * (nv + nv % 2) + 2 * (ns + ns % 2) +
         4 * (b.vdata.size() + b.sdata.size());
}

// Encode a request into `out` (resized to the request): the header, the batch keys (u16, each
// list padded to 4 bytes), the vector lanes, the scalar words.
inline void encode_request_into(std::vector<uint8_t> &out, const RequestHeader &h, const Batch &b,
                                uint16_t version = RJISA_EXEC_WIRE_VERSION) {
  out.resize(request_bytes(b));
  Put w{out.data()};
  w.u32(RJISA_SLICE_MAGIC);
  w.u16(version);
  w.u16(kRequestHeaderBytes);
  w.u32(h.target);
  w.u32(h.class_id);
  w.u32(h.flags);
  w.u8(h.wave_size);
  w.u8(0);
  w.u8(h.nwords);
  w.u8(h.in_trap_handler ? 1 : 0);
  w.u64(h.exec);
  w.u64(h.vcc);
  w.u64(h.vgpr_write_mask);
  w.u64(h.arithmetic_flags);
  w.u64(h.pc);
  w.u64(h.flat_scratch);
  w.u32(h.m0);
  w.u32(h.status);
  w.u32(h.mode);
  w.u32(h.trapsts);
  w.u16(h.num_sgprs);
  w.u16(h.num_vgprs);
  w.u16(h.accum_offset);
  w.u16(h.sgprs_per_wf);
  w.u64(h.shared_aperture_base);
  w.u64(h.shared_aperture_limit);
  w.u64(h.private_aperture_base);
  w.u64(h.private_aperture_limit);
  w.u64(h.code_load_bias);
  w.u32(h.lds_base);
  w.u32(h.lds_size);
  w.u32(h.process_id);
  w.u32(h.wg_id);
  w.u32(h.wave_slot);
  w.u32(h.scratch_lane_size);
  w.u8(h.run);
  w.u8(h.trap_flags);
  w.u8(h.cu_flags);
  w.u8(0);
  for (const uint8_t c : h.wait) {
    w.u8(c);
  }
  w.u16(0);
  w.u32(h.trap_saved_status);
  w.u32(h.sgpr_base);
  w.u32(h.vgpr_base);
  w.u32(h.shader_engine_id);
  w.u32(h.shader_array_cu_id);
  w.u32(h.cus_per_shader_array);
  w.u32(h.shader_engine_cu_count);
  w.u32(h.xcc_id);
  w.u64(h.trap_saved_exec);
  w.u64(h.tba);
  w.u64(h.tma);
  w.u64(h.shader_cycles);
  w.u64(h.realtime);
  const size_t nv = b.vkeys.size(), ns = b.skeys.size();
  w.u16(static_cast<uint16_t>(nv));
  w.u16(static_cast<uint16_t>(ns));
  w.u32(0);
  w.raw(b.vkeys.data(), 2 * nv);
  if (nv % 2) {
    w.u16(0);
  }
  w.raw(b.skeys.data(), 2 * ns);
  if (ns % 2) {
    w.u16(0);
  }
  w.raw(b.vdata.data(), 4 * b.vdata.size());
  w.raw(b.sdata.data(), 4 * b.sdata.size());
}

inline std::vector<uint8_t> encode_request(const RequestHeader &h, const Batch &b,
                                           uint16_t version = RJISA_EXEC_WIRE_VERSION) {
  std::vector<uint8_t> out;
  encode_request_into(out, h, b, version);
  return out;
}

// A decoded operand with the values of the registers it names (the tests' request builder; the
// adapter fills a Batch directly).
struct OperandRecord {
  uint8_t dir = 0, position = 0, kind = kNone, width = 0;
  uint16_t size_bits = 0, index = 0;
  uint32_t encoding_value = 0, physical = 0xffffffffu, flags = 0;
  std::vector<uint32_t> values;
};

constexpr uint32_t kOperandReads = 1u, kOperandWritable = 2u, kOperandResolved = 4u;

// The batch of a list of operand records: the registers of every resolved SGPR, TTMP, VGPR and
// AccVGPR record, each once (the first record's value); vector keys below `vbound`.
inline Batch batch_of(const RequestHeader &h, const std::vector<OperandRecord> &ops,
                      uint32_t vbound = kVgprKeyBound) {
  Batch b;
  b.clear(h.wave_size);
  for (const auto &o : ops) {
    if (!(o.flags & kOperandResolved)) {
      continue;
    }
    for (uint32_t k = 0; k < o.width; ++k) {
      switch (o.kind) {
      case kSgpr: b.add_scalar(sgpr_key(o.index + k), o.values[k]); break;
      case kTtmp: b.add_scalar(ttmp_key(o.index + k), o.values[k]); break;
      case kVgpr:
      case kAccVgpr:
        if (uint32_t *lanes = b.add_vector(
                static_cast<uint16_t>((o.kind == kAccVgpr ? kAccKeyBase : 0u) + o.index + k),
                vbound)) {
          std::memcpy(lanes, o.values.data() + size_t{k} * h.wave_size, 4 * size_t{h.wave_size});
        }
        break;
      default: break;
      }
    }
  }
  return b;
}

inline std::vector<uint8_t> encode_request(const RequestHeader &h,
                                           const std::vector<OperandRecord> &ops,
                                           uint16_t version = RJISA_EXEC_WIRE_VERSION) {
  return encode_request(
      h, batch_of(h, ops, version == RJISA_EXEC_WIRE_VERSION_CDNA5 ? kVgprKeyBound5 : kVgprKeyBound),
      version);
}

// The literal argument of rjisa_ffi_exec_cdna4 for an encoding of a class with `base_words`
// encoding words before any literal or extension word (cdna4_adapter_table.inc): base-1
// encodings with two words carry a literal unless the second word is an SDWA or DPP word (VOP1,
// VOP2, VOPC with src0 249 or 250, `vop_e32`), which a class with an implied literal never has.
inline uint64_t cdna4_literal(uint8_t base_words, bool implied_literal, bool vop_e32,
                              const uint32_t *w, uint32_t nwords) {
  if (base_words != 1 || nwords != 2) {
    return 0;
  }
  if (!implied_literal && vop_e32 && ((w[0] & 0x1ff) == 249 || (w[0] & 0x1ff) == 250)) {
    return 0;
  }
  return RJISA_LITERAL_PRESENT | w[1];
}

struct Write {
  uint8_t kind = kNone;
  uint16_t index = 0, width = 0;
  uint64_t lane_mask = 0;
  std::vector<uint32_t> values;
};

// The NaN allowance of one written word (descriptor kind 1): word `pos` of a group of
// `reps.size()` words (word 0 lowest) holding whole elements of `format`; bit e of `free` lets
// element e be any NaN of the format when the representative's element is a NaN.
struct Allowance {
  uint8_t kind = kNone;
  uint16_t index = 0;
  uint8_t lane = 0;
  uint8_t format = kInt;
  uint8_t pos = 0;
  uint64_t free = 0;
  std::vector<uint32_t> reps;
};

struct Event {
  uint16_t kind = 0;
  std::vector<uint32_t> payload;
};

// Event kinds (RjIsa.Exec.Event.wireKind; docs/control.md, "Wire encoding").
enum EventKind : uint16_t {
  kEvEnd = 1,                 // [reason]: Wavefront::EndReason
  kEvWaitFor = 2,             // 10 thresholds (WaitTarget order)
  kEvSleepCycles = 3,         // [cycles]
  kEvFunctionalYield = 4,     //
  kEvSetState = 5,            // [WfState]
  kEvWakeWorkgroup = 6,       //
  kEvSendmsg = 7,             // [message, m0]
  kEvTrapInterruptSent = 8,   // [0|1]
  kEvSelfHalted = 9,          // [0|1]
  kEvDebugHalted = 10,        // [0|1]
  kEvDebugSingleStep = 11,    // [0|1]
  kEvInTrapHandler = 12,      // [0|1]
  kEvNotifyTrapComplete = 13, //
  kEvIcacheInvalidate = 14,   //
  kEvScalarInvalidate = 15,   //
  kEvScalarWriteback = 16,    // [process id]
  kEvScalarDiscard = 17,      // [addr lo, addr hi, lines, process id]
  kEvVectorInvalidate = 18,   //
  kEvL2Flush = 19,            // [process id]
  kEvL2InvalidateBuffer = 20, // [sc0: 0|1]
  kEvUndefinedBehavior = 21,  // [byte length, UTF-8 bytes four per word]
  kEvShaderCycles = 22,       //
  kEvRealtimeClock = 23,      //
  kEvKinds = 24
};
// Wire version 5 only: arm the setreg VGPR-MSB hazard latch
// (`Wavefront::arm_setreg_vgpr_msb_hazard`), no payload. A version 4 reply never carries it.
constexpr uint16_t kEvSetregVgprMsbHazard = 24;
constexpr uint32_t kMaxEventReasonBytes = 252;

inline const char *event_name(uint16_t k) {
  if (k == kEvSetregVgprMsbHazard) {
    return "setreg_vgpr_msb_hazard";
  }
  static const char *const names[kEvKinds] = {"?",
                                              "end",
                                              "wait_for",
                                              "sleep_cycles",
                                              "functional_yield",
                                              "set_state",
                                              "wake_workgroup",
                                              "sendmsg",
                                              "trap_interrupt_sent",
                                              "self_halted",
                                              "debug_halted",
                                              "debug_single_step",
                                              "in_trap_handler",
                                              "notify_trap_complete",
                                              "icache_invalidate",
                                              "scalar_invalidate",
                                              "scalar_writeback",
                                              "scalar_discard",
                                              "vector_invalidate",
                                              "l2_flush",
                                              "l2_invalidate_buffer",
                                              "undefined_behavior",
                                              "shader_cycles",
                                              "realtime_clock"};
  return k < kEvKinds ? names[k] : "?";
}

// The diagnostic text of an undefinedBehavior event (checked by check_event).
inline std::string event_reason(const Event &e) {
  std::string out;
  const uint32_t n = e.payload.empty() ? 0 : e.payload[0];
  for (uint32_t i = 0; i < n && 1 + i / 4 < e.payload.size(); ++i) {
    out += static_cast<char>(e.payload[1 + i / 4] >> (8 * (i % 4)));
  }
  return out;
}

// Check an event record's kind and payload: the word count of its kind and every value in the
// range of the rocjitsu call it maps to. `kEvSetregVgprMsbHazard` exists in version 5 only.
inline bool check_event(const Event &e, std::string &why,
                        uint16_t version = RJISA_EXEC_WIRE_VERSION) {
  const auto &p = e.payload;
  auto words = [&](size_t n) {
    if (p.size() != n) {
      why = std::string("event ") + event_name(e.kind) + " with " + std::to_string(p.size()) +
            " words, expected " + std::to_string(n);
      return false;
    }
    return true;
  };
  auto at_most = [&](size_t i, uint32_t max) {
    if (p[i] > max) {
      why = std::string("event ") + event_name(e.kind) + " word " + std::to_string(i) + " is " +
            std::to_string(p[i]);
      return false;
    }
    return true;
  };
  switch (e.kind) {
  case kEvFunctionalYield:
  case kEvWakeWorkgroup:
  case kEvNotifyTrapComplete:
  case kEvIcacheInvalidate:
  case kEvScalarInvalidate:
  case kEvVectorInvalidate:
  case kEvShaderCycles:
  case kEvRealtimeClock:
    return words(0);
  case kEvSetregVgprMsbHazard:
    if (version != RJISA_EXEC_WIRE_VERSION_CDNA5) {
      why = "event kind " + std::to_string(e.kind);
      return false;
    }
    return words(0);
  case kEvEnd:
    return words(1) && at_most(0, 3);
  case kEvWaitFor:
    if (!words(10)) {
      return false;
    }
    for (size_t i = 0; i < 10; ++i) {
      if (!at_most(i, 255)) {
        return false;
      }
    }
    return true;
  case kEvSleepCycles:
  case kEvScalarWriteback:
  case kEvL2Flush:
    return words(1);
  case kEvSetState:
    return words(1) && at_most(0, 9);
  case kEvSendmsg:
    return words(2);
  case kEvTrapInterruptSent:
  case kEvSelfHalted:
  case kEvDebugHalted:
  case kEvDebugSingleStep:
  case kEvInTrapHandler:
  case kEvL2InvalidateBuffer:
    return words(1) && at_most(0, 1);
  case kEvScalarDiscard:
    return words(4);
  case kEvUndefinedBehavior:
    if (p.empty() || p[0] > kMaxEventReasonBytes) {
      why = "undefined_behavior event without a reason of at most 252 bytes";
      return false;
    }
    if (!words(1 + (size_t{p[0]} + 3) / 4)) {
      return false;
    }
    if (p[0] % 4 != 0 && (p.back() >> (8 * (p[0] % 4))) != 0) {
      why = "undefined_behavior event padding";
      return false;
    }
    return true;
  default:
    why = "event kind " + std::to_string(e.kind);
    return false;
  }
}

struct MemField {
  uint16_t field = 0;
  uint8_t enc = 0;
  std::vector<uint8_t> value;
};

struct MemRecord {
  uint16_t kind = 0, schema = 0;
  std::vector<MemField> fields; // increasing field indices, `exact` fields only
};

struct Reply {
  uint8_t status = kRejected;
  uint8_t exec_error = 0;
  bool batch_miss = false; // a model gap from a read outside the request's batch
  uint32_t causes = 0;
  std::vector<Write> writes;
  std::vector<Allowance> allowances;
  std::vector<Event> events;
  std::vector<MemRecord> mem;
  std::string detail;
};

inline bool writable_kind(uint8_t k) {
  switch (k) {
  case kSgpr: case kVgpr: case kAccVgpr: case kExec: case kVcc: case kScc: case kM0:
  case kFlatScratch: case kTtmp: case kPc: case kMode: case kTrapsts: case kStatus:
    return true;
  default:
    return false;
  }
}

// Element width in bits (RjArith.ElemFormat.width); 0 for an unknown code.
inline uint32_t format_width(uint8_t f) {
  switch (f) {
  case kF16: case kBf16: return 16;
  case kF32: case kInt: return 32;
  case kF64: return 64;
  case kFp8E4M3: case kBf8E5M2: case kFp8E4M3Fnuz: case kBf8E5M2Fnuz: return 8;
  case kFp6: return 6;
  case kFp4: return 4;
  default: return 0;
  }
}

// RjArith.ElemFormat.isNaN of an element (its low `format_width` bits).
inline bool format_is_nan(uint8_t f, uint64_t x) {
  switch (f) {
  case kF16: return (x & 0x7c00) == 0x7c00 && (x & 0x03ff) != 0;
  case kBf16: return (x & 0x7f80) == 0x7f80 && (x & 0x007f) != 0;
  case kF32: return (x & 0x7f800000u) == 0x7f800000u && (x & 0x007fffffu) != 0;
  case kF64:
    return (x & 0x7ff0000000000000ull) == 0x7ff0000000000000ull &&
           (x & 0x000fffffffffffffull) != 0;
  case kFp8E4M3: return (x & 0x7f) == 0x7f;
  case kBf8E5M2: return (x & 0x7c) == 0x7c && (x & 0x03) != 0;
  case kFp8E4M3Fnuz: case kBf8E5M2Fnuz: return (x & 0xff) == 0x80;
  default: return false;
  }
}

// Bits [at, at + n) (n <= 64) of a group of words, word 0 lowest.
inline uint64_t group_bits(const std::vector<uint32_t> &g, uint32_t at, uint32_t n) {
  uint64_t v = 0;
  for (uint32_t i = 0; i < n; ++i) {
    const uint32_t b = at + i;
    if (b / 32 < g.size() && (g[b / 32] >> (b % 32) & 1)) {
      v |= uint64_t{1} << i;
    }
  }
  return v;
}

// Whole elements of an allowance group.
inline uint32_t allowance_elems(const Allowance &a) {
  const uint32_t w = format_width(a.format);
  return w ? static_cast<uint32_t>(32 * a.reps.size() / w) : 0;
}

// Compare the observed group as whole elements (RjIsa.Exec.NanSet.groupOk).
inline bool allowed(const Allowance &a, const std::vector<uint32_t> &out) {
  if (out.size() != a.reps.size()) {
    return false;
  }
  const uint32_t w = format_width(a.format), count = allowance_elems(a);
  for (uint32_t e = 0; e < count; ++e) {
    const uint64_t r = group_bits(a.reps, e * w, w), o = group_bits(out, e * w, w);
    if (o != r && !((a.free >> e & 1) && format_is_nan(a.format, r) && format_is_nan(a.format, o))) {
      return false;
    }
  }
  const uint32_t total = 32 * static_cast<uint32_t>(a.reps.size());
  for (uint32_t b = count * w; b < total; b += 32) {
    const uint32_t n = std::min<uint32_t>(32, total - b);
    if (group_bits(a.reps, b, n) != group_bits(out, b, n)) {
      return false;
    }
  }
  return true;
}

// Whether a reply write covers word (kind, index, lane).
inline bool writes_word(const Reply &r, uint8_t kind, uint32_t index, uint32_t lane) {
  for (const auto &w : r.writes) {
    if (w.kind == kind && index >= w.index && index < uint32_t{w.index} + w.width &&
        (!is_vector(kind) || (w.lane_mask >> lane & 1))) {
      return true;
    }
  }
  return false;
}

// Read all written words of this output from the same lane of the native snapshot.
template <class Bank>
inline bool allowed_in_bank(const Reply &r, const Allowance &a, const Bank &bank, size_t stride) {
  if (a.index < a.pos) {
    return false;
  }
  auto out = a.reps;
  for (size_t pos = 0; pos < out.size(); ++pos) {
    const uint32_t index = a.index - a.pos + pos;
    if (writes_word(r, a.kind, index, a.lane)) {
      const size_t i = index * stride + a.lane;
      if (i >= std::size(bank)) {
        return false;
      }
      out[pos] = bank[i];
    }
  }
  return allowed(a, out);
}

// The wire version of a Level B reply (bytes 4-5 after the magic), or 0 when `p` is not one.
inline uint16_t reply_version(const uint8_t *p, size_t n) {
  Reader r(p, n);
  return r.u32() == RJISA_REPLY_MAGIC && r.ok() ? r.u16() : 0;
}

// Parse and validate a complete Level B reply of wire version `version` (the cdna5 backend's
// replies are version RJISA_EXEC_WIRE_VERSION_CDNA5, with version 4's layout). Fails (with a
// reason) on any malformed byte: the caller then rejects the reply as a whole and commits nothing.
// `out`'s vectors are reused.
inline bool parse_reply(const uint8_t *p, size_t n, uint32_t class_id, uint32_t wave_size,
                        Reply &out, std::string &why,
                        uint16_t version = RJISA_EXEC_WIRE_VERSION) {
  Reader r(p, n);
  auto fail = [&](const std::string &m) {
    why = m + " (reply byte " + std::to_string(r.pos()) + " of " + std::to_string(n) + ")";
    return false;
  };
  if (r.u32() != RJISA_REPLY_MAGIC || !r.ok()) {
    return fail("bad reply magic");
  }
  uint16_t ver = r.u16();
  if (ver != version) {
    return fail("reply wire version " + std::to_string(ver) + ", expected " +
                std::to_string(version));
  }
  if (r.u16() != kReplyHeaderBytes) {
    return fail("reply header size");
  }
  if (r.u32() != class_id) {
    return fail("reply names another class");
  }
  out.status = r.u8();
  out.exec_error = r.u8();
  const uint8_t flags = r.u8();
  const uint8_t reserved = r.u8();
  out.causes = r.u32();
  uint32_t nwrites = r.u32(), nallow = r.u32(), nevents = r.u32(), nmem = r.u32(),
           ndetail = r.u32();
  if (!r.ok()) {
    return fail("truncated reply header");
  }
  if (reserved != 0) {
    return fail("reserved reply header field is not 0");
  }
  if (out.status > kRejected) {
    return fail("reply status " + std::to_string(out.status));
  }
  if ((flags & ~kReplyBatchMiss) != 0 || (flags != 0 && out.status != kModelGap)) {
    return fail("reply flags " + std::to_string(flags) + " with status " +
                std::to_string(out.status));
  }
  out.batch_miss = flags & kReplyBatchMiss;
  if (out.exec_error > kMaxExecError) {
    return fail("reply execution error " + std::to_string(out.exec_error));
  }
  if (out.status != kServed &&
      (nwrites || nallow || nevents || nmem || out.exec_error || out.causes)) {
    return fail("a reply that is not served carries effects");
  }
  if (nwrites > kMaxWrites || nallow > kMaxAllowances || nevents > kMaxEvents ||
      nmem > kMaxMemRecords || ndetail > r.left()) {
    return fail("reply counts exceed the reply");
  }
  out.detail.resize(ndetail);
  r.raw(out.detail.data(), ndetail);
  const uint64_t lanes = wave_size >= 64 ? ~0ull : (1ull << wave_size) - 1;
  out.writes.resize(nwrites);
  for (uint32_t i = 0; i < nwrites; ++i) {
    Write &w = out.writes[i];
    w.kind = r.u8();
    r.u8();
    w.index = r.u16();
    w.width = r.u16();
    r.u16();
    w.lane_mask = r.u64();
    uint32_t nvalues = r.u32();
    r.u32();
    if (!r.ok()) {
      return fail("truncated write header");
    }
    if (!writable_kind(w.kind)) {
      return fail("write of kind " + std::to_string(w.kind));
    }
    if (w.width == 0 || w.width > kMaxWidth) {
      return fail("write width " + std::to_string(w.width));
    }
    const bool vec = is_vector(w.kind);
    if (vec ? (w.lane_mask & ~lanes) != 0 : w.lane_mask != 0) {
      return fail("write lane mask outside the wave");
    }
    if (nvalues != (vec ? uint32_t{w.width} * wave_size : w.width)) {
      return fail("write value count " + std::to_string(nvalues));
    }
    if (!r.words(w.values, nvalues)) {
      return fail("truncated write values");
    }
  }
  out.allowances.resize(nallow);
  for (uint32_t i = 0; i < nallow; ++i) {
    Allowance &a = out.allowances[i];
    a.kind = r.u8();
    const uint8_t desc = r.u8();
    a.index = r.u16();
    a.lane = r.u8();
    a.format = r.u8();
    const uint8_t nreps = r.u8();
    a.pos = r.u8();
    a.free = r.u64();
    if (!r.ok()) {
      return fail("truncated allowance");
    }
    if (desc != kAllowNanElems) {
      return fail("allowance descriptor kind " + std::to_string(desc));
    }
    if (a.kind != kSgpr && a.kind != kVgpr && a.kind != kAccVgpr && a.kind != kTtmp) {
      return fail("allowance of kind " + std::to_string(a.kind));
    }
    if (format_width(a.format) == 0) {
      return fail("allowance format " + std::to_string(a.format));
    }
    if (nreps == 0 || nreps > kMaxAllowWords || a.pos >= nreps) {
      return fail("allowance group of " + std::to_string(nreps) + " words at " +
                  std::to_string(a.pos));
    }
    if (!r.words(a.reps, nreps)) {
      return fail("truncated allowance words");
    }
    const uint32_t count = allowance_elems(a);
    if (count > kMaxAllowElems || (count < 64 && (a.free >> count) != 0)) {
      return fail("allowance frees elements past its " + std::to_string(count));
    }
    if (is_vector(a.kind) ? a.lane >= wave_size : a.lane != 0) {
      return fail("allowance lane " + std::to_string(a.lane));
    }
    if (!writes_word(out, a.kind, a.index, a.lane)) {
      return fail("allowance of a word the reply does not write");
    }
  }
  out.events.resize(nevents);
  for (uint32_t i = 0; i < nevents; ++i) {
    Event &e = out.events[i];
    e.kind = r.u16();
    const uint16_t pad = r.u16();
    const uint32_t nwords = r.u32();
    if (!r.ok()) {
      return fail("truncated event");
    }
    if (e.kind == 0 || pad != 0 || nwords > kMaxEventWords) {
      return fail("event kind " + std::to_string(e.kind) + " with " + std::to_string(nwords) +
                  " words");
    }
    if (!r.words(e.payload, nwords)) {
      return fail("truncated event payload");
    }
    std::string ev_why;
    if (!check_event(e, ev_why, version)) {
      return fail(ev_why);
    }
  }
  out.mem.clear();
  for (uint32_t i = 0; i < nmem; ++i) {
    MemRecord m;
    m.kind = r.u16();
    m.schema = r.u16();
    const uint32_t nbytes = r.u32();
    if (!r.ok()) {
      return fail("truncated memory request record");
    }
    uint32_t nschema = 0;
    const MemFieldInfo *schema = mem_schema(m.kind, nschema);
    if (!schema || m.schema != kMemSchema) {
      return fail("memory request record kind " + std::to_string(m.kind) + " schema " +
                  std::to_string(m.schema));
    }
    if (nbytes > r.left() || nbytes < 4 || nbytes % 4 != 0) {
      return fail("memory request record of " + std::to_string(nbytes) + " bytes");
    }
    const size_t end = r.pos() + nbytes;
    const uint32_t nfields = r.u32();
    if (nfields > nschema) {
      return fail("memory request record with " + std::to_string(nfields) + " fields");
    }
    int last = -1;
    for (uint32_t k = 0; k < nfields; ++k) {
      MemField f;
      f.field = r.u16();
      f.enc = r.u8();
      const uint8_t pad = r.u8();
      const uint32_t nvalue = r.u32();
      if (!r.ok() || r.pos() > end) {
        return fail("truncated memory request field");
      }
      if (f.field >= nschema || int{f.field} <= last || pad != 0) {
        return fail("memory request field " + std::to_string(f.field) + " out of order");
      }
      last = f.field;
      const MemFieldInfo &info = schema[f.field];
      if (!info.exact) {
        return fail(std::string("memory request field ") + info.key + " is a pipeline field");
      }
      if (f.enc != info.enc || nvalue > kMaxMemFieldBytes || nvalue > end - r.pos()) {
        return fail(std::string("memory request field ") + info.key + " encoding " +
                    std::to_string(f.enc) + " of " + std::to_string(nvalue) + " bytes");
      }
      f.value.resize(nvalue);
      if (nvalue) {
        r.raw(f.value.data(), nvalue);
      }
      if (!mem_value_ok(info, f.value.data(), nvalue)) {
        return fail(std::string("memory request field ") + info.key + " value of " +
                    std::to_string(nvalue) + " bytes");
      }
      for (uint32_t z = (4 - nvalue % 4) % 4; z > 0; --z) {
        if (r.pos() >= end || r.u8() != 0) {
          return fail(std::string("memory request field ") + info.key + " padding");
        }
      }
      m.fields.push_back(std::move(f));
    }
    if (!r.ok() || r.pos() != end) {
      return fail("memory request record size");
    }
    out.mem.push_back(std::move(m));
  }
  if (!r.ok()) {
    return fail("truncated reply");
  }
  if (r.left() != 0) {
    return fail(std::to_string(r.left()) + " trailing reply bytes");
  }
  return true;
}

// Limits of the issuing wave a served reply's writes must respect.
struct WaveLimits {
  uint32_t wave_size = 64;
  uint32_t num_sgprs = 0; // addressable SGPRs of the wave (the 16-rounded allocation)
  uint32_t num_vgprs = 0; // architectural VGPRs of the wave
  uint32_t num_agprs = 0; // AccVGPRs of the wave
};

// Check every write of a parsed reply against the wave before any is applied.
inline bool check_writes(const Reply &reply, const WaveLimits &l, std::string &why) {
  for (const auto &w : reply.writes) {
    const uint32_t end = uint32_t{w.index} + w.width;
    bool ok = true;
    switch (w.kind) {
    case kSgpr: ok = end <= l.num_sgprs; break;
    case kVgpr: ok = end <= l.num_vgprs; break;
    case kAccVgpr: ok = end <= l.num_agprs; break;
    case kTtmp: ok = end <= 16; break;
    case kExec: case kVcc: case kFlatScratch: case kPc: ok = end <= 2; break;
    case kScc: case kM0: case kMode: case kTrapsts: case kStatus:
      ok = w.index == 0 && w.width == 1;
      break;
    default: ok = false;
    }
    if (!ok) {
      why = "write kind " + std::to_string(w.kind) + " [" + std::to_string(w.index) + ", " +
            std::to_string(end) + ") is outside the wave";
      return false;
    }
  }
  return true;
}

// ---------------------------------------------------------------------------------------------
// Level A

enum ArithTag : uint8_t { kTagVgprs = 0, kTagWord = 1, kTagElems = 2, kTagNull = 3, kTagEmpty = 4 };
enum ArithOutTag : uint8_t { kOutVgprs = 0, kOutWord = 1, kOutElems = 2, kOutStatus = 3 };
enum ArithStatus : uint8_t {
  kArithOk = 0,
  kArithRjError = 1,
  kArithNotTranslated = 2,
  kArithBadFrame = 3,
  kArithNoMirror = 4,
  kArithRejected = 5,
};

struct ArithOutput {
  uint16_t operand = 0;
  uint8_t tag = 0;
  uint16_t regs = 0, lanes = 0, width = 0;
  uint64_t word = 0;
  std::vector<uint32_t> values;
};

struct ArithReply {
  uint8_t status = kArithRejected, code = 0;
  std::string detail;
  std::vector<ArithOutput> outputs;
};

inline bool parse_arith_reply(const uint8_t *p, size_t n, ArithReply &out, std::string &why) {
  Reader r(p, n);
  auto fail = [&](const std::string &m) {
    why = m + " (Level A reply byte " + std::to_string(r.pos()) + " of " + std::to_string(n) + ")";
    return false;
  };
  if (r.u32() != RJISA_ARITH_REPLY_MAGIC || !r.ok()) {
    return fail("bad Level A reply magic");
  }
  if (r.u16() != RJISA_ARITH_WIRE_VERSION) {
    return fail("Level A reply wire version");
  }
  out.status = r.u8();
  out.code = r.u8();
  uint32_t nouts = r.u32(), ndetail = r.u32();
  if (!r.ok() || out.status > kArithRejected || ndetail > r.left() || nouts > 64) {
    return fail("bad Level A reply header");
  }
  if (out.status != kArithOk && nouts) {
    return fail("a failed Level A reply carries outputs");
  }
  if ((out.status == kArithRjError) != (out.code != 0) || out.code > 3) {
    return fail("bad Level A error code");
  }
  out.detail.resize(ndetail);
  r.raw(out.detail.data(), ndetail);
  out.outputs.clear();
  for (uint32_t i = 0; i < nouts; ++i) {
    ArithOutput o;
    o.operand = r.u16();
    o.tag = r.u8();
    r.u8();
    switch (o.tag) {
    case kOutVgprs: {
      o.regs = r.u16();
      o.lanes = r.u16();
      if (!r.words(o.values, size_t{o.regs} * o.lanes)) {
        return fail("truncated VGPR output");
      }
      break;
    }
    case kOutWord:
      o.width = r.u16();
      r.u16();
      o.word = r.u64();
      if (o.width > 64 || (o.width < 64 && (o.word >> o.width) != 0)) {
        return fail("word output wider than its width");
      }
      break;
    case kOutElems: {
      uint32_t c = r.u32();
      if (!r.words(o.values, c)) {
        return fail("truncated element output");
      }
      break;
    }
    case kOutStatus:
      o.word = r.u32();
      o.width = 32;
      break;
    default:
      return fail("Level A output tag " + std::to_string(o.tag));
    }
    if (!r.ok()) {
      return fail("truncated Level A output");
    }
    out.outputs.push_back(std::move(o));
  }
  if (r.left() != 0) {
    return fail("trailing Level A reply bytes");
  }
  return true;
}

} // namespace rjisa::wire

#endif // RJISA_WIRE_HPP_
