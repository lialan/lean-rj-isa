// SPDX-License-Identifier: MIT
// C++ codec of the FFI wire formats (docs/ffi.md): Level A frames and replies, Level B requests
// and replies. Header-only and independent of rocjitsu, so the rocjitsu adapter, the Level A
// shims and the contract tests share one parser. Every parser validates the complete reply
// before returning it; callers apply effects only after a successful parse and check.
#ifndef RJISA_WIRE_HPP_
#define RJISA_WIRE_HPP_

#include "rjisa_ffi.h"

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>

namespace rjisa::wire {

// ---------------------------------------------------------------------------------------------
// Bytes

class Writer {
public:
  std::vector<uint8_t> bytes;
  void u8(uint8_t v) { bytes.push_back(v); }
  void u16(uint16_t v) { put(v, 2); }
  void u32(uint32_t v) { put(v, 4); }
  void u64(uint64_t v) { put(v, 8); }
  void raw(const void *p, size_t n) {
    const auto *b = static_cast<const uint8_t *>(p);
    bytes.insert(bytes.end(), b, b + n);
  }
  void words(const uint32_t *w, size_t n) {
    for (size_t i = 0; i < n; ++i) {
      u32(w[i]);
    }
  }
  // Patch a u32 written earlier (count fields filled in after the records).
  void patch_u32(size_t at, uint32_t v) {
    for (int i = 0; i < 4; ++i) {
      bytes[at + i] = static_cast<uint8_t>(v >> (8 * i));
    }
  }

private:
  void put(uint64_t v, int n) {
    for (int i = 0; i < n; ++i) {
      bytes.push_back(static_cast<uint8_t>(v >> (8 * i)));
    }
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
    std::memcpy(out, p_ + pos_ - n, n);
    return true;
  }
  bool words(std::vector<uint32_t> &out, size_t n) {
    if (n > left() / 4) {
      ok_ = false;
      return false;
    }
    out.resize(n);
    for (size_t i = 0; i < n; ++i) {
      out[i] = u32();
    }
    return ok_;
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
    if (!take(static_cast<size_t>(n))) {
      return 0;
    }
    uint64_t v = 0;
    for (int i = 0; i < n; ++i) {
      v |= uint64_t{p_[pos_ - n + i]} << (8 * i);
    }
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
// Level B (wire version 2)

// Operand and write kinds (RjIsaFfi.Slice.k*).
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

constexpr uint16_t kRequestHeaderBytes = 160;
constexpr uint16_t kReplyHeaderBytes = 40;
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

// Memory request record kinds (reserved for Phase 3; the payload encoding is not defined yet).
enum MemKind : uint16_t { kMemVector = 1, kMemScalar = 2 };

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
  uint64_t shared_aperture_base = 0, shared_aperture_limit = 0;
  uint64_t private_aperture_base = 0, private_aperture_limit = 0;
  uint64_t code_load_bias = 0;
  uint32_t lds_base = 0, lds_size = 0, process_id = 0, wg_id = 0, wave_slot = 0;
};

struct OperandRecord {
  uint8_t dir = 0, position = 0, kind = kNone, width = 0;
  uint16_t size_bits = 0, index = 0;
  uint32_t encoding_value = 0, physical = 0xffffffffu, flags = 0;
  std::vector<uint32_t> values;
};

constexpr uint32_t kOperandReads = 1u, kOperandWritable = 2u, kOperandResolved = 4u;

inline std::vector<uint8_t> encode_request(const RequestHeader &h,
                                           const std::vector<OperandRecord> &ops,
                                           uint16_t version = RJISA_EXEC_WIRE_VERSION) {
  Writer w;
  w.u32(RJISA_SLICE_MAGIC);
  w.u16(version);
  w.u16(kRequestHeaderBytes);
  w.u32(h.target);
  w.u32(h.class_id);
  w.u32(h.flags);
  w.u8(h.wave_size);
  w.u8(static_cast<uint8_t>(ops.size()));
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
  w.u16(0);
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
  w.u32(0);
  for (const auto &o : ops) {
    w.u8(o.dir);
    w.u8(o.position);
    w.u8(o.kind);
    w.u8(o.width);
    w.u16(o.size_bits);
    w.u16(o.index);
    w.u32(o.encoding_value);
    w.u32(o.physical);
    w.u32(static_cast<uint32_t>(o.values.size()));
    w.u32(o.flags);
    w.words(o.values.data(), o.values.size());
  }
  return std::move(w.bytes);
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

struct MemRecord {
  uint16_t kind = 0, schema = 0;
  std::vector<uint8_t> payload;
};

struct Reply {
  uint8_t status = kRejected;
  uint8_t exec_error = 0;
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

// Whether an observed word is in an allowance's set (RjIsa.Exec.NanSet.ok): the group with the
// observed word at `pos` passes RjArith.elemAllowed in every whole element, and the bits above
// the last whole element equal the representative's.
inline bool allowed(const Allowance &a, uint32_t observed) {
  const uint32_t w = format_width(a.format), count = allowance_elems(a);
  std::vector<uint32_t> out = a.reps;
  out[a.pos] = observed;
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

// Parse and validate a complete Level B reply. Fails (with a reason) on any malformed byte: the
// caller then rejects the reply as a whole and commits nothing.
inline bool parse_reply(const uint8_t *p, size_t n, uint32_t class_id, uint32_t wave_size,
                        Reply &out, std::string &why) {
  Reader r(p, n);
  auto fail = [&](const std::string &m) {
    why = m + " (reply byte " + std::to_string(r.pos()) + " of " + std::to_string(n) + ")";
    return false;
  };
  if (r.u32() != RJISA_REPLY_MAGIC || !r.ok()) {
    return fail("bad reply magic");
  }
  uint16_t ver = r.u16();
  if (ver != RJISA_EXEC_WIRE_VERSION) {
    return fail("reply wire version " + std::to_string(ver) + ", expected " +
                std::to_string(RJISA_EXEC_WIRE_VERSION));
  }
  if (r.u16() != kReplyHeaderBytes) {
    return fail("reply header size");
  }
  if (r.u32() != class_id) {
    return fail("reply names another class");
  }
  out.status = r.u8();
  out.exec_error = r.u8();
  const uint16_t reserved = r.u16();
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
  out.writes.clear();
  for (uint32_t i = 0; i < nwrites; ++i) {
    Write w;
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
    out.writes.push_back(std::move(w));
  }
  out.allowances.clear();
  for (uint32_t i = 0; i < nallow; ++i) {
    Allowance a;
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
    out.allowances.push_back(std::move(a));
  }
  out.events.clear();
  for (uint32_t i = 0; i < nevents; ++i) {
    Event e;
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
    out.events.push_back(std::move(e));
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
    if ((m.kind != kMemVector && m.kind != kMemScalar) || nbytes > r.left()) {
      return fail("memory request record kind " + std::to_string(m.kind));
    }
    m.payload.resize(nbytes);
    if (nbytes) {
      r.raw(m.payload.data(), nbytes);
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
