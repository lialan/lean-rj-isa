// SPDX-License-Identifier: MIT
// C++ codec of the FFI wire formats (docs/ffi.md): Level A frames and replies, Level B requests
// and replies. Header-only and independent of rocjitsu, so the rocjitsu adapter, the Level A
// shims and the contract tests share one parser. Every parser validates the complete reply
// before returning it; callers apply effects only after a successful parse and check.
#ifndef RJISA_WIRE_HPP_
#define RJISA_WIRE_HPP_

#include "rjisa_ffi.h"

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
// Level B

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

constexpr uint16_t kRequestHeaderBytes = 96;
constexpr uint16_t kReplyHeaderBytes = 32;
constexpr uint32_t kMaxWrites = 64;
constexpr uint32_t kMaxWidth = 32;
// Highest amdgpu::InstructionExecutionError value a reply may carry (GwsFailure,
// vm/amdgpu/wavefront.h:80-91 at e74d2436).
constexpr uint8_t kMaxExecError = 9;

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

struct Write {
  uint8_t kind = kNone;
  uint16_t index = 0, width = 0;
  uint64_t lane_mask = 0;
  std::vector<uint32_t> values;
};

struct Reply {
  uint8_t status = kRejected;
  uint8_t exec_error = 0;
  std::vector<Write> writes;
  std::vector<std::pair<uint32_t, uint32_t>> events;
  std::vector<uint8_t> mem;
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
  r.u16();
  uint32_t nwrites = r.u32(), nevents = r.u32(), nmem = r.u32(), ndetail = r.u32();
  if (!r.ok()) {
    return fail("truncated reply header");
  }
  if (out.status > kRejected) {
    return fail("reply status " + std::to_string(out.status));
  }
  if (out.exec_error > kMaxExecError) {
    return fail("reply execution error " + std::to_string(out.exec_error));
  }
  if (out.status != kServed && (nwrites || nevents || nmem || out.exec_error)) {
    return fail("a reply that is not served carries effects");
  }
  if (nwrites > kMaxWrites || nevents > kMaxWrites || ndetail > r.left() || nmem > r.left()) {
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
  out.events.clear();
  for (uint32_t i = 0; i < nevents; ++i) {
    uint32_t k = r.u32(), a = r.u32();
    out.events.emplace_back(k, a);
  }
  out.mem.resize(nmem);
  if (nmem) {
    r.raw(out.mem.data(), nmem);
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
    case kExec: case kVcc: case kFlatScratch: case kPc: ok = w.index == 0 && w.width <= 2; break;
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
