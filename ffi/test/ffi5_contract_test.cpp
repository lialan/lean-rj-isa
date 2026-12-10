// SPDX-License-Identifier: MIT
// cdna5 FFI contract tests (docs/ffi.md, "Wire version 5"), standalone: no rocjitsu.
//
//   ffi5_contract_test LIB              the production library (libRjIsaFfi.so): start-up and
//                                       table identity of the cdna5 functions, wire version 5
//                                       request checks, physical VGPR keys in all four VGPR-MSB
//                                       banks, wave32 lane masks, gfx1250 and gfx1251 targets,
//                                       batch misses, and the cdna4 functions unchanged next to
//                                       them
//   ffi5_contract_test LIB --bench N    time N calls of one served class
//   ffi5_contract_test LIB --replay F   re-run the cdna5 records of F (JSON lines with
//                                       "arch":"cdna5", the adapter's shadow log) and require Lean
//                                       to reproduce each logged reply byte for byte, or, for a
//                                       record of an undefined-behaviour count difference, to
//                                       report as many undefined-behaviour events as native did
//
// scripts/ci_ffi5.sh runs it.
#include "rjisa_runtime.h"
#include "rjisa_wire.hpp"

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iterator>
#include <string>
#include <vector>

using namespace rjisa;
using wire::Reply;

namespace {

struct ClassRow {
  const char *cls;
  const char *mnemonic;
  const char *enc;
};
const ClassRow kClassRows[] = {
#define RJISA_CDNA5_CLASS(id, cls, mn, enc) {#cls, mn, enc},
#include "../rocjitsu/cdna5/cdna5_adapter_table.inc"
#undef RJISA_CDNA5_CLASS
};

int failures = 0;
int checks = 0;

void check(bool ok, const std::string &what) {
  ++checks;
  if (!ok) {
    ++failures;
    std::fprintf(stderr, "FAIL %s\n", what.c_str());
  }
}

const ffi::Api5 *api5 = nullptr;
const ffi::Api *api = nullptr;
std::vector<uint8_t> coverage;

// v_mov_b32 v31, v51 (VOP1, cdna5 class 292; the O1 cdna5 corpus' first V_MOV_B32 record),
// s_mov_b32 s0, s1 (SOP1, class 1).
constexpr uint32_t kVMovClass = 292;
constexpr uint32_t kVMovWord = 0x7e3e0333u;
constexpr uint32_t kSMovClass = 1;
constexpr uint32_t kSMovWord = 0xbe800001u;
constexpr uint32_t kDst = 31, kSrc = 51;
constexpr uint64_t kPc = 0x100000ull;
constexpr uint64_t kCompat = 7ull << 16;
constexpr uint16_t kV5 = RJISA_EXEC_WIRE_VERSION_CDNA5;

// MODE[19:12] with the VGPR-MSB bank `src0` for Src0 and `dst` for Dst (MODE layout: dst in
// [13:12], src0 in [15:14], src1 in [17:16], src2 in [19:18]; vgpr_msb.h).
uint32_t msb_mode(uint32_t src0, uint32_t dst) { return (dst << 12) | (src0 << 14); }

wire::RequestHeader header(uint32_t class_id, uint64_t exec, uint32_t mode,
                           uint32_t target = RJISA_TARGET_GFX1250) {
  wire::RequestHeader h;
  h.target = target;
  h.class_id = class_id;
  h.wave_size = 32;
  h.nwords = 1;
  h.exec = exec;
  h.vgpr_write_mask = ~0ull;
  h.arithmetic_flags = kCompat;
  h.pc = kPc;
  h.mode = mode;
  h.num_sgprs = 106;
  h.num_vgprs = 1024;
  h.accum_offset = 0;
  h.sgprs_per_wf = 106;
  h.lds_size = 0x10000;
  return h;
}

uint32_t src_value(uint32_t l) { return 0x5000u + l; }
uint32_t dst_value(uint32_t l) { return 0xdead0000u + l; }

// The request of v_mov_b32 v31, v51 with the source at physical key `src_key` and the destination
// at `dst_key` (absent when the key is UINT32_MAX).
std::vector<uint8_t> vmov_request(uint64_t exec, uint32_t mode, uint32_t src_key, uint32_t dst_key,
                                  uint32_t target = RJISA_TARGET_GFX1250, uint16_t version = kV5,
                                  uint8_t wave_size = 32, uint16_t accum = 0,
                                  uint32_t bound = wire::kVgprKeyBound5) {
  auto h = header(kVMovClass, exec, mode, target);
  h.wave_size = wave_size;
  h.accum_offset = accum;
  wire::Batch b;
  b.clear(wave_size);
  for (const auto &[key, f] : {std::pair<uint32_t, uint32_t (*)(uint32_t)>{src_key, src_value},
                               std::pair<uint32_t, uint32_t (*)(uint32_t)>{dst_key, dst_value}}) {
    if (key == UINT32_MAX) {
      continue;
    }
    uint32_t *lanes = b.add_vector(static_cast<uint16_t>(key), bound);
    check(lanes != nullptr, "batch key " + std::to_string(key));
    if (lanes) {
      for (uint32_t l = 0; l < wave_size; ++l) {
        lanes[l] = f(l);
      }
    }
  }
  return wire::encode_request(h, b, version);
}

bool exec_call(uint32_t cls, const uint32_t *words, uint32_t nwords, uint64_t literal,
               const std::vector<uint8_t> &req, std::vector<uint8_t> &out) {
  ffi::Buf b(*api);
  if (api5->exec_cdna5(cls, words, nwords, literal, req.data(), req.size(), &b.b) != RJISA_FFI_OK) {
    return false;
  }
  out.assign(b.b.data, b.b.data + b.b.size);
  return true;
}

bool exec_call(uint32_t cls, uint32_t word, const std::vector<uint8_t> &req,
               std::vector<uint8_t> &out, uint64_t literal = 0) {
  return exec_call(cls, &word, 1, literal, req, out);
}

// Parse a reply of the cdna5 backend (wire version 5, wave32).
bool parse(const std::vector<uint8_t> &bytes, uint32_t cls, Reply &r, std::string &why) {
  return wire::parse_reply(bytes.data(), bytes.size(), cls, 32, r, why, kV5);
}

// A rejected reply whose detail contains `needle`.
void expect_rejected(const std::vector<uint8_t> &req, const std::string &needle,
                     const std::string &what, uint32_t cls = kVMovClass, uint32_t word = kVMovWord,
                     uint64_t literal = 0) {
  std::vector<uint8_t> rep;
  Reply r;
  std::string why;
  const bool ok = exec_call(cls, word, req, rep, literal) && parse(rep, cls, r, why);
  check(ok && r.status == wire::kRejected && r.detail.find(needle) != std::string::npos,
        what + ": rejected with '" + needle + "' (" + (ok ? r.detail : why) + ")");
}

void test_startup(const std::string &lib) {
  std::string err;
  api5 = ffi::load_cdna5(lib, err);
  check(api5 != nullptr, "load_cdna5: " + err);
  if (!api5) {
    return;
  }
  api = api5->base;
  check(api->abi_version() == RJISA_FFI_ABI_VERSION && api->lean_abi_version() == RJISA_FFI_ABI_VERSION,
        "ABI version 1");
  check(ffi::load_cdna5(lib, err) == api5, "load_cdna5 is idempotent");
  uint32_t count = 0;
  uint64_t digest = 0;
  check(api5->cdna5_table(&count, &digest) == 0, "cdna5_table");
  check(count == RJISA_CDNA5_CLASS_COUNT && std::size(kClassRows) == RJISA_CDNA5_CLASS_COUNT,
        "cdna5 class count " + std::to_string(count));
  check(digest == RJISA_CDNA5_TABLE_DIGEST, "cdna5 table digest");
  {
    std::vector<const char *> names;
    for (const auto &row : kClassRows) {
      names.push_back(row.cls);
    }
    check(digest == wire::fnv1a64(names.data(), names.size()), "cdna5 digest = FNV-1a of the names");
  }
  ffi::Buf cov(*api);
  check(api5->cdna5_coverage(&cov.b) == 0 && cov.b.size == RJISA_CDNA5_CLASS_COUNT,
        "cdna5 coverage size");
  coverage.assign(cov.b.data, cov.b.data + cov.b.size);
  size_t covered = 0;
  for (uint8_t c : coverage) {
    check(c <= 1, "coverage bytes are 0 or 1");
    covered += c;
  }
  check(coverage.size() > kVMovClass && coverage[kVMovClass], "V_MOV_B32 (292) is covered");
  std::printf("cdna5: %u classes, %zu covered by Lean\n", count, covered);
  // The wire version probe: an empty request is rejected in a version 5 reply.
  ffi::Buf probe(*api);
  check(api5->exec_cdna5(0, nullptr, 0, 0, nullptr, 0, &probe.b) == RJISA_FFI_OK &&
            wire::reply_version(probe.b.data, probe.b.size) == kV5,
        "cdna5 wire version probe: 5");
  ffi::Buf probe4(*api);
  check(api->exec_cdna4(0, nullptr, 0, 0, nullptr, 0, &probe4.b) == RJISA_FFI_OK &&
            wire::reply_version(probe4.b.data, probe4.b.size) == RJISA_EXEC_WIRE_VERSION,
        "cdna4 wire version probe: 4");
  // Argument checks of the glue.
  ffi::Buf bad(*api);
  check(api5->exec_cdna5(kVMovClass, nullptr, 1, 0, nullptr, 0, &bad.b) == RJISA_FFI_EARG,
        "null words with a word count: EARG");
  check(api5->cdna5_table(nullptr, &digest) == RJISA_FFI_EARG, "cdna5_table(null): EARG");
}

// v_mov_b32 v31, v51 with the given banks: the write names physical VGPR kDst + 256 dst_bank
// with the values of physical VGPR kSrc + 256 src_bank, in the active lanes of the wave32 EXEC.
void vmov_case(uint32_t src_bank, uint32_t dst_bank, uint64_t exec, uint32_t target,
               const std::string &what) {
  const uint32_t sk = kSrc + 256 * src_bank, dk = kDst + 256 * dst_bank;
  std::vector<uint8_t> rep;
  Reply r;
  std::string why;
  const bool ok = exec_call(kVMovClass, kVMovWord,
                            vmov_request(exec, msb_mode(src_bank, dst_bank), sk, dk, target), rep) &&
                  parse(rep, kVMovClass, r, why);
  check(ok, what + ": reply parses (" + why + ")");
  if (!ok) {
    return;
  }
  check(r.status == wire::kServed, what + ": served (" + r.detail + ")");
  check(wire::check_writes(r, {32, 106, 1024, 0}, why), what + ": writes inside the wave: " + why);
  const uint64_t lanes = exec & 0xffffffffull;
  bool one = r.writes.size() == 1;
  check(one, what + ": one write, got " + std::to_string(r.writes.size()));
  if (!one) {
    return;
  }
  const wire::Write &w = r.writes[0];
  check(w.kind == wire::kVgpr && w.index == dk && w.width == 1,
        what + ": write names physical VGPR " + std::to_string(dk) + " (kind " +
            std::to_string(w.kind) + " index " + std::to_string(w.index) + ")");
  check(w.lane_mask == lanes, what + ": lane mask is the wave32 EXEC");
  bool values = w.values.size() == 32;
  for (uint32_t l = 0; values && l < 32; ++l) {
    values = !(lanes >> l & 1) || w.values[l] == src_value(l);
  }
  check(values, what + ": active lanes take the source VGPR " + std::to_string(sk));
}

void test_vgpr_banks() {
  vmov_case(0, 0, 0xffffffffull, RJISA_TARGET_GFX1250, "bank 0");
  for (uint32_t s = 0; s < 4; ++s) {
    for (uint32_t d = 0; d < 4; ++d) {
      vmov_case(s, d, 0xffffffffull, RJISA_TARGET_GFX1250,
                "src0 bank " + std::to_string(s) + ", dst bank " + std::to_string(d));
    }
  }
  // The upper half of a wave32 EXEC is not a lane.
  vmov_case(1, 3, 0xcc498c780000ffffull, RJISA_TARGET_GFX1250, "EXEC upper half set");
  vmov_case(2, 1, 0x80000001ull, RJISA_TARGET_GFX1251, "gfx1251");
  // A source in a high bank the batch lacks (it holds the bank-0 register) is a batch miss.
  std::vector<uint8_t> rep;
  Reply r;
  std::string why;
  check(exec_call(kVMovClass, kVMovWord,
                  vmov_request(0xffffffffull, msb_mode(2, 0), kSrc, kDst), rep) &&
            parse(rep, kVMovClass, r, why) && r.status == wire::kModelGap && r.batch_miss,
        "high-bank source outside the batch: batch miss (" + r.detail + why + ")");
  // Key 1023 is a register; 1024 is not.
  check(exec_call(kVMovClass, kVMovWord,
                  vmov_request(0xffffffffull, msb_mode(3, 3), kSrc + 768, 1023), rep) &&
            parse(rep, kVMovClass, r, why) && r.status == wire::kServed,
        "batch key 1023 accepted");
  expect_rejected(vmov_request(0xffffffffull, 0, kSrc, 1024, RJISA_TARGET_GFX1250, kV5, 32, 0, 2048),
                  "vector", "batch key 1024");
}

// A request of class `cls` whose batch holds the vector registers `keys` (lane l of key k:
// keyed_value(k, l), a finite float).
uint32_t keyed_value(uint32_t k, uint32_t l) { return 0x3f800000u + (k << 8) + l; }

std::vector<uint8_t> keyed_request(uint32_t cls, uint8_t nwords, uint32_t m0,
                                   const std::vector<uint32_t> &keys) {
  auto h = header(cls, 0xffffffffull, 0);
  h.nwords = nwords;
  h.m0 = m0;
  wire::Batch b;
  b.clear(32);
  for (uint32_t key : keys) {
    if (uint32_t *lanes = b.add_vector(static_cast<uint16_t>(key), wire::kVgprKeyBound5)) {
      for (uint32_t l = 0; l < 32; ++l) {
        lanes[l] = keyed_value(key, l);
      }
    }
  }
  return wire::encode_request(h, b, kV5);
}

// The triage fixtures of the cdna5 campaign (docs/campaign5.md, "Triage").
void test_campaign_fixtures() {
  std::vector<uint8_t> rep;
  Reply r;
  std::string why;
  // v_dual_max_num_f32 v0, v184, v199 :: v_dual_min_num_f32 v1, v188, v21 (fuzz base 12000,
  // seed 16): the two src0s share bank 0, so rocjitsu reports "invalid VOPD operand
  // combination" in check_static_isa_diagnostics, before the class callback; the callback's reply
  // carries no undefined-behaviour event.
  {
    const uint32_t words[2] = {0xca978fb8u, 0x00002bbcu};
    const bool ok = exec_call(0, words, 2, 0, keyed_request(0, 2, 0, {0, 1, 184, 199, 188, 21}),
                              rep) &&
                    parse(rep, 0, r, why);
    bool ub = false;
    for (const auto &e : r.events) {
      ub = ub || e.kind == wire::kEvUndefinedBehavior;
    }
    check(ok && r.status == wire::kServed && !ub,
          "VOPD with a src0 bank conflict: served without the static UB report (" + r.detail + why +
              ")");
  }
  // s_get_shader_cycles_u64 s[4:5] (gtest SGetShaderCyclesU64ReadsSimulationTime): the engine's
  // global time is not in the request, so the class is not served.
  {
    const uint32_t word = 0xbe840600u;
    const bool ok = exec_call(7, word, keyed_request(7, 1, 0, {}), rep) && parse(rep, 7, r, why);
    check(ok && r.status == wire::kNotCovered && !coverage[7],
          "s_get_shader_cycles_u64: not covered (" + r.detail + why + ")");
  }
  // global_store_async_from_lds_b32 (gtest GlobalStoreAsyncFromLdsAppliesIoffsetToGlobalAndLdsSource,
  // class 1608): the native request's store data holds the LDS source bytes, which the request
  // does not carry, so the class runs natively, as do tensor DMA (1447, 1448) and the cluster
  // multicast loads (1611-1617).
  {
    const uint32_t cls = 1608, words[3] = {0xee190000u, 0x00000000u, 0xffffc000u};
    const bool ok = exec_call(cls, words, 3, 0, keyed_request(cls, 3, 0, {}), rep) &&
                    parse(rep, cls, r, why);
    bool native = coverage.size() > 1617;
    for (const uint32_t c : {1447u, 1448u}) {
      native = native && !coverage[c];
    }
    for (uint32_t c = 1607; native && c <= 1617; ++c) {
      native = !coverage[c];
    }
    check(ok && r.status == wire::kNotCovered && native,
          "global_store_async_from_lds_b32, tensor DMA and cluster multicast: not covered (" +
              r.detail + why + ")");
  }
  // v_movrels_b32 v1, v2 with M0 = 5 reads physical v7, which the adapter gathers
  // (gather_relative); without v7 in the batch the call is a batch miss.
  {
    const uint32_t cls = 349, word = 0x7e028702u;
    bool ok = exec_call(cls, word, keyed_request(cls, 1, 5, {1, 2, 7}), rep) &&
              parse(rep, cls, r, why);
    bool values = ok && r.status == wire::kServed && r.writes.size() == 1 &&
                  r.writes[0].kind == wire::kVgpr && r.writes[0].index == 1 &&
                  r.writes[0].values.size() == 32;
    for (uint32_t l = 0; values && l < 32; ++l) {
      values = r.writes[0].values[l] == keyed_value(7, l);
    }
    check(values, "v_movrels_b32 v1, v2 with M0 = 5: v1 takes v7 (" + r.detail + why + ")");
    ok = exec_call(cls, word, keyed_request(cls, 1, 5, {1, 2}), rep) && parse(rep, cls, r, why);
    check(ok && r.status == wire::kModelGap && r.batch_miss,
          "v_movrels_b32 without the relative source: batch miss (" + r.detail + why + ")");
  }
  // v_swmmac_bf16f32_16x16x64_bf16 v[64:71], v[0:7], v[8:23], v72 (simd SwmmacK64SimdExact): the
  // body reads the eight tied accumulator registers v64-v71 and writes four, v64-v67; rocjitsu's
  // destination operand names four, so the adapter adds the other four (gather_tied). Without
  // them the call is a batch miss.
  {
    const uint32_t cls = 1223, words[2] = {0xcc690040u, 0x1d221100u};
    std::vector<uint32_t> keys;
    for (uint32_t k = 0; k < 24; ++k) {
      keys.push_back(k);
    }
    keys.push_back(72);
    for (uint32_t k = 64; k < 68; ++k) {
      keys.push_back(k);
    }
    bool ok = exec_call(cls, words, 2, 0, keyed_request(cls, 2, 0, keys), rep) &&
              parse(rep, cls, r, why);
    check(ok && r.status == wire::kModelGap && r.batch_miss &&
              r.detail.find("vgpr 68") != std::string::npos,
          "v_swmmac_bf16f32 without v68-v71: batch miss on v68 (" + r.detail + why + ")");
    for (uint32_t k = 68; k < 72; ++k) {
      keys.push_back(k);
    }
    ok = exec_call(cls, words, 2, 0, keyed_request(cls, 2, 0, keys), rep) &&
         parse(rep, cls, r, why);
    bool four = ok && r.status == wire::kServed && r.writes.size() == 4;
    for (uint32_t i = 0; four && i < 4; ++i) {
      four = r.writes[i].kind == wire::kVgpr && r.writes[i].index == 64 + i;
    }
    check(four, "v_swmmac_bf16f32 with v64-v71: served, writing v64-v67 (" + r.detail + why + ")");
  }
  // v_add_nc_u64 v[4:5], src_flat_scratch_base_hi, v[2:3] (semantics flat_scratch_vector_hi_test,
  // class 756): selector 231 as a 64-bit source is a scalar pair crossing a register region, so
  // rocjitsu reports "64-bit scalar source crosses a register region" once and reads 0
  // (shared/scalar_operand_resolve.h:221-226); v[4:5] = v[2:3].
  {
    const uint32_t cls = 756, words[2] = {0xd5280004u, 0x020204e7u};
    const bool ok = exec_call(cls, words, 2, 0, keyed_request(cls, 2, 0, {2, 3, 4, 5}), rep) &&
                    parse(rep, cls, r, why);
    unsigned ub = 0;
    for (const auto &e : r.events) {
      ub += e.kind == wire::kEvUndefinedBehavior;
    }
    bool sum = ok && r.status == wire::kServed && r.writes.size() == 2;
    for (uint32_t i = 0; sum && i < 2; ++i) {
      sum = r.writes[i].kind == wire::kVgpr && r.writes[i].index == 4 + i;
      for (uint32_t l = 0; sum && l < 32; ++l) {
        sum = r.writes[i].values[l] == keyed_value(2 + i, l);
      }
    }
    check(sum && ub == 1,
          "v_add_nc_u64 with src_flat_scratch_base_hi: one crossing-pair report, v[4:5] = v[2:3] "
          "(" + std::to_string(ub) + " reports; " + r.detail + why + ")");
  }
  // v_add_f64 v[4:5], vcc_hi, v[2:3] (class 725): the FP64 sources go through the same
  // VectorInput64 read, so VCC_HI as a 64-bit source reports the crossing pair once.
  {
    const uint32_t cls = 725, words[2] = {0xd5020004u, 0x0002046bu};
    const bool ok = exec_call(cls, words, 2, 0, keyed_request(cls, 2, 0, {2, 3, 4, 5}), rep) &&
                    parse(rep, cls, r, why);
    unsigned ub = 0;
    for (const auto &e : r.events) {
      ub += e.kind == wire::kEvUndefinedBehavior;
    }
    check(ok && r.status == wire::kServed && ub == 1,
          "v_add_f64 with vcc_hi: one crossing-pair report (" + std::to_string(ub) + " reports; " +
              r.detail + why + ")");
  }
  // v_perm_pk16_b{4,6,8}_u4 (classes 817, 820, 821) with SRC_FLAT_SCRATCH_BASE_HI as the 64-bit
  // source C, B or A (p8-corpus src_special64_cross/4): execute_packed_permutation reads A for
  // 8-bit selectors, B for 6- and 8-bit ones and C as VectorInput64 (rj_arith_lane_exec.h:451-479),
  // so the crossing pair reports once.
  struct PermCase {
    uint32_t cls, w0, w1;
    std::vector<uint32_t> keys;
    const char *name;
  };
  for (const PermCase &pc :
       {PermCase{817, 0xd63f00b8u, 0x039feb6eu, {110, 245, 184, 185}, "v_perm_pk16_b4_u4 (src2)"},
        PermCase{820, 0xd6420064u, 0x06f1cfd0u, {208, 188, 189, 100, 101, 102},
                 "v_perm_pk16_b6_u4 (src1)"},
        PermCase{821, 0xd64300d2u, 0x06238ce7u, {198, 199, 136, 137, 210, 211, 212, 213},
                 "v_perm_pk16_b8_u4 (src0)"}}) {
    const uint32_t words[2] = {pc.w0, pc.w1};
    const bool ok =
        exec_call(pc.cls, words, 2, 0, keyed_request(pc.cls, 2, 0, pc.keys), rep) &&
        parse(rep, pc.cls, r, why);
    unsigned ub = 0;
    for (const auto &e : r.events) {
      ub += e.kind == wire::kEvUndefinedBehavior;
    }
    check(ok && r.status == wire::kServed && ub == 1,
          std::string(pc.name) + " with SRC_FLAT_SCRATCH_BASE_HI: one crossing-pair report (" +
              std::to_string(ub) + " reports; " + r.detail + why + ")");
  }
}

// A memory request record's field (schema 1, docs/ffi.md "Memory requests"), or null.
const wire::MemField *mem_field(const wire::MemRecord &m, const char *key) {
  uint32_t n = 0;
  const wire::MemFieldInfo *schema = wire::mem_schema(m.kind, n);
  for (const auto &f : m.fields) {
    if (schema && f.field < n && !std::strcmp(schema[f.field].key, key)) {
      return &f;
    }
  }
  return nullptr;
}

// `bytes` little-endian bytes of a field's value at `off` (all ones when it has none).
uint64_t mem_u(const wire::MemRecord &m, const char *key, size_t off = 0, size_t bytes = 8) {
  const wire::MemField *f = mem_field(m, key);
  if (!f || f->value.size() < off + bytes) {
    return ~0ull;
  }
  uint64_t x = 0;
  for (size_t i = 0; i < bytes; ++i) {
    x |= uint64_t{f->value[off + i]} << (8 * i);
  }
  return x;
}

// Served memory forms reply with one request record and no write: s_load_b32 s4, s[2:3], 0x10
// (SMEM, class 263), ds_load_b32 v1, v0 offset:8 (VDS, class 1304) and ds_store_b32 v0, v1 (VDS,
// class 1274), on a wave32 EXEC with every other lane.
void test_memory_requests() {
  constexpr uint64_t kExec = 0x55555555ull, kBase = 0x300000ull;
  std::vector<uint8_t> rep;
  Reply r;
  std::string why;
  const auto serve = [&](uint32_t cls, const uint32_t (&w)[2], const wire::Batch &b) {
    auto h = header(cls, kExec, 0);
    h.nwords = 2;
    return exec_call(cls, w, 2, 0, wire::encode_request(h, b, kV5), rep) &&
           parse(rep, cls, r, why) && r.status == wire::kServed && r.writes.empty() &&
           r.mem.size() == 1;
  };
  const auto lanes = [](wire::Batch &b, uint16_t key, uint32_t (*f)(uint32_t)) {
    if (uint32_t *v = b.add_vector(key, wire::kVgprKeyBound5)) {
      for (uint32_t l = 0; l < 32; ++l) {
        v[l] = f(l);
      }
    }
  };
  {
    wire::Batch b;
    b.clear(32);
    b.add_scalar(wire::sgpr_key(2), static_cast<uint32_t>(kBase));
    b.add_scalar(wire::sgpr_key(3), 0);
    b.add_scalar(wire::sgpr_key(4), 0);
    const bool ok = serve(263, {0xf4000101u, 0xf8000010u}, b);
    check(ok && r.mem[0].kind == wire::kMemScalar && mem_u(r.mem[0], "addr") == kBase + 0x10 &&
              mem_u(r.mem[0], "num_dwords") == 1 && mem_u(r.mem[0], "is_load", 0, 1) == 1,
          "s_load_b32: one scalar record, address s[2:3] + 0x10, one dword (" + r.detail + why +
              ")");
  }
  {
    wire::Batch b;
    b.clear(32);
    lanes(b, 0, [](uint32_t l) { return 4 * l; });
    lanes(b, 1, [](uint32_t) { return 0u; });
    const bool ok = serve(1304, {0xd8d80008u, 0x01000000u}, b);
    bool addrs = ok;
    for (uint32_t l = 0; addrs && l < 32; ++l) {
      addrs = !(kExec >> l & 1) || mem_u(r.mem[0], "per_lane_addr", 8 * l) == 4 * l + 8;
    }
    check(ok && r.mem[0].kind == wire::kMemLocal && mem_u(r.mem[0], "exec_mask") == kExec &&
              mem_u(r.mem[0], "is_load", 0, 1) == 1 && addrs,
          "ds_load_b32: one local record, EXEC, per-lane addresses v0 + 8 (" + r.detail + why +
              ")");
  }
  {
    wire::Batch b;
    b.clear(32);
    lanes(b, 0, [](uint32_t l) { return 8 * l; });
    lanes(b, 1, [](uint32_t l) { return 0xc0de0000u + l; });
    const bool ok = serve(1274, {0xd8340000u, 0x00000100u}, b);
    bool data = ok && mem_field(r.mem[0], "store_data");
    for (uint32_t l = 0; data && l < 32; ++l) {
      data = !(kExec >> l & 1) || (mem_u(r.mem[0], "store_data", 4 * l, 4) == 0xc0de0000u + l &&
                                   mem_u(r.mem[0], "per_lane_addr", 8 * l) == 8 * l);
    }
    check(ok && r.mem[0].kind == wire::kMemLocal && mem_u(r.mem[0], "is_load", 0, 1) == 0 && data,
          "ds_store_b32: one local record, a store, lane-major data and addresses (" + r.detail +
              why + ")");
  }
  // flat_load_b32 v1, v[2:3] (VFLAT, class 1453, a memAt body): the addresses lie in the 4 GiB
  // above FLAT_SCRATCH. With scratch lane size 0 they stay global; with the header's lane size
  // 0x100 (offset 156) the body translates them as private, scratch lanes = EXEC.
  for (const uint32_t lane_size : {0u, 0x100u}) {
    constexpr uint64_t kScratch = 0x1000000000ull;
    auto h = header(1453, kExec, 0);
    h.nwords = 3;
    h.flat_scratch = kScratch;
    h.scratch_lane_size = lane_size;
    wire::Batch b;
    b.clear(32);
    lanes(b, 1, [](uint32_t) { return 0u; });
    lanes(b, 2, [](uint32_t l) { return static_cast<uint32_t>(kScratch) + 0x40 + 4 * l; });
    lanes(b, 3, [](uint32_t) { return static_cast<uint32_t>(kScratch >> 32); });
    const uint32_t w[3] = {0xec05007cu, 0x00000001u, 0x00000002u};
    const bool ok = exec_call(1453, w, 3, 0, wire::encode_request(h, b, kV5), rep) &&
                    parse(rep, 1453, r, why) && r.status == wire::kServed && r.mem.size() == 1;
    bool addrs = ok;
    for (uint32_t l = 0; addrs && l < 32; ++l) {
      const bool raw = mem_u(r.mem[0], "per_lane_addr", 8 * l) == kScratch + 0x40 + 4 * l;
      addrs = !(kExec >> l & 1) || raw == (lane_size == 0);
    }
    const bool priv = ok && mem_u(r.mem[0], "requires_scratch_backing", 0, 1) == 1 &&
                      mem_u(r.mem[0], "scratch_lane_mask") == kExec;
    check(ok && r.mem[0].kind == wire::kMemGlobal && addrs && priv == (lane_size != 0),
          "flat_load_b32 with scratch lane size " + std::to_string(lane_size) +
              (lane_size ? ": private, translated" : ": global, unchanged") + " (" + r.detail +
              why + ")");
  }
}

// s_setreg_imm32_b32 (class 187, a full-state kernel served for MODE): the MODE write and, for the
// armed hazard latch, the version 5 event setreg_vgpr_msb_hazard (gfx1250 arms it, gfx1251 does
// not); any other HWREG is a model gap that leaves the latch alone. The event is version 5 only.
void test_setreg() {
  constexpr uint32_t cls = 187;
  std::vector<uint8_t> rep;
  Reply r;
  std::string why;
  const auto request = [&](uint32_t mode, uint32_t target = RJISA_TARGET_GFX1250) {
    auto h = header(cls, 0xffffffffull, mode, target);
    h.nwords = 2;
    wire::Batch b;
    b.clear(32);
    return wire::encode_request(h, b, kV5);
  };
  const auto latch_events = [&] {
    unsigned n = 0;
    for (const auto &e : r.events) {
      n += e.kind == wire::kEvSetregVgprMsbHazard;
    }
    return n;
  };
  check(coverage.size() > cls && coverage[cls], "s_setreg_imm32_b32 is covered");
  // hwreg(HW_REG_WAVE_MODE, 23, 1), 1 on MODE 0x9003 (Dst bank 1, Src0 bank 2): bit 23 set, and the
  // gfx1250 fixup takes MODE[19:12] from the unshifted source (0), so MODE becomes 0x800003.
  {
    const uint32_t words[2] = {0xb98005c1u, 0x00000001u};
    const uint32_t mode = msb_mode(2, 1) | 3u;
    const bool ok = exec_call(cls, words, 2, 0, request(mode), rep) && parse(rep, cls, r, why);
    const bool write = r.writes.size() == 1 && r.writes[0].kind == wire::kMode &&
                       r.writes[0].values.size() == 1 && r.writes[0].values[0] == 0x800003u;
    check(ok && r.status == wire::kServed && write && r.events.size() == 1 && latch_events() == 1,
          "s_setreg_imm32_b32 MODE: MODE 0x800003 and the hazard latch armed (" +
              std::to_string(r.events.size()) + " events; " + r.detail + why + ")");
  }
  // The same write on gfx1251, which has no VGPR-MSB fixup: the plain field insertion (MODE
  // 0x809003) and the latch not armed (hwreg.cpp:1126-1134).
  {
    const uint32_t words[2] = {0xb98005c1u, 0x00000001u};
    const uint32_t mode = msb_mode(2, 1) | 3u;
    const bool ok = exec_call(cls, words, 2, 0, request(mode, RJISA_TARGET_GFX1251), rep) &&
                    parse(rep, cls, r, why);
    const bool write = r.writes.size() == 1 && r.writes[0].kind == wire::kMode &&
                       r.writes[0].values.size() == 1 && r.writes[0].values[0] == 0x809003u;
    check(ok && r.status == wire::kServed && write && r.events.empty(),
          "s_setreg_imm32_b32 MODE on gfx1251: MODE 0x809003, the hazard latch not armed (" +
              std::to_string(r.events.size()) + " events; " + r.detail + why + ")");
  }
  // hwreg(HW_REG_WAVE_TRAP_CTRL, 0, 1), 1: TRAP_CTRL is not in the request, so a model gap
  // without effects (the latch is not armed).
  {
    const uint32_t words[2] = {0xb9800013u, 0x00000001u};
    const bool ok = exec_call(cls, words, 2, 0, request(0), rep) && parse(rep, cls, r, why);
    check(ok && r.status == wire::kModelGap && r.events.empty() && r.writes.empty() &&
              r.detail.find("HWREG 19 is not MODE") != std::string::npos,
          "s_setreg_imm32_b32 TRAP_CTRL: a model gap, latch not armed (" + r.detail + why + ")");
  }
  wire::Event e;
  e.kind = wire::kEvSetregVgprMsbHazard;
  std::string ev_why;
  check(wire::check_event(e, ev_why, kV5) && !wire::check_event(e, ev_why),
        "the setreg_vgpr_msb_hazard event is valid in version 5 and not in version 4");
}

void test_requests() {
  const auto ok = vmov_request(0xffffffffull, 0, kSrc, kDst);
  expect_rejected(vmov_request(0xffffffffull, 0, kSrc, kDst, RJISA_TARGET_GFX1250,
                               RJISA_EXEC_WIRE_VERSION),
                  "wire version 4", "a version 4 request");
  expect_rejected(vmov_request(0xffffffffull, 0, kSrc, kDst, RJISA_TARGET_GFX950), "target 2",
                  "a gfx950 request");
  expect_rejected(vmov_request(0xffffffffull, 0, kSrc, kDst, 7), "target 7", "a gfx1100 request");
  expect_rejected(vmov_request(~0ull, 0, kSrc, kDst, RJISA_TARGET_GFX1250, kV5, 64), "wave size 64",
                  "a wave64 request");
  expect_rejected(vmov_request(0xffffffffull, 0, kSrc, kDst, RJISA_TARGET_GFX1250, kV5, 32, 4),
                  "accum_vgpr_base 4", "an AccVGPR split");
  expect_rejected(ok, "literal argument", "a literal argument", kVMovClass, kVMovWord, 1ull << 32);
  expect_rejected(ok, "class mismatch", "s_mov_b32 words for V_MOV_B32", kVMovClass, kSMovWord);
  expect_rejected(ok, "names class", "a request naming another class", kSMovClass, kSMovWord);
  expect_rejected(ok, "outside the cdna5 table", "class id 1623", RJISA_CDNA5_CLASS_COUNT,
                  kVMovWord);
  auto cut = ok;
  cut.resize(cut.size() - 4);
  expect_rejected(cut, "", "a truncated request");
}

// The cdna4 functions of the same library keep wire version 4: a cdna4 v_mov_b32 request is
// served with a version 4 reply.
void test_cdna4_unchanged() {
  wire::RequestHeader h;
  h.class_id = 265;
  h.nwords = 1;
  h.exec = ~0ull;
  h.vgpr_write_mask = ~0ull;
  h.arithmetic_flags = kCompat;
  h.pc = kPc;
  h.num_sgprs = 16;
  h.num_vgprs = 8;
  h.sgprs_per_wf = 104;
  wire::Batch b;
  b.clear(64);
  for (uint16_t k = 0; k < 2; ++k) {
    uint32_t *lanes = b.add_vector(k);
    for (uint32_t l = 0; l < 64; ++l) {
      lanes[l] = (k ? 0xdead0000u : 0x1000u) + l;
    }
  }
  const auto req = wire::encode_request(h, b);
  const uint32_t word = 0x7E020300u;
  ffi::Buf out(*api);
  Reply r;
  std::string why;
  check(api->exec_cdna4(265, &word, 1, 0, req.data(), req.size(), &out.b) == RJISA_FFI_OK &&
            wire::parse_reply(out.b.data, out.b.size, 265, 64, r, why) &&
            r.status == wire::kServed && r.writes.size() == 1 && r.writes[0].index == 1 &&
            r.writes[0].lane_mask == ~0ull && r.writes[0].values[5] == 0x1005u,
        "cdna4 v_mov_b32 v1, v0 served with wire version 4 (" + why + r.detail + ")");
  // A version 5 request to the cdna4 function is rejected.
  ffi::Buf out5(*api);
  const auto req5 = vmov_request(0xffffffffull, 0, kSrc, kDst);
  check(api->exec_cdna4(kVMovClass, &kVMovWord, 1, 0, req5.data(), req5.size(), &out5.b) ==
                RJISA_FFI_OK &&
            wire::parse_reply(out5.b.data, out5.b.size, kVMovClass, 64, r, why) &&
            r.status == wire::kRejected,
        "a version 5 request to exec_cdna4 is rejected");
}

std::string field(const std::string &line, const std::string &key) {
  auto k = "\"" + key + "\":";
  auto p = line.find(k);
  if (p == std::string::npos) {
    return {};
  }
  p += k.size();
  if (line[p] == '"') {
    auto q = line.find('"', p + 1);
    return line.substr(p + 1, q - p - 1);
  }
  auto q = line.find_first_of(",}", p);
  return line.substr(p, q - p);
}

std::vector<uint8_t> unhex(const std::string &h) {
  std::vector<uint8_t> b;
  for (size_t i = 0; i + 1 < h.size(); i += 2) {
    b.push_back(static_cast<uint8_t>(std::stoul(h.substr(i, 2), nullptr, 16)));
  }
  return b;
}

int replay(const std::string &path) {
  std::ifstream in(path);
  std::string line;
  int n = 0, same = 0, skipped = 0, agree = 0;
  while (std::getline(in, line)) {
    if (line.empty()) {
      continue;
    }
    if (field(line, "arch") != "cdna5") {
      ++skipped;
      continue;
    }
    ++n;
    const uint32_t cls = static_cast<uint32_t>(std::stoul(field(line, "class_id")));
    const auto words8 = unhex(field(line, "words"));
    std::vector<uint32_t> words(words8.size() / 4);
    std::memcpy(words.data(), words8.data(), words.size() * 4);
    const auto req = unhex(field(line, "request"));
    const auto want = unhex(field(line, "reply"));
    std::vector<uint8_t> got;
    const bool called =
        exec_call(cls, words.data(), static_cast<uint32_t>(words.size()), 0, req, got);
    const bool eq = called && got == want;
    same += eq;
    // A record of an undefined-behaviour difference whose reply now differs (shadow_ub_differ, or
    // a shadow_mismatch whose only difference is the report count): the new reply's reports
    // against the native count the record holds.
    std::string note;
    Reply r;
    std::string why;
    const std::string event = field(line, "event");
    std::string native_count;
    if (event == "shadow_ub_differ") {
      native_count = field(line, "ub_native");
    } else if (event == "shadow_mismatch" && field(line, "mismatches") == "1" &&
               field(line, "what") == "undefined_behavior") {
      native_count = field(line.substr(line.find("\"what\":")), "native");
    }
    if (!eq && called && !native_count.empty() && parse(got, cls, r, why)) {
      unsigned ub = 0;
      for (const auto &e : r.events) {
        ub += e.kind == wire::kEvUndefinedBehavior;
      }
      const unsigned native_ub = static_cast<unsigned>(std::stoul(native_count, nullptr, 0));
      agree += ub == native_ub;
      note = ", undefined-behaviour reports: Lean " + std::to_string(ub) + ", native " +
             std::to_string(native_ub) + (ub == native_ub ? ": agrees" : ": DIFFERS");
    }
    std::printf("replay %d: class %u %s: reply %s%s\n", n, cls, field(line, "class").c_str(),
                eq ? "reproduced" : "differs from the log", note.c_str());
  }
  std::printf("replay: %d of %d cdna5 records reproduced, %d of the others now agree with native "
              "(%d other records skipped)\n",
              same, n, agree, skipped);
  return n > 0 && same + agree == n ? 0 : 1;
}

// The mean time of `n` calls (after one warm-up call) of: V_MOV_B32 served (banks 1 and 2),
// S_MOV_B32 answered "not covered" after the decode check when Lean does not serve it, and a
// request rejected by the header parse (a literal argument).
int bench(int n) {
  const auto time = [&](const char *what, uint32_t cls, uint32_t word, const std::vector<uint8_t> &req,
                        uint64_t literal) {
    std::vector<uint8_t> rep;
    exec_call(cls, word, req, rep, literal);
    const auto t0 = std::chrono::steady_clock::now();
    for (int i = 0; i < n; ++i) {
      exec_call(cls, word, req, rep, literal);
    }
    const double ns =
        std::chrono::duration<double, std::nano>(std::chrono::steady_clock::now() - t0).count();
    Reply r;
    std::string why;
    parse(rep, cls, r, why);
    std::printf("bench: %d calls, %s (status %u), %.0f ns per call\n", n, what, r.status, ns / n);
  };
  const auto vmov = vmov_request(0xffffffffull, msb_mode(1, 2), kSrc + 256, kDst + 512);
  time("V_MOV_B32 served", kVMovClass, kVMovWord, vmov, 0);
  wire::Batch b;
  b.clear(32);
  time("S_MOV_B32", kSMovClass, kSMovWord,
       wire::encode_request(header(kSMovClass, 0xffffffffull, 0), b, kV5), 0);
  time("rejected by the header parse", kVMovClass, kVMovWord, vmov, 1ull << 32);
  {
    auto h = header(kVMovClass, 0xffffffffull, 0);
    h.num_vgprs = 64;
    wire::Batch v;
    v.clear(32);
    for (uint32_t key : {kSrc, kDst}) {
      uint32_t *lanes = v.add_vector(static_cast<uint16_t>(key), wire::kVgprKeyBound5);
      for (uint32_t l = 0; l < 32; ++l) {
        lanes[l] = src_value(l);
      }
    }
    time("V_MOV_B32 served, 64 VGPRs", kVMovClass, kVMovWord, wire::encode_request(h, v, kV5), 0);
  }
  return 0;
}

} // namespace

int main(int argc, char **argv) {
  std::vector<std::string> args(argv + 1, argv + argc);
  if (args.empty() ||
      (args.size() != 1 && !(args.size() == 3 && (args[1] == "--replay" || args[1] == "--bench")))) {
    std::fprintf(stderr, "usage: %s LIB [--replay FILE | --bench N]\n", argv[0]);
    return 2;
  }
  if (args.size() == 3) {
    std::string err;
    api5 = ffi::load_cdna5(args[0], err);
    if (!api5) {
      std::fprintf(stderr, "%s\n", err.c_str());
      return 1;
    }
    api = api5->base;
    return args[1] == "--bench" ? bench(std::stoi(args[2])) : replay(args[2]);
  }
  test_startup(args[0]);
  if (!api5) {
    std::printf("FAIL: %d checks, %d failed\n", checks, failures);
    return 1;
  }
  test_vgpr_banks();
  test_campaign_fixtures();
  test_memory_requests();
  test_setreg();
  test_requests();
  test_cdna4_unchanged();
  std::printf("%s: %d checks, %d failed\n", failures ? "FAIL" : "PASS", checks, failures);
  return failures ? 1 : 0;
}
