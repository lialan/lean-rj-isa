// SPDX-License-Identifier: MIT
// Memory request records and rocjitsu's request states: lean_mem_cdna4.h, docs/ffi.md
// ("Memory requests"). The field views follow the O1 recorder (oracle/isarec/mem/request.cpp).
#include "lean_mem_cdna4.h"

#include "rocjitsu/isa/instruction.h"
#include "rocjitsu/vm/amdgpu/mem_state.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <limits>
#include <optional>
#include <string_view>
#include <type_traits>
#include <utility>

namespace rjisa::mem {
namespace {

namespace rj = ::rocjitsu;
namespace amd = ::rocjitsu::amdgpu;

// Field indices by key. Used in constant expressions only: an unknown key does not compile.
uint16_t unknown_memory_request_field() {
  std::fprintf(stderr, "rjisa: unknown memory request field\n");
  std::abort();
}
constexpr uint16_t index_of(const wire::MemFieldInfo *schema, size_t n, std::string_view key) {
  for (size_t i = 0; i < n; ++i) {
    if (key == schema[i].key) {
      return static_cast<uint16_t>(i);
    }
  }
  return unknown_memory_request_field();
}
constexpr uint16_t V(std::string_view key) {
  return index_of(wire::kVectorMemFields, std::size(wire::kVectorMemFields), key);
}
constexpr uint16_t S(std::string_view key) {
  return index_of(wire::kScalarMemFields, std::size(wire::kScalarMemFields), key);
}

uint64_t le(const std::vector<uint8_t> &v, size_t off, size_t n) {
  uint64_t x = 0;
  for (size_t i = 0; i < n; ++i) {
    x |= uint64_t{v[off + i]} << (8 * i);
  }
  return x;
}

void put(std::vector<uint8_t> &b, uint64_t x, size_t n) {
  for (size_t i = 0; i < n; ++i) {
    b.push_back(static_cast<uint8_t>(x >> (8 * i)));
  }
}

// ---------------------------------------------------------------------------------------------
// Record -> state

struct Fill {
  const wire::MemFieldInfo *schema;
  std::string &why;
  bool ok = true;

  bool fail(const std::string &w) {
    if (ok) {
      why = w;
    }
    ok = false;
    return false;
  }
  const char *key(uint16_t i) const { return schema[i].key; }

  // An unsigned member (or the underlying type of an enum with values 0..max).
  template <typename T> bool fit(uint16_t i, uint64_t v, T &out, uint64_t max = 0) {
    using U = typename std::conditional_t<std::is_enum_v<T>, std::underlying_type<T>,
                                          std::type_identity<T>>::type;
    const uint64_t limit = max ? max : uint64_t{std::numeric_limits<U>::max()};
    if (v > limit) {
      return fail(std::string("memory request field ") + key(i) + " = " + std::to_string(v) +
                  " does not fit its member");
    }
    out = static_cast<T>(v);
    return true;
  }
  bool flag(uint16_t i, uint8_t v, bool &out) {
    if (v > 1) {
      return fail(std::string("memory request field ") + key(i) + ": bool member " +
                  std::to_string(v));
    }
    out = v != 0;
    return true;
  }
  // A VGPR base relative to the wave's allocation.
  bool reg(uint16_t i, uint64_t rel, uint32_t base, uint32_t &out) {
    if (rel > uint64_t{std::numeric_limits<uint32_t>::max()} - base) {
      return fail(std::string("memory request field ") + key(i) + " = " + std::to_string(rel) +
                  " past the VGPR file");
    }
    out = static_cast<uint32_t>(base + rel);
    return true;
  }
  bool size(uint16_t i, const std::vector<uint8_t> &v, size_t n) {
    return v.size() == n ||
           fail(std::string("memory request field ") + key(i) + " has " +
                std::to_string(v.size()) + " bytes, expected " + std::to_string(n));
  }
};

template <typename T, size_t N>
void lanes(const std::vector<uint8_t> &v, size_t w, std::array<T, N> &out) {
  for (size_t l = 0; l < N; ++l) {
    out[l] = static_cast<T>(le(v, l * w, w));
  }
}

bool fill_vector(amd::VectorMemState &d, const wire::MemRecord &m, uint32_t base,
                 std::string &why) {
  Fill f{wire::kVectorMemFields, why};
  for (const wire::MemField &x : m.fields) {
    const std::vector<uint8_t> &v = x.value;
    const uint16_t i = x.field;
    switch (i) {
    case V("lane_mask"): d.lane_mask = le(v, 0, 8); break;
    case V("block_dword_mask"): d.block_dword_mask = static_cast<uint32_t>(le(v, 0, 4)); break;
    case V("is_block_transfer"): f.flag(i, v[0], d.is_block_transfer); break;
    case V("exec_mask"): d.exec_mask = le(v, 0, 8); break;
    case V("wf_size"): f.fit(i, le(v, 0, 8), d.wf_size); break;
    case V("dst_reg_base"): f.reg(i, le(v, 0, 8), base, d.dst_reg_base); break;
    case V("elem_size"): f.fit(i, le(v, 0, 8), d.elem_size); break;
    case V("num_elems"): f.fit(i, le(v, 0, 8), d.num_elems); break;
    case V("is_load"): f.flag(i, v[0], d.is_load); break;
    case V("mtype"): f.fit(i, le(v, 0, 8), d.mtype, 4); break;
    case V("wait_counter_type"): f.fit(i, le(v, 0, 8), d.wait_counter_type, 11); break;
    case V("flat_local_lane_mask"): d.flat_local_lane_mask = le(v, 0, 8); break;
    case V("flat_dds_lane_mask"): d.flat_dds_lane_mask = le(v, 0, 8); break;
    case V("flat_local_oob_lane_mask"): d.flat_local_oob_lane_mask = le(v, 0, 8); break;
    case V("ds_oob_lane_mask"): d.ds_oob_lane_mask = le(v, 0, 8); break;
    case V("ds2_oob_lane_mask"): d.ds2_oob_lane_mask = le(v, 0, 8); break;
    case V("flat_memory_violation"): f.flag(i, v[0], d.flat_memory_violation); break;
    case V("flat_aperture_offset"): {
      const auto o = static_cast<int64_t>(le(v, 0, 8));
      if (o < std::numeric_limits<int32_t>::min() || o > std::numeric_limits<int32_t>::max()) {
        f.fail("memory request field flat_aperture_offset does not fit its member");
      }
      d.flat_aperture_offset = static_cast<int32_t>(o);
      break;
    }
    case V("flat_local_allocation_end"):
      d.flat_local_allocation_end =
          v.empty() ? std::nullopt : std::optional<uint64_t>(le(v, 0, 8));
      break;
    case V("lds_allocation"):
      if (v.empty()) {
        d.lds_allocation.reset();
      } else {
        d.lds_allocation = amd::LdsAllocationRange{static_cast<uint32_t>(le(v, 0, 4)), le(v, 4, 8)};
      }
      break;
    case V("gds"): f.flag(i, v[0], d.gds); break;
    case V("gds_addresses_normalized"): f.flag(i, v[0], d.gds_addresses_normalized); break;
    case V("ds_memviol"): f.flag(i, v[0], d.ds_memviol); break;
    case V("gds_register"):
      if (v.empty()) {
        d.gds_register.reset();
      } else {
        amd::VectorMemoryFields::GdsRegisterAccess g{};
        g.operand = static_cast<uint32_t>(le(v, 0, 4));
        f.fit(i, le(v, 4, 8), g.logical_wave);
        f.fit(i, le(v, 12, 8), g.index);
        f.fit(i, le(v, 20, 8), g.flags);
        f.fit(i, le(v, 28, 8), g.crawler_increment);
        f.flag(i, v[36], g.ordered);
        f.flag(i, v[37], g.subtract);
        d.gds_register = g;
      }
      break;
    case V("buffer_tfe"): f.flag(i, v[0], d.buffer_tfe); break;
    case V("non_temporal"): f.flag(i, v[0], d.non_temporal); break;
    case V("request_force_l1_bypass"): f.flag(i, v[0], d.request_force_l1_bypass); break;
    case V("sign_extend"): f.flag(i, v[0], d.sign_extend); break;
    case V("buffer_format"): d.buffer_format = static_cast<uint32_t>(le(v, 0, 4)); break;
    case V("decoded_buffer_format"): {
      // widths: u32 count (4) and a u64 per channel; number: u64.
      if (!f.size(i, v, 4 + 4 * 8 + 8) || le(v, 0, 4) != 4) {
        f.fail("memory request field decoded_buffer_format: not four channel widths");
        break;
      }
      for (size_t c = 0; c < 4; ++c) {
        f.fit(i, le(v, 4 + 8 * c, 8), d.decoded_buffer_format.widths[c]);
      }
      f.fit(i, le(v, 36, 8), d.decoded_buffer_format.number, 6);
      break;
    }
    case V("buffer_format_encoding"): f.fit(i, le(v, 0, 8), d.buffer_format_encoding, 3); break;
    case V("buffer_selectors"): d.buffer_selectors = static_cast<uint32_t>(le(v, 0, 4)); break;
    case V("buffer_components"): f.fit(i, le(v, 0, 8), d.buffer_components); break;
    case V("buffer_d16"): f.flag(i, v[0], d.buffer_d16); break;
    case V("check_texel_residency"): f.flag(i, v[0], d.check_texel_residency); break;
    case V("image_store_component_mask"):
      d.image_store_component_mask = static_cast<uint32_t>(le(v, 0, 4));
      break;
    case V("image_srgb"): f.flag(i, v[0], d.image_srgb); break;
    case V("image_bc_format"):
      if (v[0]) {
        f.fail("memory request field image_bc_format: the block format is not in the record");
      }
      break;
    case V("image_sampling"): f.flag(i, v[0], d.image_sampling); break;
    case V("scratch_swizzle"): f.flag(i, v[0], d.scratch_swizzle); break;
    case V("requires_scratch_backing"): f.flag(i, v[0], d.requires_scratch_backing); break;
    case V("scratch_lane_mask"): d.scratch_lane_mask = le(v, 0, 8); break;
    case V("scratch_addr_stride"): f.fit(i, le(v, 0, 8), d.scratch_addr_stride); break;
    case V("scratch_swizzle_unit"): f.fit(i, le(v, 0, 8), d.scratch_swizzle_unit); break;
    case V("scratch_addr_base_offset"): f.fit(i, le(v, 0, 8), d.scratch_addr_base_offset); break;
    case V("d16_hi"): f.flag(i, v[0], d.d16_hi); break;
    case V("d16_lo"): f.flag(i, v[0], d.d16_lo); break;
    case V("atomic_op"): d.atomic_op = static_cast<amd::AtomicOp>(v[0]); break;
    case V("packed_denorm_mode"): f.fit(i, le(v, 0, 8), d.packed_denorm_mode); break;
    case V("atomic_denorm_mode"): f.fit(i, le(v, 0, 8), d.atomic_denorm_mode); break;
    case V("atomic_lds_denorm_mode"): f.fit(i, le(v, 0, 8), d.atomic_lds_denorm_mode); break;
    case V("atomic_legacy_minmax"): f.flag(i, v[0], d.atomic_legacy_minmax); break;
    case V("atomic_minmax_snan_wins"): f.flag(i, v[0], d.atomic_minmax_snan_wins); break;
    case V("atomic_source_nan_first"): f.flag(i, v[0], d.atomic_source_nan_first); break;
    case V("lds_dword_extend"): f.flag(i, v[0], d.lds_dword_extend); break;
    case V("lds_dst"): f.flag(i, v[0], d.lds_dst); break;
    case V("lds_base"): d.lds_base = static_cast<uint32_t>(le(v, 0, 4)); break;
    case V("lds_src"): f.flag(i, v[0], d.lds_src); break;
    case V("lds_per_lane_addr"): f.flag(i, v[0], d.lds_per_lane_addr); break;
    case V("cluster_multicast"): f.flag(i, v[0], d.cluster_multicast); break;
    case V("cluster_mcast_mask"): d.cluster_mcast_mask = static_cast<uint32_t>(le(v, 0, 4)); break;
    case V("wg_id"): f.fit(i, le(v, 0, 8), d.wg_id); break;
    case V("wf_id"): f.fit(i, le(v, 0, 8), d.wf_id); break;
    case V("transpose"): f.fit(i, le(v, 0, 8), d.transpose); break;
    case V("lds_stack_inputs"): f.fit(i, le(v, 0, 8), d.lds_stack_inputs); break;
    case V("lds_stack_size"): f.fit(i, le(v, 0, 8), d.lds_stack_size); break;
    case V("lds_stack_flags"): f.fit(i, le(v, 0, 8), d.lds_stack_flags); break;
    case V("gds_m0"):
      d.gds_m0 = v.empty() ? std::nullopt
                           : std::optional<uint32_t>(static_cast<uint32_t>(le(v, 0, 4)));
      break;
    case V("ordered_count"):
      if (v.empty()) {
        d.ordered_count.reset();
      } else {
        amd::VectorMemoryFields::OrderedCount o{};
        o.result_lanes = le(v, 0, 8);
        o.address = static_cast<uint32_t>(le(v, 8, 4));
        o.value = static_cast<uint32_t>(le(v, 12, 4));
        f.flag(i, v[16], o.exchange);
        f.flag(i, v[17], o.release);
        d.ordered_count = o;
      }
      break;
    case V("ds_src2"): f.flag(i, v[0], d.ds_src2); break;
    case V("ds2_active"): f.flag(i, v[0], d.ds2_active); break;
    case V("ds2_dst_reg_base"): f.reg(i, le(v, 0, 8), base, d.ds2_dst_reg_base); break;
    case V("address_range_violation_lanes"):
      d.address_range_violation_lanes = le(v, 0, 8);
      break;
    case V("per_lane_addr"): lanes(v, 8, d.per_lane_addr); break;
    case V("image_bc_texels"): lanes(v, 1, d.image_bc_texels); break;
    case V("per_lane_lds_addr"): lanes(v, 4, d.per_lane_lds_addr); break;
    case V("per_lane_lds_src_bytes"): lanes(v, 1, d.per_lane_lds_src_bytes); break;
    case V("ds2_per_lane_addr"): lanes(v, 8, d.ds2_per_lane_addr); break;
    case V("element_lane_masks"):
      d.element_lane_masks.assign(v.size() / 8, 0);
      for (size_t k = 0; k < v.size() / 8; ++k) {
        d.element_lane_masks[k] = le(v, 8 * k, 8);
      }
      break;
    case V("aux_state"):
      if (!v.empty()) {
        f.fail("memory request field aux_state: auxiliary request state is not in the record");
      }
      break;
    case V("store_data"): d.store_data.assign(v.begin(), v.end()); break;
    case V("ds2_store_data"): d.ds2_store_data.assign(v.begin(), v.end()); break;
    default:
      f.fail(std::string("memory request field ") + f.key(i) + " cannot be applied");
    }
  }
  return f.ok;
}

bool fill_scalar(amd::ScalarMemState &d, const wire::MemRecord &m, std::string &why) {
  Fill f{wire::kScalarMemFields, why};
  for (const wire::MemField &x : m.fields) {
    const std::vector<uint8_t> &v = x.value;
    const uint16_t i = x.field;
    switch (i) {
    case S("addr"): d.addr = le(v, 0, 8); break;
    case S("request_force_l1_bypass"): f.flag(i, v[0], d.request_force_l1_bypass); break;
    case S("translation_probe"): f.flag(i, v[0], d.translation_probe); break;
    case S("memviol"): f.flag(i, v[0], d.memviol); break;
    case S("dst_register"):
      f.fit(i, le(v, 0, 8), d.dst_register.storage, 6);
      f.fit(i, le(v, 8, 8), d.dst_register.index);
      f.fit(i, le(v, 16, 8), d.dst_register.width);
      break;
    case S("num_dwords"): f.fit(i, le(v, 0, 8), d.num_dwords); break;
    case S("elem_size"): f.fit(i, le(v, 0, 8), d.elem_size); break;
    case S("sign_extend"): f.flag(i, v[0], d.sign_extend); break;
    case S("is_load"): f.flag(i, v[0], d.is_load); break;
    case S("atomic_op"): d.atomic_op = static_cast<amd::AtomicOp>(v[0]); break;
    case S("mtype"): f.fit(i, le(v, 0, 8), d.mtype, 4); break;
    case S("wait_counter_type"): f.fit(i, le(v, 0, 8), d.wait_counter_type, 11); break;
    case S("load_dword_mask"): f.fit(i, le(v, 0, 4), d.load_dword_mask); break;
    case S("store_data"):
      for (size_t k = 0; k < 16; ++k) {
        d.store_data[k] = static_cast<uint32_t>(le(v, 4 * k, 4));
      }
      break;
    default:
      f.fail(std::string("memory request field ") + f.key(i) + " cannot be applied");
    }
  }
  return f.ok;
}

// ---------------------------------------------------------------------------------------------
// State -> fields

// The fields of a state in schema order; each value's encoding must be its field's (a mismatch is
// a bug in this file and aborts).
struct Fields {
  const wire::MemFieldInfo *schema;
  std::vector<wire::MemField> out;

  void add(uint16_t i, uint8_t enc, std::vector<uint8_t> v) {
    if (schema[i].enc != enc || !schema[i].exact ||
        !wire::mem_value_ok(schema[i], v.data(), static_cast<uint32_t>(v.size()))) {
      std::fprintf(stderr, "rjisa: memory request field %s encoded wrongly\n", schema[i].key);
      std::abort();
    }
    out.push_back({i, enc, std::move(v)});
  }
  void u64(uint16_t i, uint64_t x) {
    std::vector<uint8_t> b;
    put(b, x, 8);
    add(i, wire::kEncU64, std::move(b));
  }
  void i64(uint16_t i, int64_t x) {
    std::vector<uint8_t> b;
    put(b, static_cast<uint64_t>(x), 8);
    add(i, wire::kEncI64, std::move(b));
  }
  void u32(uint16_t i, uint32_t x) {
    std::vector<uint8_t> b;
    put(b, x, 4);
    add(i, wire::kEncU32, std::move(b));
  }
  void flag(uint16_t i, bool x) { add(i, wire::kEncBool, {static_cast<uint8_t>(x ? 1 : 0)}); }
  template <typename T, size_t N> void lanes(uint16_t i, uint8_t enc, const std::array<T, N> &a) {
    std::vector<uint8_t> b;
    for (const T &x : a) {
      put(b, static_cast<uint64_t>(x), sizeof(T));
    }
    add(i, enc, std::move(b));
  }
};

std::vector<wire::MemField> vector_fields(const amd::VectorMemState &d) {
  Fields f{wire::kVectorMemFields, {}};
  f.u64(V("lane_mask"), d.lane_mask);
  f.u32(V("block_dword_mask"), d.block_dword_mask);
  f.flag(V("is_block_transfer"), d.is_block_transfer);
  f.u64(V("exec_mask"), d.exec_mask);
  f.u64(V("wf_size"), d.wf_size);
  f.u64(V("dst_reg_base"), d.dst_reg_base);
  f.u64(V("elem_size"), d.elem_size);
  f.u64(V("num_elems"), d.num_elems);
  f.flag(V("is_load"), d.is_load);
  f.u64(V("mtype"), static_cast<uint64_t>(d.mtype));
  f.u64(V("wait_counter_type"), static_cast<uint64_t>(d.wait_counter_type));
  f.u64(V("flat_local_lane_mask"), d.flat_local_lane_mask);
  f.u64(V("flat_dds_lane_mask"), d.flat_dds_lane_mask);
  f.u64(V("flat_local_oob_lane_mask"), d.flat_local_oob_lane_mask);
  f.u64(V("ds_oob_lane_mask"), d.ds_oob_lane_mask);
  f.u64(V("ds2_oob_lane_mask"), d.ds2_oob_lane_mask);
  f.flag(V("flat_memory_violation"), d.flat_memory_violation);
  f.i64(V("flat_aperture_offset"), d.flat_aperture_offset);
  {
    std::vector<uint8_t> b;
    if (d.flat_local_allocation_end) {
      put(b, *d.flat_local_allocation_end, 8);
    }
    f.add(V("flat_local_allocation_end"), wire::kEncOptU64, std::move(b));
  }
  {
    std::vector<uint8_t> b;
    if (d.lds_allocation) {
      put(b, d.lds_allocation->begin, 4);
      put(b, d.lds_allocation->end, 8);
    }
    f.add(V("lds_allocation"), wire::kEncObject, std::move(b));
  }
  f.flag(V("gds"), d.gds);
  f.flag(V("gds_addresses_normalized"), d.gds_addresses_normalized);
  f.flag(V("ds_memviol"), d.ds_memviol);
  {
    std::vector<uint8_t> b;
    if (d.gds_register) {
      const auto &g = *d.gds_register;
      put(b, g.operand, 4);
      put(b, g.logical_wave, 8);
      put(b, g.index, 8);
      put(b, g.flags, 8);
      put(b, g.crawler_increment, 8);
      put(b, g.ordered, 1);
      put(b, g.subtract, 1);
    }
    f.add(V("gds_register"), wire::kEncObject, std::move(b));
  }
  f.flag(V("buffer_tfe"), d.buffer_tfe);
  f.flag(V("non_temporal"), d.non_temporal);
  f.flag(V("request_force_l1_bypass"), d.request_force_l1_bypass);
  f.flag(V("sign_extend"), d.sign_extend);
  f.u32(V("buffer_format"), d.buffer_format);
  {
    std::vector<uint8_t> b;
    put(b, 4, 4);
    for (uint32_t w : d.decoded_buffer_format.widths) {
      put(b, w, 8);
    }
    put(b, static_cast<uint64_t>(d.decoded_buffer_format.number), 8);
    f.add(V("decoded_buffer_format"), wire::kEncObject, std::move(b));
  }
  f.u64(V("buffer_format_encoding"), static_cast<uint64_t>(d.buffer_format_encoding));
  f.u32(V("buffer_selectors"), d.buffer_selectors);
  f.u64(V("buffer_components"), d.buffer_components);
  f.flag(V("buffer_d16"), d.buffer_d16);
  f.flag(V("check_texel_residency"), d.check_texel_residency);
  f.u32(V("image_store_component_mask"), d.image_store_component_mask);
  f.flag(V("image_srgb"), d.image_srgb);
  f.flag(V("image_bc_format"), d.image_bc_format.has_value());
  f.flag(V("image_sampling"), d.image_sampling);
  f.flag(V("scratch_swizzle"), d.scratch_swizzle);
  f.flag(V("requires_scratch_backing"), d.requires_scratch_backing);
  f.u64(V("scratch_lane_mask"), d.scratch_lane_mask);
  f.u64(V("scratch_addr_stride"), d.scratch_addr_stride);
  f.u64(V("scratch_swizzle_unit"), d.scratch_swizzle_unit);
  f.u64(V("scratch_addr_base_offset"), d.scratch_addr_base_offset);
  f.flag(V("d16_hi"), d.d16_hi);
  f.flag(V("d16_lo"), d.d16_lo);
  f.add(V("atomic_op"), wire::kEncAtomicOp, {static_cast<uint8_t>(d.atomic_op)});
  f.u64(V("packed_denorm_mode"), d.packed_denorm_mode);
  f.u64(V("atomic_denorm_mode"), d.atomic_denorm_mode);
  f.u64(V("atomic_lds_denorm_mode"), d.atomic_lds_denorm_mode);
  f.flag(V("atomic_legacy_minmax"), d.atomic_legacy_minmax);
  f.flag(V("atomic_minmax_snan_wins"), d.atomic_minmax_snan_wins);
  f.flag(V("atomic_source_nan_first"), d.atomic_source_nan_first);
  f.flag(V("lds_dword_extend"), d.lds_dword_extend);
  f.flag(V("lds_dst"), d.lds_dst);
  f.u32(V("lds_base"), d.lds_base);
  f.flag(V("lds_src"), d.lds_src);
  f.flag(V("lds_per_lane_addr"), d.lds_per_lane_addr);
  f.flag(V("cluster_multicast"), d.cluster_multicast);
  f.u32(V("cluster_mcast_mask"), d.cluster_mcast_mask);
  f.u64(V("wg_id"), d.wg_id);
  f.u64(V("wf_id"), d.wf_id);
  f.u64(V("transpose"), d.transpose);
  f.u64(V("lds_stack_inputs"), d.lds_stack_inputs);
  f.u64(V("lds_stack_size"), d.lds_stack_size);
  f.u64(V("lds_stack_flags"), d.lds_stack_flags);
  {
    std::vector<uint8_t> b;
    if (d.gds_m0) {
      put(b, *d.gds_m0, 4);
    }
    f.add(V("gds_m0"), wire::kEncOptU32, std::move(b));
  }
  {
    std::vector<uint8_t> b;
    if (d.ordered_count) {
      const auto &o = *d.ordered_count;
      put(b, o.result_lanes, 8);
      put(b, o.address, 4);
      put(b, o.value, 4);
      put(b, o.exchange, 1);
      put(b, o.release, 1);
    }
    f.add(V("ordered_count"), wire::kEncObject, std::move(b));
  }
  f.flag(V("ds_src2"), d.ds_src2);
  f.flag(V("ds2_active"), d.ds2_active);
  f.u64(V("ds2_dst_reg_base"), d.ds2_dst_reg_base);
  f.u64(V("address_range_violation_lanes"), d.address_range_violation_lanes);
  f.lanes(V("per_lane_addr"), wire::kEncLanes64, d.per_lane_addr);
  f.lanes(V("image_bc_texels"), wire::kEncLanes8, d.image_bc_texels);
  f.lanes(V("per_lane_lds_addr"), wire::kEncLanes32, d.per_lane_lds_addr);
  f.lanes(V("per_lane_lds_src_bytes"), wire::kEncLanes8, d.per_lane_lds_src_bytes);
  f.lanes(V("ds2_per_lane_addr"), wire::kEncLanes64, d.ds2_per_lane_addr);
  {
    std::vector<uint8_t> b;
    for (uint64_t x : d.element_lane_masks.view()) {
      put(b, x, 8);
    }
    f.add(V("element_lane_masks"), wire::kEncU64List, std::move(b));
  }
  {
    std::string names;
    auto aux = [&](bool present, const char *name) {
      if (present) {
        names += name;
        names += '\0';
      }
    };
    aux(d.texel_status != nullptr, "texel_status");
    aux(d.image_bc != nullptr, "image_bc");
    aux(d.image_status != nullptr, "image_status");
    aux(d.feedback_wait != nullptr, "feedback_wait");
    aux(d.bvh != nullptr, "bvh");
    aux(d.image_metadata != nullptr, "image_metadata");
    aux(d.graphics_sample != nullptr, "graphics_sample");
    aux(d.image_sample != nullptr, "image_sample");
    f.add(V("aux_state"), wire::kEncStrList, std::vector<uint8_t>(names.begin(), names.end()));
  }
  f.add(V("store_data"), wire::kEncBytes, d.store_data);
  f.add(V("ds2_store_data"), wire::kEncBytes, d.ds2_store_data);
  return std::move(f.out);
}

std::vector<wire::MemField> scalar_fields(const amd::ScalarMemState &d) {
  Fields f{wire::kScalarMemFields, {}};
  f.u64(S("addr"), d.addr);
  f.flag(S("request_force_l1_bypass"), d.request_force_l1_bypass);
  f.flag(S("translation_probe"), d.translation_probe);
  f.flag(S("memviol"), d.memviol);
  {
    std::vector<uint8_t> b;
    put(b, static_cast<uint64_t>(d.dst_register.storage), 8);
    put(b, d.dst_register.index, 8);
    put(b, d.dst_register.width, 8);
    f.add(S("dst_register"), wire::kEncObject, std::move(b));
  }
  f.u64(S("num_dwords"), d.num_dwords);
  f.u64(S("elem_size"), d.elem_size);
  f.flag(S("sign_extend"), d.sign_extend);
  f.flag(S("is_load"), d.is_load);
  f.add(S("atomic_op"), wire::kEncAtomicOp, {static_cast<uint8_t>(d.atomic_op)});
  f.u64(S("mtype"), static_cast<uint64_t>(d.mtype));
  f.u64(S("wait_counter_type"), static_cast<uint64_t>(d.wait_counter_type));
  f.u32(S("load_dword_mask"), d.load_dword_mask);
  {
    std::vector<uint8_t> b;
    for (uint32_t w : d.store_data) {
      put(b, w, 4);
    }
    f.add(S("store_data"), wire::kEncWords16, std::move(b));
  }
  return std::move(f.out);
}

size_t exact_count(const wire::MemFieldInfo *schema, size_t n) {
  size_t k = 0;
  for (size_t i = 0; i < n; ++i) {
    k += schema[i].exact;
  }
  return k;
}

// Bytes per lane of a 64-lane field encoding, 0 for other encodings.
size_t lane_bytes(uint8_t enc) {
  switch (enc) {
  case wire::kEncLanes64: return 8;
  case wire::kEncLanes32: return 4;
  case wire::kEncLanes8: return 1;
  default: return 0;
  }
}

} // namespace

std::unique_ptr<rj::DynamicInstState> build(const wire::MemRecord &m, uint32_t vgpr_base,
                                            rj::Instruction *inst, std::string &why) {
  if (m.kind == wire::kMemScalar) {
    std::unique_ptr<amd::ScalarMemState> d = inst ? inst->acquire_data<amd::ScalarMemState>()
                                                  : std::make_unique<amd::ScalarMemState>();
    if (!fill_scalar(*d, m, why)) {
      return nullptr;
    }
    return d;
  }
  if (m.kind == wire::kMemGlobal || m.kind == wire::kMemLocal) {
    const amd::MemPipelineTag p = m.kind == wire::kMemGlobal ? amd::GLOBAL_MEM : amd::LOCAL_MEM;
    std::unique_ptr<amd::VectorMemState> d = inst
                                                 ? inst->acquire_data<amd::VectorMemState>(p)
                                                 : std::make_unique<amd::VectorMemState>(p);
    if (!fill_vector(*d, m, vgpr_base, why)) {
      return nullptr;
    }
    return d;
  }
  why = "memory request record kind " + std::to_string(m.kind);
  return nullptr;
}

uint16_t kind_of(const rj::DynamicInstState &d) {
  switch (d.tag()) {
  case amd::SCALAR_MEM: return wire::kMemScalar;
  case amd::GLOBAL_MEM: return wire::kMemGlobal;
  case amd::LOCAL_MEM: return wire::kMemLocal;
  default: return 0;
  }
}

std::vector<wire::MemField> fields_of(const rj::DynamicInstState &d) {
  std::vector<wire::MemField> f;
  size_t want = 0;
  switch (kind_of(d)) {
  case wire::kMemScalar:
    f = scalar_fields(static_cast<const amd::ScalarMemState &>(d));
    want = exact_count(wire::kScalarMemFields, std::size(wire::kScalarMemFields));
    break;
  case wire::kMemGlobal:
  case wire::kMemLocal:
    f = vector_fields(static_cast<const amd::VectorMemState &>(d));
    want = exact_count(wire::kVectorMemFields, std::size(wire::kVectorMemFields));
    break;
  default:
    return f;
  }
  for (size_t i = 1; i < f.size(); ++i) {
    if (f[i].field <= f[i - 1].field) {
      want = SIZE_MAX;
    }
  }
  if (f.size() != want) {
    std::fprintf(stderr, "rjisa: memory request fields out of schema order\n");
    std::abort();
  }
  return f;
}

std::vector<FieldDiff> compare(const rj::DynamicInstState &lean, const rj::DynamicInstState &native) {
  std::vector<FieldDiff> out;
  const uint16_t kl = kind_of(lean), kn = kind_of(native);
  if (kl != kn || !kl) {
    out.push_back({"kind", kl, kn});
    return out;
  }
  uint64_t active = 0;
  if (kl != wire::kMemScalar) {
    active = static_cast<const amd::VectorMemState &>(lean).exec_mask |
             static_cast<const amd::VectorMemState &>(native).exec_mask;
  }
  uint32_t count = 0;
  const wire::MemFieldInfo *schema = wire::mem_schema(kl, count);
  const std::vector<wire::MemField> a = fields_of(lean), b = fields_of(native);
  for (size_t i = 0; i < a.size(); ++i) {
    const std::vector<uint8_t> &x = a[i].value, &y = b[i].value;
    if (x == y) {
      continue;
    }
    const std::string key = schema[a[i].field].key;
    if (const size_t w = lane_bytes(a[i].enc)) {
      for (size_t l = 0; l < 64; ++l) {
        if ((active >> l & 1) && le(x, l * w, w) != le(y, l * w, w)) {
          out.push_back({key + "[" + std::to_string(l) + "]", le(x, l * w, w), le(y, l * w, w)});
        }
      }
      continue;
    }
    if (x.size() != y.size()) {
      out.push_back({key + ".size", x.size(), y.size()});
      continue;
    }
    if (x.size() <= 8) {
      out.push_back({key, le(x, 0, x.size()), le(y, 0, y.size())});
      continue;
    }
    size_t o = 0;
    while (x[o] == y[o]) {
      ++o;
    }
    o -= o % 8;
    const size_t k = std::min<size_t>(8, x.size() - o);
    out.push_back({key + "[byte " + std::to_string(o) + "]", le(x, o, k), le(y, o, k)});
  }
  return out;
}

} // namespace rjisa::mem
