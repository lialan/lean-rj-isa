// SPDX-License-Identifier: MIT
#include "request.h"

#include "rocjitsu/isa/instruction.h"
#include "rocjitsu/vm/amdgpu/mem_state.h"
#include "rocjitsu/vm/plugins/memory_access_observation.h"

#include <iterator>

namespace memrec {

using namespace rocjitsu::amdgpu;

const char *atomic_op_name(unsigned op) {
  static constexpr const char *names[] = {
      "NONE", "SWAP",  "CONDXCHG32", "CMPSWAP",    "MSKOR",       "ADD",         "SUB",
      "SUB_CLAMP", "COND_SUB", "WRAP", "RSUB",     "SMIN",        "UMIN",        "SMAX",
      "UMAX", "AND",   "OR",         "XOR",        "INC",         "DEC",         "FCMPSWAP",
      "FADD", "PK_ADD_F16", "PK_ADD_BF16", "FMIN", "FMAX",        "APPEND",      "CONSUME",
      "BARRIER_ARRIVE", "ORDERED_ADD"};
  return op < std::size(names) ? names[op] : "unknown";
}

namespace {

template <typename E> std::string en(E e) { return jnum(static_cast<uint64_t>(e)); }
std::string q(const std::string &s) { return json_quote(s); }
std::string aop(AtomicOp a) { return q(atomic_op_name(static_cast<unsigned>(a))); }

template <typename T, size_t N> std::string lanes(const std::array<T, N> &a, unsigned digits) {
  return qelems(std::span<const T>(a.data(), N), digits);
}

std::string issue_info(const std::optional<MemoryIssueInfo> &i) {
  if (!i)
    return "null";
  std::string ob = "[";
  bool first = true;
  for (const MemoryCounterObligation &o : i->counter_obligations()) {
    ob += (first ? "[" : ",[") + en(o.wait_counter_type()) + "," + en(o.completion_class()) +
          "," + jnum(o.counter_increment()) + "]";
    first = false;
  }
  ob += "]";
  return object({{"obligations", ob},
                 {"exec_masked", jbool(i->exec_masked)},
                 {"counts_with_empty_exec", jbool(i->counts_with_empty_exec)}});
}

std::string lds_range(const std::optional<LdsAllocationRange> &r) {
  if (!r)
    return "null";
  return object({{"begin", qh32(r->begin)}, {"end", qh64(r->end)}});
}

std::string opt64(const std::optional<uint64_t> &v) { return v ? qh64(*v) : "null"; }
std::string opt32(const std::optional<uint32_t> &v) { return v ? qh32(*v) : "null"; }

Fields vector_fields(const VectorMemState &d) {
  Fields f;
  auto add = [&](const char *k, std::string v) { f.emplace_back(k, std::move(v)); };
  add("lane_mask", qh64(d.lane_mask));
  add("block_dword_mask", qh32(d.block_dword_mask));
  add("is_block_transfer", jbool(d.is_block_transfer));
  add("exec_mask", qh64(d.exec_mask));
  add("wf_size", jnum(d.wf_size));
  add("dst_reg_base", jnum(d.dst_reg_base));
  add("elem_size", jnum(d.elem_size));
  add("num_elems", jnum(d.num_elems));
  add("is_load", jbool(d.is_load));
  add("mtype", en(d.mtype));
  add("wait_counter_type", en(d.wait_counter_type));
  add("routed_issue_info", issue_info(d.routed_issue_info));
  add("flat_local_lane_mask", qh64(d.flat_local_lane_mask));
  add("flat_dds_lane_mask", qh64(d.flat_dds_lane_mask));
  add("flat_local_oob_lane_mask", qh64(d.flat_local_oob_lane_mask));
  add("ds_oob_lane_mask", qh64(d.ds_oob_lane_mask));
  add("ds2_oob_lane_mask", qh64(d.ds2_oob_lane_mask));
  add("flat_memory_violation", jbool(d.flat_memory_violation));
  add("flat_aperture_offset", jint(d.flat_aperture_offset));
  add("flat_local_allocation_end", opt64(d.flat_local_allocation_end));
  add("lds_allocation", lds_range(d.lds_allocation));
  add("gds", jbool(d.gds));
  add("gds_addresses_normalized", jbool(d.gds_addresses_normalized));
  add("ds_memviol", jbool(d.ds_memviol));
  if (d.gds_register) {
    const auto &g = *d.gds_register;
    add("gds_register", object({{"operand", qh32(g.operand)},
                                {"logical_wave", jnum(g.logical_wave)},
                                {"index", jnum(g.index)},
                                {"flags", jnum(g.flags)},
                                {"crawler_increment", jnum(g.crawler_increment)},
                                {"ordered", jbool(g.ordered)},
                                {"subtract", jbool(g.subtract)}}));
  } else {
    add("gds_register", "null");
  }
  add("buffer_missing_lanes", qh64(d.buffer_missing_lanes));
  add("buffer_residency_checked", jbool(d.buffer_residency_checked));
  add("buffer_tfe", jbool(d.buffer_tfe));
  add("non_temporal", jbool(d.non_temporal));
  add("request_force_l1_bypass", jbool(d.request_force_l1_bypass));
  add("sign_extend", jbool(d.sign_extend));
  add("buffer_format", qh32(d.buffer_format));
  {
    const BufferFormat &b = d.decoded_buffer_format;
    add("decoded_buffer_format",
        object({{"widths", "[" + jnum(b.widths[0]) + "," + jnum(b.widths[1]) + "," +
                               jnum(b.widths[2]) + "," + jnum(b.widths[3]) + "]"},
                {"number", en(b.number)}}));
  }
  add("buffer_format_encoding", en(d.buffer_format_encoding));
  add("buffer_selectors", qh32(d.buffer_selectors));
  add("buffer_components", jnum(d.buffer_components));
  add("buffer_d16", jbool(d.buffer_d16));
  add("check_texel_residency", jbool(d.check_texel_residency));
  add("image_store_component_mask", qh32(d.image_store_component_mask));
  add("image_srgb", jbool(d.image_srgb));
  add("image_bc_format", jbool(d.image_bc_format.has_value()));
  add("image_sampling", jbool(d.image_sampling));
  add("scratch_swizzle", jbool(d.scratch_swizzle));
  add("requires_scratch_backing", jbool(d.requires_scratch_backing));
  add("scratch_lane_mask", qh64(d.scratch_lane_mask));
  add("scratch_addr_stride", jnum(d.scratch_addr_stride));
  add("scratch_swizzle_unit", jnum(d.scratch_swizzle_unit));
  add("scratch_addr_base_offset", jnum(d.scratch_addr_base_offset));
  add("d16_hi", jbool(d.d16_hi));
  add("d16_lo", jbool(d.d16_lo));
  add("atomic_op", aop(d.atomic_op));
  add("packed_denorm_mode", jnum(d.packed_denorm_mode));
  add("atomic_denorm_mode", jnum(d.atomic_denorm_mode));
  add("atomic_lds_denorm_mode", jnum(d.atomic_lds_denorm_mode));
  add("atomic_legacy_minmax", jbool(d.atomic_legacy_minmax));
  add("atomic_minmax_snan_wins", jbool(d.atomic_minmax_snan_wins));
  add("atomic_source_nan_first", jbool(d.atomic_source_nan_first));
  add("lds_dword_extend", jbool(d.lds_dword_extend));
  add("lds_dst", jbool(d.lds_dst));
  add("lds_base", qh32(d.lds_base));
  add("lds_src", jbool(d.lds_src));
  add("lds_per_lane_addr", jbool(d.lds_per_lane_addr));
  add("cluster_multicast", jbool(d.cluster_multicast));
  add("cluster_mcast_mask", qh32(d.cluster_mcast_mask));
  add("issue_pc", qh64(d.issue_pc));
  add("wg_id", jnum(d.wg_id));
  add("wf_id", jnum(d.wf_id));
  add("transpose", jnum(d.transpose));
  add("lds_stack_inputs", jnum(d.lds_stack_inputs));
  add("lds_stack_size", jnum(d.lds_stack_size));
  add("lds_stack_flags", jnum(d.lds_stack_flags));
  add("gds_m0", opt32(d.gds_m0));
  if (d.ordered_count) {
    const auto &o = *d.ordered_count;
    add("ordered_count", object({{"result_lanes", qh64(o.result_lanes)},
                                 {"address", qh32(o.address)},
                                 {"value", qh32(o.value)},
                                 {"exchange", jbool(o.exchange)},
                                 {"release", jbool(o.release)}}));
  } else {
    add("ordered_count", "null");
  }
  add("ds_src2", jbool(d.ds_src2));
  add("ds2_active", jbool(d.ds2_active));
  add("ds2_dst_reg_base", jnum(d.ds2_dst_reg_base));
  add("address_range_violation_lanes", qh64(d.address_range_violation_lanes));
  add("per_lane_addr", lanes(d.per_lane_addr, 16));
  add("image_bc_texels", lanes(d.image_bc_texels, 2));
  add("per_lane_lds_addr", lanes(d.per_lane_lds_addr, 8));
  add("per_lane_lds_src_bytes", lanes(d.per_lane_lds_src_bytes, 2));
  add("ds2_per_lane_addr", lanes(d.ds2_per_lane_addr, 16));
  // VectorMemState members outside VectorMemoryFields.
  {
    std::string m = "[";
    const auto v = d.element_lane_masks.view();
    for (size_t i = 0; i < v.size(); ++i)
      m += (i ? "," : "") + qh64(v[i]);
    add("element_lane_masks", m + "]");
  }
  {
    std::string aux = "[";
    bool first = true;
    auto flag = [&](bool present, const char *name) {
      if (present) {
        aux += (first ? "" : ",") + q(name);
        first = false;
      }
    };
    flag(d.texel_status != nullptr, "texel_status");
    flag(d.image_bc != nullptr, "image_bc");
    flag(d.image_status != nullptr, "image_status");
    flag(d.feedback_wait != nullptr, "feedback_wait");
    flag(d.bvh != nullptr, "bvh");
    flag(d.image_metadata != nullptr, "image_metadata");
    flag(d.graphics_sample != nullptr, "graphics_sample");
    flag(d.image_sample != nullptr, "image_sample");
    add("aux_state", aux + "]");
  }
  add("response_data", qbytes(d.response_data));
  add("store_data", qbytes(d.store_data));
  add("ds2_store_data", qbytes(d.ds2_store_data));
  add("ds2_response_data", qbytes(d.ds2_response_data));
  add("translated", object({{"initialized", jbool(d.translated.initialized)},
                            {"requests", jnum(d.translated.requests.size())},
                            {"access", jbool(d.translated.access.has_value())}}));
  return f;
}

Fields scalar_fields(const ScalarMemState &d) {
  Fields f;
  auto add = [&](const char *k, std::string v) { f.emplace_back(k, std::move(v)); };
  add("addr", qh64(d.addr));
  add("request_force_l1_bypass", jbool(d.request_force_l1_bypass));
  add("translation_probe", jbool(d.translation_probe));
  add("memviol", jbool(d.memviol));
  add("dst_register", object({{"storage", en(d.dst_register.storage)},
                              {"index", jnum(d.dst_register.index)},
                              {"width", jnum(d.dst_register.width)}}));
  add("num_dwords", jnum(d.num_dwords));
  add("elem_size", jnum(d.elem_size));
  add("sign_extend", jbool(d.sign_extend));
  add("is_load", jbool(d.is_load));
  add("atomic_op", aop(d.atomic_op));
  add("mtype", en(d.mtype));
  add("wait_counter_type", en(d.wait_counter_type));
  add("load_dword_mask", qh32(d.load_dword_mask));
  add("response_data", qelems(std::span<const uint32_t>(d.response_data, 16), 8));
  add("store_data", qelems(std::span<const uint32_t>(d.store_data, 16), 8));
  add("translated", object({{"initialized", jbool(d.translated.initialized)},
                            {"requests", jnum(d.translated.requests.size())},
                            {"access", jbool(d.translated.access.has_value())}}));
  return f;
}

} // namespace

std::string request_tag(const rocjitsu::Instruction &inst) {
  const auto *data = inst.data();
  if (!data)
    return "none";
  switch (data->tag()) {
  case SCALAR_MEM:
    return "scalar";
  case GLOBAL_MEM:
    return "global";
  case LOCAL_MEM:
    return "local";
  default:
    return "other";
  }
}

Fields request_fields(const rocjitsu::Instruction &inst) {
  const std::string tag = request_tag(inst);
  if (tag == "scalar")
    return scalar_fields(*inst.data_as<ScalarMemState>());
  if (tag == "global" || tag == "local")
    return vector_fields(*inst.data_as<VectorMemState>());
  return {};
}

Fields observation_fields(const MemoryAccessObservation &a) {
  Fields f;
  auto add = [&](const char *k, std::string v) { f.emplace_back(k, std::move(v)); };
  add("mnemonic", q(std::string(a.mnemonic)));
  add("operation", en(a.operation));
  add("addressing", en(a.addressing));
  add("pc", qh64(a.pc));
  add("process_id", jnum(a.process_id));
  add("wavefront_id", jnum(a.wavefront_id));
  add("route", q(memory_route_name(a.route)));
  add("decoded_space", q(decoded_memory_space_name(a.decoded_space)));
  add("normalized_to_local", jbool(a.normalized_to_local));
  add("is_load", jbool(a.is_load));
  add("atomic_op", aop(a.atomic_op));
  add("mtype", en(a.mtype));
  add("wait_counter", en(a.wait_counter));
  add("wavefront_size", jnum(a.wavefront_size));
  add("element_size_bytes", jnum(a.element_size_bytes));
  add("elements_per_lane", jnum(a.elements_per_lane));
  add("active_lane_mask", qh64(a.active_lane_mask));
  add("architectural_exec_lane_mask", qh64(a.architectural_exec_lane_mask));
  add("valid_lane_mask", qh64(a.valid_lane_mask));
  add("request_lane_mask", qh64(a.request_lane_mask));
  add("ordered_count_result_lane_mask", opt64(a.ordered_count_result_lane_mask));
  add("scratch_lane_mask", qh64(a.scratch_lane_mask));
  add("flat_local_lane_mask", qh64(a.flat_local_lane_mask));
  add("flat_dds_lane_mask", qh64(a.flat_dds_lane_mask));
  add("flat_local_oob_lane_mask", qh64(a.flat_local_oob_lane_mask));
  add("flat_local_allocation_end", opt64(a.flat_local_allocation_end));
  add("scratch_element_stride_bytes", jnum(a.scratch_element_stride_bytes));
  add("non_temporal", jbool(a.non_temporal));
  add("force_l1_bypass", jbool(a.force_l1_bypass));
  add("lds_destination", jbool(a.lds_destination));
  add("addresses", qelems(a.addresses, 16));
  add("pre_routing_addresses", qelems(a.pre_routing_addresses, 16));
  {
    std::string m = "[";
    for (size_t i = 0; i < a.element_lane_masks.size(); ++i)
      m += (i ? "," : "") + qh64(a.element_lane_masks[i]);
    add("element_lane_masks", m + "]");
  }
  add("secondary_addresses", qelems(a.secondary_addresses, 16));
  add("image_sample_footprints", jnum(a.image_sample_footprints.size()));
  add("lds_allocation", lds_range(a.lds_allocation));
  add("lds_source_addresses", qelems(a.lds_source_addresses, 8));
  add("ds_suppressed_lanes", qh64(a.ds_suppressed_lanes));
  add("ds2_suppressed_lanes", qh64(a.ds2_suppressed_lanes));
  return f;
}

} // namespace memrec
