// SPDX-License-Identifier: MIT
#include "harness.h"

#include "rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend.h"
#include "rocjitsu/isa/arch/amdgpu/shared/wait_counter.h"
#include "rocjitsu/isa/instruction.h"
#include "rocjitsu/vm/amdgpu/cluster_lds_multicast.h"
#include "rocjitsu/vm/amdgpu/compute_unit.h"
#include "rocjitsu/vm/amdgpu/gpu_memory.h"
#include "rocjitsu/vm/amdgpu/gpu_vm.h"
#include "rocjitsu/vm/amdgpu/l2_cache.h"
#include "rocjitsu/vm/amdgpu/lds.h"
#include "rocjitsu/vm/amdgpu/wavefront.h"
#include "rocjitsu/vm/plugins/execution_plugin.h"
#include "rocjitsu/vm/plugins/execution_plugin_group.h"
#include "rj_cpu/rj_cpu.h"
#include "util/diagnostic.h"

#include <cstdio>
#include <cstring>
#include <optional>
#include <span>

namespace regionrec5 {

using namespace rocjitsu;
using amdgpu::ComputeUnitCore;
using amdgpu::Wavefront;

void fill_background(FullState &s, uint64_t seed) {
  for (unsigned i = 0; i < kSgprBlock; ++i)
    s.sgpr[i] = background(seed, i);
  for (unsigned i = 0; i < 16; ++i)
    s.ttmp[i] = background(seed, 0x100 + i);
  for (unsigned r = 0; r < kVgprBlock; ++r)
    for (unsigned l = 0; l < kLanes; ++l)
      s.v(r, l) = background(seed, 0x10000 + uint64_t{r} * kLanes + l);
}

const char *exec_error_name(unsigned e) {
  static constexpr const char *names[] = {
      "none",          "invalidInstructionEncoding", "unsupportedOperandValue",
      "missingExecutionBackend", "invalidRegisterAccess", "unimplementedInstruction",
      "decodeFailure", "illegalInstruction",         "pluginFailure",
      "gwsFailure"};
  return e < std::size(names) ? names[e] : "unknown";
}
const char *run_state_name(unsigned s) {
  static constexpr const char *names[] = {"halted",  "running",    "waitcnt",   "vmRetry",
                                          "barrier", "gwsWait",    "ending",    "exportWait",
                                          "paramWait", "memoryTrap"};
  return s < std::size(names) ? names[s] : "unknown";
}
const char *end_reason_name(unsigned s) {
  static constexpr const char *names[] = {"none", "normal", "saved", "orderedPsDone"};
  return s < std::size(names) ? names[s] : "unknown";
}

namespace {

std::string h32(uint32_t v) {
  char b[16];
  std::snprintf(b, sizeof b, "0x%08x", v);
  return b;
}
std::string q(const std::string &s) { return "\"" + s + "\""; }
std::string elems(std::span<const uint64_t> a, unsigned digits) {
  std::string o = "\"";
  char b[24];
  for (uint64_t v : a) {
    std::snprintf(b, sizeof b, "%0*llx", static_cast<int>(digits),
                  static_cast<unsigned long long>(v));
    o += b;
  }
  return o + "\"";
}
std::string elems32(std::span<const uint32_t> a) {
  std::string o = "\"";
  char b[16];
  for (uint32_t v : a) {
    std::snprintf(b, sizeof b, "%08x", v);
    o += b;
  }
  return o + "\"";
}
std::string bytes_hex(std::span<const uint8_t> b) {
  static const char *d = "0123456789abcdef";
  std::string o = "\"";
  for (uint8_t x : b) {
    o += d[x >> 4];
    o += d[x & 15];
  }
  return o + "\"";
}
std::string object(const Fields &kv) {
  std::string o = "{";
  bool first = true;
  for (const auto &[k, v] : kv) {
    o += (first ? "\"" : ",\"") + k + "\":" + v;
    first = false;
  }
  return o + "}";
}

FullState capture(const ComputeUnitCore &cu, const Wavefront &wf, uint32_t sb, uint32_t vb) {
  FullState s;
  s.f.pc = wf.pc;
  s.f.exec = wf.exec_raw();
  s.f.vcc = wf.vcc();
  s.f.m0 = wf.m0();
  s.f.status = wf.status_raw();
  s.f.mode = wf.mode_raw();
  s.f.trapsts = wf.trapsts();
  s.f.flat_scratch = wf.scratch_base();
  s.f.vgpr_write_mask = wf.vgpr_write_mask();
  s.f.trap_ctrl = wf.gfx12_trap_ctrl_raw();
  s.f.excp_flag_user_extra = wf.gfx12_excp_flag_user_extra_raw();
  s.f.xnack_state_priv = wf.gfx1250_xnack_state_priv_raw();
  s.f.xnack_mask = wf.gfx1250_xnack_mask_raw();
  s.f.sched_mode = wf.wave_sched_mode_raw();
  for (unsigned i = 0; i < 16; ++i)
    s.ttmp[i] = wf.ttmp(i);
  for (unsigned i = 0; i < kSgprBlock; ++i)
    s.sgpr[i] = cu.read_sgpr_storage(sb + i);
  cu.copy_raw_vgprs_to(vb, kVgprBlock,
                       std::span<std::byte>(reinterpret_cast<std::byte *>(s.vgpr.data()),
                                            s.vgpr.size() * sizeof(uint32_t)));
  WaveMisc &w = s.w;
  w.run = static_cast<uint8_t>(wf.state());
  w.sleep_cycles = wf.sleep_cycles();
  const auto &c = wf.wait_counters();
  w.wait = {c.vmcnt, c.lgkmcnt, c.expcnt, c.vscnt, c.dscnt,
            c.kmcnt, c.tensorcnt, c.asynccnt, c.samplecnt, c.bvhcnt};
  const auto &t = wf.wait_target();
  w.wait_target = {t.vmcnt, t.lgkmcnt, t.expcnt, t.vscnt, t.dscnt,
                   t.kmcnt, t.tensorcnt, t.asynccnt, t.samplecnt, t.bvhcnt};
  w.in_trap_handler = wf.in_trap_handler();
  w.trap_id = wf.trap_id();
  w.trap_saved_status = wf.trap_saved_status();
  w.trap_saved_exec = wf.trap_saved_exec();
  w.pending_alu = wf.pending_alu_causes();
  w.end_reason = static_cast<uint8_t>(wf.end_reason());
  w.self_halted = wf.self_halted();
  w.debug_halted = wf.debug_halted();
  w.trap_interrupt_sent = wf.trap_interrupt_sent();
  w.debug_single_step = wf.debug_single_step();
  w.setreg_msb_hazard = wf.setreg_vgpr_msb_hazard();
  return s;
}

void load(ComputeUnitCore &cu, Wavefront &wf, const FullState &s, uint32_t sb, uint32_t vb) {
  wf.set_in_trap_handler(s.w.in_trap_handler);
  wf.pc = s.f.pc;
  wf.set_exec_raw(s.f.exec);
  wf.set_vcc_raw(s.f.vcc);
  wf.set_m0(s.f.m0);
  wf.set_mode_raw(s.f.mode); // also sets the VGPR-MSB banks (MODE[19:12])
  wf.set_status_raw(s.f.status);
  wf.set_trapsts(s.f.trapsts);
  wf.set_scratch_base(s.f.flat_scratch);
  wf.set_vgpr_write_mask(s.f.vgpr_write_mask);
  wf.set_gfx12_trap_ctrl_raw(s.f.trap_ctrl);
  wf.set_gfx12_excp_flag_user_extra_raw(s.f.excp_flag_user_extra);
  wf.set_gfx1250_xnack_state_priv_raw(s.f.xnack_state_priv);
  wf.set_gfx1250_xnack_mask_raw(s.f.xnack_mask);
  wf.set_wave_sched_mode_raw(s.f.sched_mode);
  if (s.w.setreg_msb_hazard)
    wf.arm_setreg_vgpr_msb_hazard();
  else
    wf.clear_setreg_vgpr_msb_hazard();
  for (unsigned i = 0; i < 16; ++i)
    wf.set_ttmp(i, s.ttmp[i]);
  for (unsigned i = 0; i < kSgprBlock; ++i)
    cu.write_sgpr(sb + i, s.sgpr[i]);
  for (unsigned r = 0; r < kVgprBlock; ++r)
    std::memcpy(cu.raw_vgpr_data(vb + r), &s.vgpr[size_t{r} * kLanes], kLanes * sizeof(uint32_t));
  wf.set_sleep_cycles(s.w.sleep_cycles);
  wf.set_trap_id(s.w.trap_id);
  wf.set_trap_saved_status(s.w.trap_saved_status);
  wf.set_trap_saved_exec(s.w.trap_saved_exec);
  wf.set_self_halted(s.w.self_halted);
  wf.set_trap_interrupt_sent(s.w.trap_interrupt_sent);
  wf.set_debug_single_step(s.w.debug_single_step);
  wf.set_debug_halted(s.w.debug_halted);
  // Outstanding counters of the pre-state (operations the region does not own).
  auto &c = wf.wait_counters();
  c.vmcnt = s.w.wait[0];
  c.lgkmcnt = s.w.wait[1];
  c.expcnt = s.w.wait[2];
  c.vscnt = s.w.wait[3];
  c.dscnt = s.w.wait[4];
  c.kmcnt = s.w.wait[5];
  c.tensorcnt = s.w.wait[6];
  c.asynccnt = s.w.wait[7];
  c.samplecnt = s.w.wait[8];
  c.bvhcnt = s.w.wait[9];
}

std::string diff_states(const FullState &a, const FullState &b) {
  std::string o;
  if (!(a.f == b.f))
    o += "frame ";
  if (a.ttmp != b.ttmp)
    o += "ttmp ";
  if (a.sgpr != b.sgpr)
    o += "sgpr ";
  if (a.vgpr != b.vgpr)
    o += "vgpr ";
  if (!(a.w == b.w))
    o += "misc ";
  return o;
}

amdgpu::ArithmeticSemantics semantics_of(int mode) {
  switch (mode) {
  case 0:
    return amdgpu::ArithmeticSemantics::Loose;
  case 1:
    return amdgpu::ArithmeticSemantics::BitExactBestEffort;
  case 2:
    return amdgpu::ArithmeticSemantics::BitExactStrict;
  case 3:
    return amdgpu::ArithmeticSemantics::BitExactStrictWithFpStatus;
  default:
    return amdgpu::ArithmeticSemantics::Compatibility;
  }
}

std::optional<amdgpu::WaitCounterType> counter_of(const std::string &n) {
  using T = amdgpu::WaitCounterType;
  static const std::pair<const char *, T> names[] = {
      {"vmcnt", T::VMCNT},         {"lgkmcnt", T::LGKMCNT},     {"expcnt", T::EXPCNT},
      {"vscnt", T::VSCNT},         {"loadcnt", T::LOADCNT},     {"storecnt", T::STORECNT},
      {"dscnt", T::DSCNT},         {"kmcnt", T::KMCNT},         {"tensorcnt", T::TENSORCNT},
      {"asynccnt", T::ASYNCCNT},   {"samplecnt", T::SAMPLECNT}, {"bvhcnt", T::BVHCNT}};
  for (const auto &[name, type] : names)
    if (n == name)
      return type;
  return std::nullopt;
}

/// Observer: executed instructions, halt/cancel snapshots and trap entries.
class Observer final : public ExecutionPlugin, public AmdgpuTrapEntryObserver {
public:
  Observer() : ExecutionPlugin("regionrec5") {}
  bool observes_hot_hooks_for_wavefront(const amdgpu::Wavefront *) const override { return true; }
  bool observes_before_execute_instruction() const override { return true; }
  bool observes_after_execute_instruction() const override { return false; }
  bool observes_async_instruction_issued() const override { return false; }
  bool observes_memory_instruction_routing() const override { return false; }
  bool observes_vgpr_reads() const override { return false; }
  bool observes_vgpr_writes() const override { return false; }
  bool observes_scalar_register_writes() const override { return false; }
  bool observes_sgpr_reads() const override { return false; }

  void onAmdgpuBeforeExecuteInstruction(uint64_t pc, const Instruction &inst,
                                        amdgpu::Wavefront &) override {
    executed.push_back({step, pc, std::string(inst.mnemonic())});
  }
  void onAmdgpuWavefrontHalted(amdgpu::Wavefront &wf) override { snap(wf, halted); }
  void onAmdgpuWavefrontCancelled(amdgpu::Wavefront &wf) override { snap(wf, cancelled); }
  void onAmdgpuTrapEntered(amdgpu::Wavefront &) override { ++traps; }

  const ComputeUnitCore *cu = nullptr;
  uint32_t sb = 0, vb = 0;
  unsigned step = 0;
  std::optional<FullState> snapshot;
  unsigned snap_error = 0;
  std::string snap_detail;
  bool halted = false, cancelled = false;
  unsigned traps = 0;
  std::vector<Executed> executed;

private:
  void snap(amdgpu::Wavefront &wf, bool &flag) {
    flag = true;
    if (cu && !snapshot) {
      snapshot = capture(*cu, wf, sb, vb);
      snap_error = static_cast<unsigned>(wf.instruction_execution_error());
      const char *why = wf.instruction_execution_error_detail();
      snap_detail = why ? why : "";
    }
  }
};

/// The cluster's multicast engine: every submitted transaction is held (Deferred) with its
/// completion until a delivery step (the gfx1250 O1 memory recorder's GateEngine).
class HoldEngine final : public amdgpu::ClusterLdsMulticastEngine {
public:
  struct Held {
    amdgpu::ClusterLdsMulticastTransaction txn;
    amdgpu::ClusterLdsMulticastCompletion complete;
  };
  amdgpu::ClusterLdsMulticastResult submit(amdgpu::ClusterLdsMulticastTransaction txn,
                                           amdgpu::ClusterLdsMulticastCompletion complete) override {
    if (record)
      record->push_back(txn_fields(txn, static_cast<bool>(complete)));
    held.push_back({std::move(txn), std::move(complete)});
    return amdgpu::ClusterLdsMulticastResult::Deferred;
  }
  std::vector<Held> held;
  std::vector<Fields> *record = nullptr;
  const ComputeUnitCore *self = nullptr;

private:
  Fields txn_fields(const amdgpu::ClusterLdsMulticastTransaction &t, bool has_completion) const {
    std::string targets = "[";
    for (size_t i = 0; i < t.targets.size(); ++i) {
      const auto &g = t.targets[i];
      targets += (i ? "," : "") +
                 object({{"cu", q(g.cu == nullptr ? "none" : g.cu == self ? "self" : "other")},
                         {"wg_id", std::to_string(g.wg_id)},
                         {"lds_base", q(h32(g.lds_base))},
                         {"cluster_rank", std::to_string(g.cluster_rank)}});
    }
    targets += "]";
    char lm[24];
    std::snprintf(lm, sizeof lm, "0x%016llx", static_cast<unsigned long long>(t.lane_mask));
    return {{"dispatch_id", std::to_string(t.dispatch_id)},
            {"source_wg_id", std::to_string(t.source_wg_id)},
            {"source_cluster_rank", std::to_string(t.source_cluster_rank)},
            {"source_lds_base", q(h32(t.source_lds_base))},
            {"mcast_mask", q(h32(t.mcast_mask))},
            {"source_rank_selected",
             amdgpu::cluster_lds_source_rank_selected(t) ? "true" : "false"},
            {"wait_counter_type", std::to_string(static_cast<unsigned>(t.wait_counter_type))},
            {"bytes_per_lane", std::to_string(t.bytes_per_lane)},
            {"wf_size", std::to_string(t.wf_size)},
            {"lane_mask", q(lm)},
            {"per_lane_addr", t.per_lane_addr ? "true" : "false"},
            {"per_lane_global_addr",
             elems(std::span<const uint64_t>(t.per_lane_global_addr.data(), 64), 16)},
            {"per_lane_lds_addr",
             elems32(std::span<const uint32_t>(t.per_lane_lds_addr.data(), 64))},
            {"payload", bytes_hex(t.payload)},
            {"targets", targets},
            {"completion", has_completion ? "true" : "false"}};
  }
};

/// Deliver one held transaction as ImmediateClusterLdsMulticastEngine writes it (the issuing
/// participant's own target only); returns the LDS bytes written.
unsigned deliver(const amdgpu::ClusterLdsMulticastTransaction &txn) {
  if (!amdgpu::cluster_lds_source_rank_selected(txn))
    return 0;
  unsigned written = 0;
  for (const auto &t : txn.targets) {
    if (t.wg_id != txn.source_wg_id || t.cluster_rank != txn.source_cluster_rank || !t.cu)
      continue;
    auto &lds = t.cu->lds();
    for (uint32_t lane = 0; lane < txn.wf_size; ++lane) {
      if ((txn.lane_mask & (1ULL << lane)) == 0)
        continue;
      const uint32_t data_offset = lane * txn.bytes_per_lane;
      if (data_offset + txn.bytes_per_lane > txn.payload.size())
        break;
      const uint64_t addr = amdgpu::cluster_lds_lane_addr(txn, lane, t.lds_base);
      if (txn.per_lane_addr && addr == amdgpu::kInvalidLdsAddress)
        continue;
      if (addr + txn.bytes_per_lane > lds.size_bytes())
        continue;
      for (uint32_t b = 0; b < txn.bytes_per_lane; ++b)
        lds.write8(static_cast<uint32_t>(addr + b), txn.payload[data_offset + b]);
      written += txn.bytes_per_lane;
    }
    break;
  }
  return written;
}

std::vector<uint8_t> lds_image(const Case &c) {
  std::vector<uint8_t> img(kLdsBytes);
  for (uint32_t i = 0; i < kLdsBytes; ++i)
    img[i] = lds_background(c.seed, i);
  for (const auto &[off, bytes] : c.mem.lds_init)
    for (size_t i = 0; i < bytes.size() && off + i < kLdsBytes; ++i)
      img[off + i] = bytes[i];
  return img;
}

struct Cu {
  std::unique_ptr<amdgpu::GpuMemory> mem;
  std::unique_ptr<amdgpu::L2Cache> l2;
  std::unique_ptr<ComputeUnitCore> cu;
};

Cu make_cu(int mode, util::StringDiagnostic &diag) {
  Cu out;
  out.mem = std::make_unique<amdgpu::GpuMemory>("regionrec5-mem");
  out.l2 = std::make_unique<amdgpu::L2Cache>("regionrec5-l2");
  out.l2->set_backing_memory(out.mem.get());
  ComputeUnitCore::Config config{};
  config.arch = IsaFamily::Cdna5;
  config.target = ROCJITSU_CODE_TARGET_GFX1250;
  config.num_wf_slots = 1;
  config.sgprs_per_wf = kSgprBlock;
  config.vgprs_per_wf = kVgprBlock;
  config.lds_size_kb = kLdsBytes / 1024;
  config.memory_wait_diagnostics = amdgpu::MemoryWaitDiagnostics::Off;
  config.arithmetic.semantics = semantics_of(mode);
  auto cu = ComputeUnitCore::create("regionrec5-cu", config, out.mem.get(), out.l2.get(),
                                    simdojo::ExecMode::FUNCTIONAL, diag.emitter());
  out.cu = std::move(cu);
  return out;
}

} // namespace

bool is_counter_name(const std::string &name) { return counter_of(name).has_value(); }

RunResult run_case(const Case &c) {
  RunResult out;
  auto model = std::make_shared<RegionModel>(c.seed, c.mem, c.words, c.handler);
  amdgpu::GpuVm vm;
  auto handle = vm.register_address_space(
      kVmid, model, model,
      [m = model.get()](uint64_t addr, amdgpu::VmAccessKind kind) {
        m->faults.push_back({addr, access_kind_name(kind)});
      },
      /*legacy_cache_compatible=*/false);
  // The multicast engine and cluster operations outlive the CU.
  HoldEngine engine;
  ComputeUnitCore::ClusterOperations cluster_ops;
  util::StringDiagnostic diag;
  Cu made = make_cu(c.mode, diag);
  if (!made.cu) {
    out.error = "CU create failed: " + diag.message();
    return out;
  }
  ComputeUnitCore *cu = made.cu.get();
  cu->limit_arithmetic_cpu_level(RJ_CPU_BASELINE);
  cu->set_gpu_vm(&vm);

  auto *obs = new Observer();
  auto group = std::make_shared<ExecutionPluginGroup>(PluginSinkConfig{});
  group->add(OwnedPlugin(obs, PluginDeleter{&delete_execution_plugin}));
  cu->set_plugin_group(group);
  Effects &fx = out.fx;
  cu->set_sendmsg_handler([&fx](Wavefront &w, uint32_t m) {
    fx.sendmsg.emplace_back(m, w.m0());
    return false;
  });
  cu->set_alu_exception_handler([&fx](Wavefront &w) {
    fx.alu_exceptions.push_back(w.pending_alu_causes());
    return false;
  });
  cu->set_memory_violation_handler(
      [&out](Wavefront &, uint64_t addr, bool is_write, uint64_t issue_pc) {
        out.memviol.push_back({addr, is_write, issue_pc});
        return false;
      });
  cu->set_execution_failure_handler([&out](Wavefront &) {
    ++out.execution_failures;
    return false;
  });
  cu->set_aperture_violation_handler([&out](Wavefront &) {
    ++out.aperture_violations;
    return false;
  });
  if (c.trap_handler)
    cu->set_trap_handler_resolver([](const Wavefront &) {
      return std::optional<ComputeUnitCore::TrapHandlerConfig>(
          ComputeUnitCore::TrapHandlerConfig{kTba, kTma, false});
    });
  if (c.cluster.on) {
    engine.self = cu;
    engine.record = &out.multicast.submits;
    const Cluster cl = c.cluster;
    const uint32_t lds_base = c.mem.lds_base;
    auto *calls = &out.multicast.targets_calls;
    // Every selected rank below the size is a target; only the issuing rank is this CU.
    cluster_ops.lds_targets = [cu, cl, lds_base, calls](uint32_t dispatch_id, uint32_t wg_id,
                                                        uint32_t mask) {
      std::vector<amdgpu::ClusterLdsTarget> t;
      for (uint32_t r = 0; r < cl.size && r < amdgpu::kClusterMulticastMaskBits; ++r)
        if (mask & amdgpu::cluster_multicast_rank_mask(r))
          t.push_back(r == cl.rank ? amdgpu::ClusterLdsTarget{cu, wg_id, lds_base, r}
                                   : amdgpu::ClusterLdsTarget{nullptr, 0x100 + r, 0, r});
      calls->push_back({dispatch_id, wg_id, mask, static_cast<unsigned>(t.size())});
      return t;
    };
    cu->set_cluster_operations(&cluster_ops);
    cu->set_cluster_lds_multicast_engine(&engine);
  }

  out.lds_pre = lds_image(c);
  for (uint32_t i = 0; i < kLdsBytes; i += 4) {
    uint32_t w;
    std::memcpy(&w, &out.lds_pre[i], 4);
    cu->lds().write32(i, w);
  }

  Wavefront *wf = cu->dispatch_wf(0, kCodePc, c.sgprs, c.vgprs, kLanes);
  if (!wf) {
    out.error = "dispatch failed";
    return out;
  }
  wf->set_process_id(kVmid);
  wf->set_address_space(handle);
  wf->set_lds_base(c.mem.lds_base);
  wf->set_lds_size(c.mem.lds_size);
  wf->set_scratch_lane_size(c.mem.scratch_lane_size);
  wf->set_apertures(kSharedApertureBase, kSharedApertureLimit, kPrivateApertureBase,
                    kPrivateApertureLimit, true);
  if (c.cluster.on)
    wf->set_cluster_info(c.cluster.rank, c.cluster.size);
  model->counters = [wf]() -> std::array<uint8_t, 2> {
    const auto &w = wf->wait_counters();
    return {w.vmcnt, w.lgkmcnt};
  };
  out.arith_flags = cu->arithmetic_flags();
  const uint32_t sb = wf->sgpr_alloc().base, vb = wf->vgpr_alloc().base;
  obs->cu = cu;
  obs->sb = sb;
  obs->vb = vb;
  load(*cu, *wf, c.pre, sb, vb);
  out.pre = capture(*cu, *wf, sb, vb);
  {
    FullState want = c.pre;
    want.w.run = out.pre.w.run;
    want.w.wait_target = out.pre.w.wait_target; // not loadable: the post-dispatch targets
    out.load_mismatch = diff_states(want, out.pre);
  }
  const uint64_t diag0 = cu->isa_diagnostic_count();
  out.outcome = "budget";
  for (unsigned s = 0; s < c.budget; ++s) {
    for (const Release &r : c.releases)
      if (r.step == s)
        if (auto t = counter_of(r.counter))
          wf->release_wait_counter(*t);
    if (c.cluster.on)
      for (unsigned d : c.cluster.deliver)
        if (d == s) {
          Multicast::Delivery dv{s, 0, 0};
          for (auto &h : engine.held) {
            dv.bytes_written += deliver(h.txn);
            if (h.complete)
              h.complete();
            ++dv.delivered;
          }
          engine.held.clear();
          out.multicast.deliveries.push_back(dv);
        }
    obs->step = s;
    StepInfo si;
    si.ret = cu->step();
    fx.step = si.ret;
    if (obs->halted || obs->cancelled) {
      si.run = obs->halted ? "halted" : "cancelled";
      out.steps.push_back(si);
      out.outcome = si.run;
      break;
    }
    const FullState now = capture(*cu, *wf, sb, vb);
    si.run = run_state_name(now.w.run);
    si.pc = now.f.pc;
    si.wait = now.w.wait;
    si.sleep = now.w.sleep_cycles;
    si.hazard = now.w.setreg_msb_hazard;
    si.mode = now.f.mode;
    out.steps.push_back(si);
    if (!si.ret) {
      out.outcome = "idle";
      break;
    }
  }
  out.multicast.held_at_end = static_cast<unsigned>(engine.held.size());
  fx.isa_diagnostics = cu->isa_diagnostic_count() - diag0;
  fx.halted = obs->halted;
  fx.cancelled = obs->cancelled;
  fx.trap_entries = obs->traps;
  if (obs->snapshot) {
    out.post = *obs->snapshot;
    out.post.w.run = static_cast<uint8_t>(amdgpu::WfState::HALTED);
    fx.exec_error = exec_error_name(obs->snap_error);
    fx.detail = obs->snap_detail;
  } else {
    out.post = capture(*cu, *wf, sb, vb);
    fx.slot_released = wf->sgpr_alloc().count == 0;
    fx.exec_error = exec_error_name(static_cast<unsigned>(wf->instruction_execution_error()));
    const char *why = wf->instruction_execution_error_detail();
    if (wf->instruction_execution_failed() && why)
      fx.detail = why;
  }
  model->counters = nullptr;
  out.executed = obs->executed;
  out.accesses = model->log;
  out.faults = model->faults;
  out.fetches = model->fetches;
  out.translation_faults = model->translation_faults;
  out.pages = model->data_pages();
  out.lds.resize(kLdsBytes);
  for (uint32_t i = 0; i < kLdsBytes; ++i)
    out.lds[i] = cu->lds().read8(i);
  // Held transactions keep completions that refer to the wave: drop them before the CU.
  engine.held.clear();
  return out;
}

} // namespace regionrec5
