// SPDX-License-Identifier: MIT
#include "harness.h"

#include "request.h"

#include "rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend.h"
#include "rocjitsu/isa/decoder.h"
#include "rocjitsu/isa/instruction.h"
#include "rocjitsu/isa/target_registry.h"
#include "rocjitsu/vm/amdgpu/cluster_lds_multicast.h"
#include "rocjitsu/vm/amdgpu/compute_unit.h"
#include "rocjitsu/vm/amdgpu/gpu_memory.h"
#include "rocjitsu/vm/amdgpu/gpu_vm.h"
#include "rocjitsu/vm/amdgpu/l2_cache.h"
#include "rocjitsu/vm/amdgpu/lds.h"
#include "rocjitsu/vm/amdgpu/mem_state.h"
#include "rocjitsu/vm/amdgpu/wavefront.h"
#include "rocjitsu/vm/plugins/execution_plugin.h"
#include "rocjitsu/vm/plugins/execution_plugin_group.h"
#include "rocjitsu/vm/plugins/memory_access_observation.h"
#include "rj_cpu/rj_cpu.h"
#include "util/diagnostic.h"
#include "util/simd_control.h"

#include <cfenv>
#include <cmath>
#include <cpuid.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <gnu/libc-version.h>
#include <optional>
#include <span>
#include <sstream>
#include <unordered_map>
#include <xmmintrin.h>

namespace memrec {

using namespace rocjitsu;
using amdgpu::ComputeUnitCore;
using amdgpu::Wavefront;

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
}

/// Observer: the request at the routing hook, routed-access observations, halt/cancel
/// snapshots and trap entries.
class Observer final : public ExecutionPlugin, public AmdgpuTrapEntryObserver {
public:
  Observer() : ExecutionPlugin("isarec_mem_cdna5") {}
  bool observes_hot_hooks_for_wavefront(const amdgpu::Wavefront *) const override { return true; }
  bool observes_before_execute_instruction() const override { return false; }
  bool observes_after_execute_instruction() const override { return false; }
  bool observes_async_instruction_issued() const override { return false; }
  bool observes_memory_instruction_routing() const override { return true; }
  bool observes_vgpr_reads() const override { return false; }
  bool observes_vgpr_writes() const override { return false; }
  bool observes_scalar_register_writes() const override { return false; }
  bool observes_sgpr_reads() const override { return false; }
  bool observes_memory_routing() const override { return true; }

  void onAmdgpuRouteMemoryInstruction(const Instruction &inst, amdgpu::Wavefront &) override {
    if (!request_seen) {
      request_seen = true;
      tag = request_tag(inst);
      request = request_fields(inst);
    }
  }
  void onAmdgpuMemoryAccessRouted(const amdgpu::MemoryAccessObservation &a) override {
    routed.push_back(observation_fields(a));
  }
  void onAmdgpuWavefrontHalted(amdgpu::Wavefront &wf) override { snap(wf, halted); }
  void onAmdgpuWavefrontCancelled(amdgpu::Wavefront &wf) override { snap(wf, cancelled); }
  void onAmdgpuTrapEntered(amdgpu::Wavefront &) override { ++traps; }

  const ComputeUnitCore *cu = nullptr;
  uint32_t sb = 0, vb = 0;
  std::optional<FullState> snapshot;
  /// The wave's execution error and its detail when it halted or was cancelled.
  unsigned snap_error = 0;
  std::string snap_detail;
  bool halted = false, cancelled = false;
  unsigned traps = 0;
  bool request_seen = false;
  std::string tag = "none";
  Fields request;
  std::vector<Fields> routed;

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

/// The gate's multicast engine: every submitted transaction is held (Deferred) with its
/// completion until the recorder delivers it.
class GateEngine final : public amdgpu::ClusterLdsMulticastEngine {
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
                 object({{"cu", json_quote(g.cu == nullptr ? "none" : g.cu == self ? "self" : "other")},
                         {"wg_id", jnum(g.wg_id)},
                         {"lds_base", qh32(g.lds_base)},
                         {"cluster_rank", jnum(g.cluster_rank)}});
    }
    targets += "]";
    return {{"dispatch_id", jnum(t.dispatch_id)},
            {"source_wg_id", jnum(t.source_wg_id)},
            {"source_cluster_rank", jnum(t.source_cluster_rank)},
            {"source_lds_base", qh32(t.source_lds_base)},
            {"mcast_mask", qh32(t.mcast_mask)},
            {"source_rank_selected", jbool(amdgpu::cluster_lds_source_rank_selected(t))},
            {"wait_counter_type", jnum(static_cast<uint64_t>(t.wait_counter_type))},
            {"bytes_per_lane", jnum(t.bytes_per_lane)},
            {"wf_size", jnum(t.wf_size)},
            {"lane_mask", qh64(t.lane_mask)},
            {"per_lane_addr", jbool(t.per_lane_addr)},
            {"per_lane_global_addr",
             qelems(std::span<const uint64_t>(t.per_lane_global_addr.data(), 64), 16)},
            {"per_lane_lds_addr",
             qelems(std::span<const uint32_t>(t.per_lane_lds_addr.data(), 64), 8)},
            {"payload", qbytes(t.payload)},
            {"targets", targets},
            {"completion", jbool(has_completion)}};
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

std::string diff_states(const FullState &a, const FullState &b) {
  std::ostringstream o;
  if (!(a.f == b.f))
    o << "frame ";
  if (a.ttmp != b.ttmp)
    o << "ttmp ";
  if (a.sgpr != b.sgpr)
    o << "sgpr ";
  if (a.vgpr != b.vgpr)
    o << "vgpr ";
  if (a.w.in_trap_handler != b.w.in_trap_handler || a.w.sleep_cycles != b.w.sleep_cycles ||
      a.w.trap_id != b.w.trap_id || a.w.trap_saved_status != b.w.trap_saved_status ||
      a.w.trap_saved_exec != b.w.trap_saved_exec || a.w.self_halted != b.w.self_halted ||
      a.w.run != b.w.run || a.w.setreg_msb_hazard != b.w.setreg_msb_hazard)
    o << "misc ";
  return o.str();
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

/// The CU's LDS image of a case: the LDS background plus the overrides.
std::vector<uint8_t> lds_image(const Case &c) {
  std::vector<uint8_t> img(kLdsBytes);
  for (uint32_t i = 0; i < kLdsBytes; ++i)
    img[i] = lds_background(c.seed, i);
  for (const auto &[off, bytes] : c.mem.lds_init)
    for (size_t i = 0; i < bytes.size() && off + i < kLdsBytes; ++i)
      img[off + i] = bytes[i];
  return img;
}

std::vector<uint8_t> read_lds(ComputeUnitCore &cu) {
  std::vector<uint8_t> v(kLdsBytes);
  for (uint32_t i = 0; i < kLdsBytes; ++i)
    v[i] = cu.lds().read8(i);
  return v;
}

} // namespace

struct Harness::Impl {
  std::unique_ptr<Decoder> decoder;
  std::unordered_map<const void *, int> ids;
};

Harness::Harness() : impl_(std::make_unique<Impl>()) {
  impl_->decoder = Decoder::create(default_isa_target_registry(), ROCJITSU_CODE_TARGET_GFX1250);
  const auto &be = cdna5::execution_backend();
  for (size_t i = 0; i < be.instruction_callback_count; ++i)
    impl_->ids.emplace(reinterpret_cast<const void *>(be.instruction_callbacks[i]),
                       static_cast<int>(i));
}
Harness::~Harness() = default;

Decoded Harness::decode(const std::vector<uint32_t> &words) const {
  Decoded d;
  std::vector<uint32_t> w = words;
  w.resize(words.size() + 4, kSNop);
  util::StringDiagnostic diag;
  auto r = impl_->decoder->decode_window(std::span<const rj_code_binary_inst_t>(w.data(), w.size()),
                                         kCodePc, diag.emitter());
  if (r.failed()) {
    d.error = diag.message();
    return d;
  }
  auto inst = std::move(r).value();
  d.ok = true;
  d.size = inst->size();
  d.dis = inst->disassemble();
  auto it = impl_->ids.find(reinterpret_cast<const void *>(inst->execute));
  d.id = it == impl_->ids.end() ? -1 : it->second;
  return d;
}

void Harness::run_boundary(const Case &c, bool issue, RunResult &out) const {
  Boundary &b = issue ? out.issue : out.cb;
  // The address space (outlives the CU): MemModel through the GPU VM, with a fault reporter.
  std::vector<uint32_t> code = c.words;
  code.insert(code.end(), c.tail.begin(), c.tail.end());
  auto model = std::make_shared<MemModel>(c.seed, c.mem, code);
  amdgpu::GpuVm vm;
  auto handle = vm.register_address_space(
      kVmid, model, model,
      [m = model.get()](uint64_t addr, amdgpu::VmAccessKind kind) {
        m->faults.push_back({addr, access_kind_name(kind)});
      },
      /*legacy_cache_compatible=*/false);
  auto mem = std::make_unique<amdgpu::GpuMemory>("isarec-mem");
  auto l2 = std::make_unique<amdgpu::L2Cache>("isarec-mem-l2");
  l2->set_backing_memory(mem.get());
  // The gate's engine and cluster operations outlive the CU.
  GateEngine engine;
  ComputeUnitCore::ClusterOperations cluster_ops;
  ComputeUnitCore::Config config{};
  config.arch = IsaFamily::Cdna5;
  config.target = ROCJITSU_CODE_TARGET_GFX1250;
  config.num_wf_slots = 1;
  config.sgprs_per_wf = kSgprBlock;
  config.vgprs_per_wf = kVgprBlock;
  config.lds_size_kb = kLdsBytes / 1024;
  config.memory_wait_diagnostics = amdgpu::MemoryWaitDiagnostics::Off;
  config.arithmetic.semantics = semantics_of(c.mode);
  util::StringDiagnostic diag;
  auto cu = ComputeUnitCore::create("isarec-mem-cu", config, mem.get(), l2.get(),
                                    simdojo::ExecMode::FUNCTIONAL, diag.emitter());
  if (!cu) {
    b.load_mismatch = "CU create failed: " + diag.message();
    return;
  }
  cu->limit_arithmetic_cpu_level(RJ_CPU_BASELINE);

  cu->set_gpu_vm(&vm);

  auto *obs = new Observer();
  auto group = std::make_shared<ExecutionPluginGroup>(PluginSinkConfig{});
  group->add(OwnedPlugin(obs, PluginDeleter{&delete_execution_plugin}));
  cu->set_plugin_group(group);
  Effects &fx = b.fx;
  cu->set_sendmsg_handler([&fx](Wavefront &w, uint32_t m) {
    fx.sendmsg.emplace_back(m, w.m0());
    return false;
  });
  cu->set_alu_exception_handler([&fx](Wavefront &w) {
    fx.alu_exceptions.push_back(w.pending_alu_causes());
    return false;
  });
  cu->set_memory_violation_handler(
      [&b](Wavefront &, uint64_t addr, bool is_write, uint64_t issue_pc) {
        b.memviol.push_back({addr, is_write, issue_pc});
        return false;
      });
  cu->set_execution_failure_handler([&b](Wavefront &) {
    ++b.execution_failures;
    return false;
  });
  cu->set_aperture_violation_handler([&b](Wavefront &) {
    ++b.aperture_violations;
    return false;
  });
  if (c.trap_handler)
    cu->set_trap_handler_resolver([](const Wavefront &) {
      return std::optional<ComputeUnitCore::TrapHandlerConfig>(
          ComputeUnitCore::TrapHandlerConfig{kTba, kTma, false});
    });
  if (c.gate.on) {
    engine.self = cu.get();
    if (issue)
      engine.record = &out.gate.submits;
    ComputeUnitCore *self = cu.get();
    const Gate gate = c.gate;
    const uint32_t lds_base = c.mem.lds_base;
    auto *calls = issue ? &out.gate.targets_calls : nullptr;
    // Every selected rank is a target; only the issuing rank is backed by this CU.
    cluster_ops.lds_targets = [self, gate, lds_base, calls](uint32_t dispatch_id, uint32_t wg_id,
                                                            uint32_t mask) {
      std::vector<amdgpu::ClusterLdsTarget> t;
      for (uint32_t r = 0; r < gate.size && r < amdgpu::kClusterMulticastMaskBits; ++r)
        if (mask & amdgpu::cluster_multicast_rank_mask(r))
          t.push_back(r == gate.rank ? amdgpu::ClusterLdsTarget{self, wg_id, lds_base, r}
                                     : amdgpu::ClusterLdsTarget{nullptr, 0x100 + r, 0, r});
      if (calls)
        calls->push_back({dispatch_id, wg_id, mask, static_cast<unsigned>(t.size())});
      return t;
    };
    cu->set_cluster_operations(&cluster_ops);
    cu->set_cluster_lds_multicast_engine(&engine);
  }

  // LDS image before the wave exists (it lives with the CU).
  const std::vector<uint8_t> lds0 = lds_image(c);
  for (uint32_t i = 0; i < kLdsBytes; i += 4) {
    uint32_t w;
    std::memcpy(&w, &lds0[i], 4);
    cu->lds().write32(i, w);
  }
  if (issue)
    out.lds_pre = lds0;

  Wavefront *wf = cu->dispatch_wf(0, kCodePc, c.cfg.sgprs, c.cfg.vgprs, kLanes);
  if (!wf) {
    b.load_mismatch = "dispatch failed";
    return;
  }
  wf->set_process_id(kVmid);
  wf->set_address_space(handle);
  wf->set_lds_base(c.mem.lds_base);
  wf->set_lds_size(c.mem.lds_size);
  wf->set_scratch_lane_size(c.mem.scratch_lane_size);
  wf->set_apertures(kSharedApertureBase, kSharedApertureLimit, kPrivateApertureBase,
                    kPrivateApertureLimit, true);
  if (c.gate.on)
    wf->set_cluster_info(c.gate.rank, c.gate.size);
  model->counters = [wf]() -> std::array<uint8_t, 2> {
    const auto &w = wf->wait_counters();
    return {w.vmcnt, w.lgkmcnt};
  };
  if (issue)
    out.arith_flags = cu->arithmetic_flags();
  const uint32_t sb = wf->sgpr_alloc().base, vb = wf->vgpr_alloc().base;
  obs->cu = cu.get();
  obs->sb = sb;
  obs->vb = vb;
  load(*cu, *wf, c.pre, sb, vb);
  const FullState pre = capture(*cu, *wf, sb, vb);
  {
    FullState want = c.pre;
    want.w.run = pre.w.run;
    b.load_mismatch = diff_states(want, pre);
  }
  if (issue)
    out.pre = pre;
  const uint64_t diag0 = cu->isa_diagnostic_count();
  bool released = false;
  auto step_once = [&](std::vector<StepInfo> &into) {
    StepInfo si;
    si.ret = cu->step();
    if (obs->halted || obs->cancelled) {
      si.run = obs->halted ? "halted" : "cancelled";
      into.push_back(si);
      return false;
    }
    if (wf->sgpr_alloc().count == 0) {
      si.run = "released";
      into.push_back(si);
      released = true;
      return false;
    }
    const FullState now = capture(*cu, *wf, sb, vb);
    si.run = run_state_name(now.w.run);
    si.pc = now.f.pc;
    si.wait = now.w.wait;
    into.push_back(si);
    return true;
  };
  if (issue) {
    for (unsigned s = 0; s < std::max(1u, c.max_steps); ++s) {
      const bool alive = step_once(b.steps);
      if (s == 0)
        fx.step = b.steps.back().ret;
      if (!alive || wf->state() != amdgpu::WfState::VM_RETRY)
        break;
    }
  } else {
    if (!out.dec.ok) {
      fx.result_ok = false;
      fx.exec_error = "decode";
      fx.detail = out.dec.error;
      b.post = pre;
      return;
    }
    std::vector<uint32_t> w = c.words;
    w.resize(c.words.size() + 4, kSNop);
    util::StringDiagnostic dd;
    auto r = impl_->decoder->decode_window(
        std::span<const rj_code_binary_inst_t>(w.data(), w.size()), kCodePc, dd.emitter());
    auto inst = std::move(r).value();
    std::string detail;
    auto res = cu->execute_instruction(inst.get(), *wf, &detail);
    fx.result_ok = res.succeeded();
    fx.detail = detail;
    b.request_tag = request_tag(*inst);
    b.request = request_fields(*inst);
  }
  if (issue) {
    b.request_tag = obs->request_seen ? obs->tag : "none";
    b.request = obs->request;
    b.routed = obs->routed;
  }
  fx.isa_diagnostics = cu->isa_diagnostic_count() - diag0;
  fx.halted = obs->halted;
  fx.cancelled = obs->cancelled;
  fx.trap_entries = obs->traps;
  if (obs->snapshot) {
    b.post = *obs->snapshot;
    b.post.w.run = static_cast<uint8_t>(amdgpu::WfState::HALTED);
    fx.exec_error = exec_error_name(obs->snap_error);
    if (fx.detail.empty())
      fx.detail = obs->snap_detail;
  } else {
    b.post = capture(*cu, *wf, sb, vb);
    fx.slot_released = released || wf->sgpr_alloc().count == 0;
    fx.exec_error = exec_error_name(static_cast<unsigned>(wf->instruction_execution_error()));
    const char *why = wf->instruction_execution_error_detail();
    if (wf->instruction_execution_failed() && fx.detail.empty() && why)
      fx.detail = why;
  }
  model->counters = nullptr;
  b.accesses = model->log;
  b.faults = model->faults;
  b.fetches = model->fetches;
  b.translation_faults = model->translation_faults;
  b.pages = model->data_pages();
  b.lds = read_lds(*cu);
  if (c.gate.on && issue && !obs->snapshot && !released) {
    // The deferred witness: S_WAIT_ASYNCCNT against the held transactions, delivery and
    // completion, then the wait retiring.
    GateRun &g = out.gate;
    const uint64_t wait_pc = kCodePc + 4 * c.words.size();
    for (unsigned s = 0; s < 2; ++s)
      if (!step_once(g.wait_steps))
        break;
    g.at_wait = capture(*cu, *wf, sb, vb);
    g.lds_at_wait = read_lds(*cu);
    for (auto &h : engine.held) {
      g.bytes_written += deliver(h.txn);
      if (h.complete)
        h.complete();
      ++g.delivered;
    }
    engine.held.clear();
    for (unsigned s = 0; s < 3; ++s) {
      if (!step_once(g.after_steps))
        break;
      if (g.after_steps.back().pc > wait_pc && wf->state() == amdgpu::WfState::RUNNING)
        break;
    }
    g.after = obs->snapshot ? *obs->snapshot : capture(*cu, *wf, sb, vb);
    g.lds_after = read_lds(*cu);
  }
}

RunResult Harness::run(const Case &c) const {
  RunResult out;
  out.dec = decode(c.words);
  run_boundary(c, false, out);
  run_boundary(c, true, out);
  return out;
}

namespace {
std::string libm_probe_json() {
  volatile double zero = 0.0, inf = INFINITY;
  uint64_t qnan_bits = 0x7ff8000000000009ULL;
  double qnan;
  std::memcpy(&qnan, &qnan_bits, 8);
  volatile double vq = qnan;
  double r = std::fma(zero, inf, vq);
  uint64_t rb;
  std::memcpy(&rb, &r, 8);
  uint32_t qf_bits = 0x7fc00009u, sf_bits = 0x7f800005u;
  float qf, sf;
  std::memcpy(&qf, &qf_bits, 4);
  std::memcpy(&sf, &sf_bits, 4);
  volatile float one = 1.0f, vqf = qf, vsf = sf;
  float rf = std::fmaf(one, vqf, vsf);
  uint32_t rfb;
  std::memcpy(&rfb, &rf, 4);
  std::ostringstream o;
  o << "{\"fma(0, inf, qNaN 0x7ff8000000000009)\":" << json_quote(hex64(rb))
    << ",\"fmaf(1, qNaN 0x7fc00009, sNaN 0x7f800005)\":" << json_quote(hex32(rfb)) << "}";
  return o.str();
}
} // namespace

std::string host_probe_json() {
  const uint64_t detected = rj_cpu_init_flags();
  unsigned a = 0, b = 0, c = 0, d = 0;
  bool fma = false, fma4 = false, avx2 = false, avx512f = false;
  if (__get_cpuid(1, &a, &b, &c, &d))
    fma = c & (1u << 12);
  if (__get_cpuid_count(7, 0, &a, &b, &c, &d)) {
    avx2 = b & (1u << 5);
    avx512f = b & (1u << 16);
  }
  if (__get_cpuid(0x80000001u, &a, &b, &c, &d))
    fma4 = c & (1u << 16);
  const char *tun = std::getenv("GLIBC_TUNABLES");
  const char *fs = std::getenv("RJ_FORCE_SCALAR");
  const int round = std::fegetround();
  std::ostringstream o;
  o << "{\"glibc\":" << json_quote(std::string("glibc ") + gnu_get_libc_version())
    << ",\"glibc_tunables\":" << (tun ? json_quote(tun) : "null")
    << ",\"cpuid\":{\"fma\":" << (fma ? "true" : "false")
    << ",\"fma4\":" << (fma4 ? "true" : "false") << ",\"avx2\":" << (avx2 ? "true" : "false")
    << ",\"avx512f\":" << (avx512f ? "true" : "false") << "}"
    << ",\"libm_probe\":" << libm_probe_json() << ",\"mxcsr\":" << json_quote(hex32(_mm_getcsr()))
    << ",\"fegetround_is_nearest\":" << (round == FE_TONEAREST ? "true" : "false")
    << ",\"rj_cpu_init_flags\":" << json_quote(hex64(detected))
    << ",\"rj_cpu_name\":" << json_quote(rj_cpu_name(detected))
    << ",\"RJ_FORCE_SCALAR\":" << (fs ? json_quote(fs) : "null")
    << ",\"util_force_scalar\":" << (util::force_scalar() ? "true" : "false")
    << ",\"cpu_limit\":\"baseline\",\"arithmetic_flags\":{";
  Harness h;
  bool first = true;
  for (int m : {0, 1, 2, 3, 7}) {
    Case k;
    k.mode = m;
    fill_background(k.pre, 1);
    k.words = {kSNop};
    auto r = h.run(k);
    o << (first ? "" : ",") << "\"" << m << "\":" << json_quote(hex64(r.arith_flags));
    first = false;
  }
  o << "}}";
  return o.str();
}

} // namespace memrec
