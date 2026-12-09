// SPDX-License-Identifier: MIT
#include "harness.h"

#include "rocjitsu/isa/arch/amdgpu/generated/cdna4/execution_backend.h"
#include "rocjitsu/isa/arch/amdgpu/shared/wait_counter.h"
#include "rocjitsu/isa/instruction.h"
#include "rocjitsu/vm/amdgpu/compute_unit.h"
#include "rocjitsu/vm/amdgpu/gpu_memory.h"
#include "rocjitsu/vm/amdgpu/gpu_vm.h"
#include "rocjitsu/vm/amdgpu/l2_cache.h"
#include "rocjitsu/vm/amdgpu/wavefront.h"
#include "rocjitsu/vm/plugins/execution_plugin.h"
#include "rocjitsu/vm/plugins/execution_plugin_group.h"
#include "rj_cpu/rj_cpu.h"
#include "util/diagnostic.h"

#include <cstring>
#include <optional>
#include <span>

namespace regionrec {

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
  return s;
}

void load(ComputeUnitCore &cu, Wavefront &wf, const FullState &s, uint32_t sb, uint32_t vb) {
  wf.set_in_trap_handler(s.w.in_trap_handler);
  wf.pc = s.f.pc;
  wf.set_exec_raw(s.f.exec);
  wf.set_vcc_raw(s.f.vcc);
  wf.set_m0(s.f.m0);
  wf.set_mode_raw(s.f.mode);
  wf.set_status_raw(s.f.status);
  wf.set_trapsts(s.f.trapsts);
  wf.set_scratch_base(s.f.flat_scratch);
  wf.set_vgpr_write_mask(s.f.vgpr_write_mask);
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
  if (n == "vmcnt")
    return amdgpu::WaitCounterType::VMCNT;
  if (n == "lgkmcnt")
    return amdgpu::WaitCounterType::LGKMCNT;
  if (n == "expcnt")
    return amdgpu::WaitCounterType::EXPCNT;
  if (n == "vscnt")
    return amdgpu::WaitCounterType::VSCNT;
  return std::nullopt;
}

/// Observer: executed instructions, clock reads, halt/cancel snapshots and trap entries.
class Observer final : public ExecutionPlugin, public AmdgpuTrapEntryObserver {
public:
  Observer() : ExecutionPlugin("regionrec") {}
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
                                        amdgpu::Wavefront &wf) override {
    const std::string m(inst.mnemonic());
    executed.push_back({step, pc, m});
    if (m == "s_memtime" && cu)
      shader_cycles.push_back(cu->cycle_count());
    else if (m == "s_memrealtime")
      realtime.push_back(wf.realtime_clock());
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
  std::vector<uint64_t> shader_cycles, realtime;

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

std::vector<uint8_t> lds_image(const Case &c) {
  std::vector<uint8_t> img(kLdsBytes);
  for (uint32_t i = 0; i < kLdsBytes; ++i)
    img[i] = lds_background(c.seed, i);
  for (const auto &[off, bytes] : c.mem.lds_init)
    for (size_t i = 0; i < bytes.size() && off + i < kLdsBytes; ++i)
      img[off + i] = bytes[i];
  return img;
}

} // namespace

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
  auto mem = std::make_unique<amdgpu::GpuMemory>("regionrec-mem");
  auto l2 = std::make_unique<amdgpu::L2Cache>("regionrec-l2");
  l2->set_backing_memory(mem.get());
  ComputeUnitCore::Config config{};
  config.arch = IsaFamily::Cdna4;
  config.target = ROCJITSU_CODE_TARGET_GFX950;
  config.num_wf_slots = 1;
  config.sgprs_per_wf = kSgprBlock;
  config.vgprs_per_wf = 256;
  config.lds_size_kb = kLdsBytes / 1024;
  config.memory_wait_diagnostics = amdgpu::MemoryWaitDiagnostics::Off;
  config.arithmetic.semantics = semantics_of(c.mode);
  util::StringDiagnostic diag;
  auto cu = ComputeUnitCore::create("regionrec-cu", config, mem.get(), l2.get(),
                                    simdojo::ExecMode::FUNCTIONAL, diag.emitter());
  if (!cu) {
    out.error = "CU create failed: " + diag.message();
    return out;
  }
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
  wf->set_accum_vgpr_base(c.accum);
  wf->set_process_id(kVmid);
  wf->set_address_space(handle);
  wf->set_lds_base(c.mem.lds_base);
  wf->set_lds_size(c.mem.lds_size);
  wf->set_scratch_lane_size(c.mem.scratch_lane_size);
  wf->set_apertures(kSharedApertureBase, kSharedApertureLimit, kPrivateApertureBase,
                    kPrivateApertureLimit, true);
  model->counters = [wf]() -> std::array<uint8_t, 2> {
    const auto &w = wf->wait_counters();
    return {w.vmcnt, w.lgkmcnt};
  };
  out.arith_flags = cu->arithmetic_flags();
  const uint32_t sb = wf->sgpr_alloc().base, vb = wf->vgpr_alloc().base;
  obs->cu = cu.get();
  obs->sb = sb;
  obs->vb = vb;
  load(*cu, *wf, c.pre, sb, vb);
  out.pre = capture(*cu, *wf, sb, vb);
  {
    FullState want = c.pre;
    want.w.run = out.pre.w.run;
    out.load_mismatch = diff_states(want, out.pre);
  }
  const uint64_t diag0 = cu->isa_diagnostic_count();
  out.outcome = "budget";
  for (unsigned s = 0; s < c.budget; ++s) {
    for (const Release &r : c.releases)
      if (r.step == s)
        if (auto t = counter_of(r.counter))
          wf->release_wait_counter(*t);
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
    out.steps.push_back(si);
    if (!si.ret) {
      out.outcome = "idle";
      break;
    }
  }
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
  out.shader_cycles = obs->shader_cycles;
  out.realtime = obs->realtime;
  out.accesses = model->log;
  out.faults = model->faults;
  out.fetches = model->fetches;
  out.translation_faults = model->translation_faults;
  out.pages = model->data_pages();
  out.lds.resize(kLdsBytes);
  for (uint32_t i = 0; i < kLdsBytes; ++i)
    out.lds[i] = cu->lds().read8(i);
  return out;
}

} // namespace regionrec
