// SPDX-License-Identifier: MIT
#include "harness.h"

#include "rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend.h"
#include "rocjitsu/isa/decoder.h"
#include "rocjitsu/isa/instruction.h"
#include "rocjitsu/isa/target_registry.h"
#include "rocjitsu/vm/amdgpu/compute_unit.h"
#include "rocjitsu/vm/amdgpu/gpu_memory.h"
#include "rocjitsu/vm/amdgpu/l2_cache.h"
#include "rocjitsu/vm/amdgpu/wavefront.h"
#include "rocjitsu/vm/plugins/execution_plugin.h"
#include "rocjitsu/vm/plugins/execution_plugin_group.h"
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

namespace isarec5 {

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
  w.debug_halted = wf.debug_halted();
  w.trap_interrupt_sent = wf.trap_interrupt_sent();
  w.debug_single_step = wf.debug_single_step();
  w.setreg_msb_hazard = wf.setreg_vgpr_msb_hazard();
  return s;
}

void load(ComputeUnitCore &cu, Wavefront &wf, const FullState &s, uint32_t sb, uint32_t vb) {
  wf.set_in_trap_handler(s.w.in_trap_handler); // changes STATUS.PRIV: set STATUS after it
  wf.pc = s.f.pc;
  wf.set_exec_raw(s.f.exec);
  wf.set_vcc_raw(s.f.vcc);
  wf.set_m0(s.f.m0);
  wf.set_mode_raw(s.f.mode); // also sets the S_SET_VGPR_MSB-layout copy of MODE[19:12]
  wf.set_status_raw(s.f.status);
  wf.set_trapsts(s.f.trapsts);
  wf.set_scratch_base(s.f.flat_scratch);
  wf.set_vgpr_write_mask(s.f.vgpr_write_mask);
  wf.set_gfx12_trap_ctrl_raw(s.f.trap_ctrl);
  wf.set_gfx12_excp_flag_user_extra_raw(s.f.excp_flag_user_extra);
  wf.set_gfx1250_xnack_state_priv_raw(s.f.xnack_state_priv);
  wf.set_gfx1250_xnack_mask_raw(s.f.xnack_mask);
  wf.set_wave_sched_mode_raw(s.f.sched_mode);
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
  if (s.w.setreg_msb_hazard)
    wf.arm_setreg_vgpr_msb_hazard();
  else
    wf.clear_setreg_vgpr_msb_hazard();
}

/// Observer: halt/cancel snapshots (registers are freed right after) and trap entries. Hot
/// hooks are off, so execution takes the unobserved paths.
class Observer final : public ExecutionPlugin, public AmdgpuTrapEntryObserver {
public:
  Observer() : ExecutionPlugin("isarec5") {}
  bool observes_hot_hooks_for_wavefront(const amdgpu::Wavefront *) const override { return false; }
  bool observes_before_execute_instruction() const override { return false; }
  bool observes_after_execute_instruction() const override { return false; }
  bool observes_async_instruction_issued() const override { return false; }
  bool observes_memory_instruction_routing() const override { return false; }
  bool observes_vgpr_reads() const override { return false; }
  bool observes_vgpr_writes() const override { return false; }
  bool observes_scalar_register_writes() const override { return false; }
  bool observes_sgpr_reads() const override { return false; }

  void onAmdgpuWavefrontHalted(amdgpu::Wavefront &wf) override { snap(wf, halted); }
  void onAmdgpuWavefrontCancelled(amdgpu::Wavefront &wf) override { snap(wf, cancelled); }
  void onAmdgpuTrapEntered(amdgpu::Wavefront &) override { ++traps; }

  const ComputeUnitCore *cu = nullptr;
  uint32_t sb = 0, vb = 0;
  std::optional<FullState> snapshot;
  unsigned snapshot_exec_error = 0;
  bool halted = false, cancelled = false;
  unsigned traps = 0;

private:
  void snap(amdgpu::Wavefront &wf, bool &flag) {
    flag = true;
    if (cu && !snapshot) {
      snapshot = capture(*cu, wf, sb, vb);
      snapshot_exec_error = static_cast<unsigned>(wf.instruction_execution_error());
    }
  }
};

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
  WaveMisc x = a.w, y = b.w;
  x.run = y.run; // the run state is the dispatcher's
  x.wait = y.wait;
  x.wait_target = y.wait_target;
  x.pending_alu = y.pending_alu;
  x.end_reason = y.end_reason;
  if (!(x == y))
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

RunResult Harness::run(const Case &c) const {
  RunResult out;
  out.dec = decode(c.words);
  if (c.boundary == "sequence") {
    size_t off = 0;
    while (off < c.words.size()) {
      std::vector<uint32_t> rest(c.words.begin() + static_cast<long>(off), c.words.end());
      Decoded d = decode(rest);
      out.seq_decode.push_back(d);
      if (!d.ok || d.size == 0)
        break;
      off += d.size / 4;
    }
  }
  auto mem = std::make_unique<amdgpu::GpuMemory>("isarec5-mem");
  auto l2 = std::make_unique<amdgpu::L2Cache>("isarec5-l2");
  l2->set_backing_memory(mem.get());
  ComputeUnitCore::Config config{};
  config.arch = IsaFamily::Cdna5;
  config.target = ROCJITSU_CODE_TARGET_GFX1250;
  config.num_wf_slots = 1;
  config.sgprs_per_wf = kSgprBlock;
  config.vgprs_per_wf = kVgprBlock;
  config.lds_size_kb = 64;
  config.memory_wait_diagnostics = amdgpu::MemoryWaitDiagnostics::Off;
  config.arithmetic.semantics = semantics_of(c.mode);
  util::StringDiagnostic diag;
  auto cu = ComputeUnitCore::create("isarec5-cu", config, mem.get(), l2.get(),
                                    simdojo::ExecMode::FUNCTIONAL, diag.emitter());
  if (!cu) {
    out.load_mismatch = "CU create failed: " + diag.message();
    return out;
  }
  cu->limit_arithmetic_cpu_level(RJ_CPU_BASELINE);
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
  if (c.trap_handler)
    cu->set_trap_handler_resolver([](const Wavefront &) {
      return std::optional<ComputeUnitCore::TrapHandlerConfig>(
          ComputeUnitCore::TrapHandlerConfig{kTba, kTma, false});
    });
  Wavefront *wf = cu->dispatch_wf(0, kCodePc, c.cfg.sgprs, c.cfg.vgprs, kLanes);
  if (!wf) {
    out.load_mismatch = "dispatch failed";
    return out;
  }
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
  if (c.boundary == "issue" || c.boundary == "sequence") {
    for (size_t i = 0; i < c.words.size(); ++i)
      mem->write32(kCodePc + 4 * i, c.words[i]);
    for (size_t i = c.words.size(); i < c.words.size() + 8; ++i)
      mem->write32(kCodePc + 4 * i, kSNop);
    for (unsigned i = 0; i < 8; ++i)
      mem->write32(kTba + 4 * i, kSNop);
    const unsigned n = c.boundary == "issue" ? 1 : c.steps;
    for (unsigned k = 0; k < n; ++k) {
      const uint64_t step_diag0 = cu->isa_diagnostic_count();
      fx.step = cu->step();
      if (c.boundary != "sequence")
        break;
      StepSummary st;
      st.ret = fx.step;
      st.isa_diagnostics = cu->isa_diagnostic_count() - step_diag0;
      const bool resident = wf->sgpr_alloc().count != 0 && !obs->snapshot;
      st.run = resident ? run_state_name(static_cast<unsigned>(wf->state())) : "released";
      if (resident) {
        st.pc = wf->pc;
        st.exec = wf->exec_raw();
        st.vcc = wf->vcc();
        st.mode = wf->mode_raw();
        st.setreg_msb_hazard = wf->setreg_vgpr_msb_hazard();
      }
      out.steps.push_back(st);
      if (!resident)
        break;
    }
  } else {
    if (!out.dec.ok) {
      fx.result_ok = false;
      fx.exec_error = "decode";
      fx.detail = out.dec.error;
      out.post = out.pre;
      return out;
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
  }
  fx.isa_diagnostics = cu->isa_diagnostic_count() - diag0;
  fx.halted = obs->halted;
  fx.cancelled = obs->cancelled;
  fx.trap_entries = obs->traps;
  out.shader_cycles = cu->cycle_count();
  out.realtime = wf->realtime_clock();
  if (obs->snapshot) {
    out.post = *obs->snapshot;
    out.post.w.run = static_cast<uint8_t>(amdgpu::WfState::HALTED);
    fx.exec_error = exec_error_name(obs->snapshot_exec_error);
  } else {
    out.post = capture(*cu, *wf, sb, vb);
    fx.slot_released = wf->sgpr_alloc().count == 0;
    fx.exec_error = exec_error_name(static_cast<unsigned>(wf->instruction_execution_error()));
    const char *why = wf->instruction_execution_error_detail();
    if (wf->instruction_execution_failed() && fx.detail.empty() && why)
      fx.detail = why;
  }
  return out;
}

namespace {
std::string hex32(uint32_t v) {
  char b[16];
  std::snprintf(b, sizeof b, "0x%08x", v);
  return b;
}
std::string hex64(uint64_t v) {
  char b[24];
  std::snprintf(b, sizeof b, "0x%016llx", static_cast<unsigned long long>(v));
  return b;
}
std::string quote(const std::string &s) {
  std::string o = "\"";
  for (char ch : s) {
    if (ch == '"' || ch == '\\')
      o += '\\';
    o += ch;
  }
  return o + "\"";
}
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
  o << "{\"fma(0, inf, qNaN 0x7ff8000000000009)\":" << quote(hex64(rb))
    << ",\"fmaf(1, qNaN 0x7fc00009, sNaN 0x7f800005)\":" << quote(hex32(rfb)) << "}";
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
  o << "{\"glibc\":" << quote(std::string("glibc ") + gnu_get_libc_version())
    << ",\"glibc_tunables\":" << (tun ? quote(tun) : "null")
    << ",\"cpuid\":{\"fma\":" << (fma ? "true" : "false")
    << ",\"fma4\":" << (fma4 ? "true" : "false") << ",\"avx2\":" << (avx2 ? "true" : "false")
    << ",\"avx512f\":" << (avx512f ? "true" : "false") << "}"
    << ",\"libm_probe\":" << libm_probe_json() << ",\"mxcsr\":" << quote(hex32(_mm_getcsr()))
    << ",\"fegetround_is_nearest\":" << (round == FE_TONEAREST ? "true" : "false")
    << ",\"rj_cpu_init_flags\":" << quote(hex64(detected))
    << ",\"rj_cpu_name\":" << quote(rj_cpu_name(detected))
    << ",\"RJ_FORCE_SCALAR\":" << (fs ? quote(fs) : "null")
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
    o << (first ? "" : ",") << "\"" << m << "\":" << quote(hex64(r.arith_flags));
    first = false;
  }
  o << "}}";
  return o.str();
}

} // namespace isarec5
