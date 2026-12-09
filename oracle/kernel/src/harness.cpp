// SPDX-License-Identifier: MIT
/// @file harness.cpp
/// @brief The O3 launch drivers and the observer plugin.
///
/// Each driver reproduces one test launch of $RJ/tests (the anchors are in
/// inventory/isa/cdna4/o3_fixtures.json) in process, on the pinned Release build:
///  * per-xcd        one AQL queue per XCD command processor, the grid split by hand
///                   (vector_add_test.cpp:79-155, matmul_test.cpp:110-190);
///  * fanout         one fan-out queue owned by assign_queue_owner_cp(0)
///                   (vector_add_test.cpp:305-372, 580-690);
///  * fanout-primed  stale inputs pulled through every XCD L2 first, then one fan-out dispatch
///                   with the given acquire scope (vector_add_test.cpp:385-490);
///  * single         one AQL packet on XCD 0 with system-scope fences and a completion signal
///                   (oracle/baseline/harness/native_launch.cpp);
///  * kfd-scratch    the SimulatedKfd queue-creation path with a scratch backing, the engine on
///                   its own thread (xcd_fanout_kfd_test.cpp:79-396); host arenas at fixed
///                   addresses so the recording is reproducible.
/// The observer snapshots each wave in onAmdgpuWavefrontHalted / onAmdgpuWavefrontCancelled,
/// fired while the wave's registers are still allocated (wavefront.cpp:379-394,
/// compute_unit.cpp:1530-1580).
#include "harness.h"

#include "aql_queue.h"

#include "embedded_schema.h"
#include "rocjitsu/code/executable.h"
#include "rocjitsu/code/kernel_descriptor_abi.h"
#include "rocjitsu/config/config_loader.h"
#include "rocjitsu/isa/arch/amdgpu/generated/shared/isa_properties.h"
#include "rocjitsu/isa/instruction.h"
#include "rocjitsu/kmd/linux/kfd_ioctl_utils.h"
#include "rocjitsu/kmd/linux/linux_kfd.h"
#include "rocjitsu/kmd/linux/simulated_kfd.h"
#include "rocjitsu/vm/amdgpu/command_processor.h"
#include "rocjitsu/vm/amdgpu/compute_unit.h"
#include "rocjitsu/vm/amdgpu/gpu_memory.h"
#include "rocjitsu/vm/amdgpu/l2_cache.h"
#include "rocjitsu/vm/amdgpu/partitioning.h"
#include "rocjitsu/vm/amdgpu/register_access.h"
#include "rocjitsu/vm/amdgpu/shader_engine.h"
#include "rocjitsu/vm/amdgpu/wavefront.h"
#include "rocjitsu/vm/amdgpu/xcd.h"
#include "rocjitsu/vm/plugins/execution_plugin.h"
#include "rocjitsu/vm/plugins/execution_plugin_group.h"
#include "rocjitsu/vm/soc.h"
#include "rocjitsu/vm/virtual_machine.h"
#include "rj_cpu/rj_cpu.h"
#include "util/diagnostic.h"

#include "simdojo/sim/simulation.h"
#include "simdojo/sim/topology.h"

#include "rocjitsu/base/rj_compiler.h"
RJ_DIAGNOSTIC_PUSH
RJ_DIAGNOSTIC_IGNORE_PEDANTIC
#include "hsa/amd_hsa_queue.h"
RJ_DIAGNOSTIC_POP

#include <atomic>
#include <cerrno>
#include <chrono>
#include <cstring>
#include <memory>
#include <sys/mman.h>
#include <thread>
#include <unistd.h>
#include <unordered_map>

namespace kernelrec {

using namespace rocjitsu;

namespace {

const char *exec_error_name(unsigned e) {
  static constexpr const char *names[] = {
      "none",          "invalidInstructionEncoding", "unsupportedOperandValue",
      "missingExecutionBackend", "invalidRegisterAccess", "unimplementedInstruction",
      "decodeFailure", "illegalInstruction",         "pluginFailure",
      "gwsFailure"};
  return e < std::size(names) ? names[e] : "unknown";
}

struct CuPlace {
  uint32_t xcd = 0, se = 0, cu = 0;
};

/// Lifecycle observer (dispatch, halt, cancel, trap entry); with trace on also every issued
/// instruction (serial hot hooks), for per-wave instruction counts and the mnemonic histogram.
class Observer final : public ExecutionPlugin, public AmdgpuTrapEntryObserver {
public:
  Observer(Observed &obs, bool trace, std::unordered_map<uint64_t, CuPlace> places,
           bool ordinal_is_xcd)
      : ExecutionPlugin("lean_rj_isa_o3"), obs_(obs), trace_(trace), places_(std::move(places)),
        ordinal_is_xcd_(ordinal_is_xcd) {}

  bool requires_serial_hot_hooks() const override { return trace_; }
  bool observes_hot_hooks_for_wavefront(const amdgpu::Wavefront *) const override { return trace_; }
  bool observes_before_execute_instruction() const override { return trace_; }
  bool observes_after_execute_instruction() const override { return false; }
  bool observes_async_instruction_issued() const override { return false; }
  bool observes_memory_instruction_routing() const override { return false; }
  bool observes_vgpr_reads() const override { return false; }
  bool observes_vgpr_writes() const override { return false; }
  bool observes_scalar_register_writes() const override { return false; }
  bool observes_sgpr_reads() const override { return false; }

  void onAmdgpuWavefrontDispatched(amdgpu::Wavefront &wf) override {
    std::lock_guard<std::mutex> lk(obs_.mu);
    WaveRec w;
    identity(wf, w);
    w.dispatch_seq = seq_++;
    obs_.resident[key(w)] = w;
    ++obs_.dispatched;
  }
  void onAmdgpuWavefrontHalted(amdgpu::Wavefront &wf) override { finish(wf, "halted"); }
  void onAmdgpuWavefrontCancelled(amdgpu::Wavefront &wf) override { finish(wf, "cancelled"); }
  void onAmdgpuTrapEntered(amdgpu::Wavefront &wf) override {
    std::lock_guard<std::mutex> lk(obs_.mu);
    ++obs_.traps;
    WaveRec w;
    identity(wf, w);
    auto it = obs_.resident.find(key(w));
    if (it != obs_.resident.end())
      ++it->second.traps;
  }
  void onAmdgpuBeforeExecuteInstruction(uint64_t, const Instruction &inst, amdgpu::Wavefront &wf,
                                        std::span<const uint32_t>) override {
    count(inst, wf);
  }
  void onAmdgpuBeforeExecuteInstruction(uint64_t, const Instruction &inst,
                                        amdgpu::Wavefront &wf) override {
    count(inst, wf);
  }

private:
  using Key = std::tuple<uint32_t, uint32_t, uint32_t>;
  static Key key(const WaveRec &w) { return {w.dispatch, w.wg_id, w.wave_in_group}; }

  void identity(amdgpu::Wavefront &wf, WaveRec &w) {
    const auto it = places_.find(static_cast<uint64_t>(wf.cu().id()));
    const CuPlace p = it == places_.end() ? CuPlace{} : it->second;
    w.xcd = p.xcd;
    w.se = p.se;
    w.cu = p.cu;
    w.dispatch = ordinal_is_xcd_ ? p.xcd : 0;
    w.raw_dispatch_id = wf.dispatch_id();
    w.wg_id = wf.wg_id();
    w.wave_in_group = wf.wave_in_group();
    const auto &c = wf.wg_coord();
    w.wg_coord[0] = c[0];
    w.wg_coord[1] = c[1];
    w.wg_coord[2] = c[2];
    w.slot = wf.wf_id();
    w.generation = wf.dispatch_generation();
    w.sgpr_base = wf.sgpr_alloc().base;
    w.vgpr_base = wf.vgpr_alloc().base;
    w.lds_base = wf.lds_base();
    w.lds_size = wf.lds_size();
  }

  void count(const Instruction &inst, amdgpu::Wavefront &wf) {
    std::lock_guard<std::mutex> lk(obs_.mu);
    ++obs_.instructions;
    ++obs_.mnemonics[std::string(inst.mnemonic())];
    WaveRec w;
    identity(wf, w);
    auto it = obs_.resident.find(key(w));
    if (it != obs_.resident.end())
      ++it->second.insts;
  }

  void finish(amdgpu::Wavefront &wf, const char *how) {
    std::lock_guard<std::mutex> lk(obs_.mu);
    WaveRec w;
    identity(wf, w);
    auto it = obs_.resident.find(key(w));
    if (it != obs_.resident.end()) {
      w.dispatch_seq = it->second.dispatch_seq;
      w.insts = it->second.insts;
      w.traps = it->second.traps;
      obs_.resident.erase(it);
    }
    w.end_seq = seq_++;
    w.end = how;
    w.exec_error = exec_error_name(static_cast<unsigned>(wf.instruction_execution_error()));
    w.pc = wf.pc;
    w.exec = wf.exec_raw();
    w.vcc = wf.vcc();
    w.flat_scratch = wf.scratch_base();
    w.m0 = wf.m0();
    w.status = wf.status_raw();
    w.mode = wf.mode_raw();
    w.trapsts = wf.trapsts();
    w.wf_size = wf.wf_size();
    w.num_sgprs = wf.num_sgprs();
    w.num_vgprs = wf.num_vgprs();
    w.accum_base = wf.accum_vgpr_base();
    for (unsigned i = 0; i < 16; ++i)
      w.ttmp[i] = wf.ttmp(i);
    const amdgpu::RegisterAccess regs(wf);
    const uint32_t sbase = wf.sgpr_alloc().base;
    for (uint32_t i = 0; i < w.num_sgprs; ++i)
      w.sgpr.push_back(regs.read_sgpr(sbase + i));
    // Unified allocation order, as oracle/baseline: v0.. (the architectural bank), then the
    // AccVGPR bank a0.. when ACCUM_OFFSET splits the allocation (wavefront.h:176-190).
    const uint32_t vbase = wf.vgpr_alloc().base;
    const auto bank = [&](uint32_t first, uint32_t n) {
      for (uint32_t r = 0; r < n; ++r) {
        std::vector<uint32_t> lanes(w.wf_size);
        for (uint32_t lane = 0; lane < w.wf_size; ++lane)
          lanes[lane] = regs.read_vgpr(vbase + first + r, lane);
        w.vgpr.push_back(std::move(lanes));
      }
    };
    const auto arch = wf.vgpr_bank(false);
    bank(arch.base, arch.count);
    if (w.accum_base != 0) {
      const auto acc = wf.vgpr_bank(true);
      bank(acc.base, acc.count);
    }
    if (w.end == "halted")
      ++obs_.halted;
    else
      ++obs_.cancelled;
    obs_.waves.push_back(std::move(w));
  }

  Observed &obs_;
  bool trace_;
  std::unordered_map<uint64_t, CuPlace> places_;
  bool ordinal_is_xcd_;
  uint64_t seq_ = 0;
};

std::vector<uint8_t> as_bytes(const void *p, size_t n) {
  const auto *b = static_cast<const uint8_t *>(p);
  return std::vector<uint8_t>(b, b + n);
}

template <typename T> std::vector<uint8_t> vec_bytes(const std::vector<T> &v) {
  return as_bytes(v.data(), v.size() * sizeof(T));
}

/// Forwards load_image to the simulator memory and records every loaded range as a code region.
template <typename Memory> struct RecordingLoader {
  Memory *mem;
  Launch *launch;
  void load_image(const uint8_t *src, size_t n, uint64_t addr) {
    mem->load_image(src, n, addr);
    Region r;
    r.name = "code+" + hex64(addr - launch->load_base);
    r.role = "code";
    r.addr = addr;
    r.init.assign(src, src + n);
    launch->regions.push_back(std::move(r));
  }
};

/// The launch's kernarg {u64 A, u64 B, u64 C, u32 N} with zero padding to 32 bytes (the
/// tests' aggregate; its padding is not read: kernarg_size 28).
std::vector<uint8_t> abc_kernarg(uint64_t a, uint64_t b, uint64_t c, uint32_t n) {
  std::vector<uint8_t> k(32, 0);
  std::memcpy(k.data() + 0, &a, 8);
  std::memcpy(k.data() + 8, &b, 8);
  std::memcpy(k.data() + 16, &c, 8);
  std::memcpy(k.data() + 24, &n, 4);
  return k;
}

constexpr uint64_t KD_ADDR = 0x10000;
constexpr uint64_t A_ADDR = 0x100000, B_ADDR = 0x200000, C_ADDR = 0x300000;
constexpr uint64_t KERNARG_ADDR = 0x400000, SIGNAL_ADDR = 0x500000;
constexpr uint32_t SIGNAL_VALUE_OFFSET = 8; // amd_signal_t::value

void add_region(Launch &l, const char *name, const char *role, uint64_t addr,
                std::vector<uint8_t> bytes, bool observed) {
  Region r;
  r.name = name;
  r.role = role;
  r.addr = addr;
  r.init = std::move(bytes);
  r.observed = observed;
  l.regions.push_back(std::move(r));
}

/// Inputs of the vector_add and matmul launches (vector_add_test.cpp:119-129,
/// matmul_test.cpp:304-308, oracle/baseline native_launch.cpp:343-353), and of the
/// virtual_lds_smoke launch (cdna4_to_cdna3_dispatch_test.cpp:1078-1146: input[i] =
/// 0x13572468 ^ (i * 0x045d9f3b), four output words per work item preset to 0xdeadbeef,
/// kernarg {u64 input, u64 output, u32 workgroup_size} with 4 zero padding bytes) over the
/// whole grid.
bool make_inputs(const Args &a, Launch &l) {
  if (a.inputs == "virtual_lds") {
    std::vector<uint32_t> in(a.grid), out(static_cast<size_t>(a.grid) * 4, 0xDEADBEEFu);
    for (uint32_t i = 0; i < a.grid; ++i)
      in[i] = 0x13572468u ^ (i * 0x045d9f3bu);
    add_region(l, "input", "input", A_ADDR, vec_bytes(in), true);
    add_region(l, "output", "output", C_ADDR, vec_bytes(out), true);
    std::vector<uint8_t> k(24, 0);
    const uint64_t ia = A_ADDR, oa = C_ADDR;
    const uint32_t ws = a.block;
    std::memcpy(k.data() + 0, &ia, 8);
    std::memcpy(k.data() + 8, &oa, 8);
    std::memcpy(k.data() + 16, &ws, 4);
    add_region(l, "kernarg", "kernarg", KERNARG_ADDR, std::move(k), false);
    return true;
  }
  if (a.inputs == "vector_add") {
    std::vector<float> A(a.n), B(a.n), C(a.n, 0.0f);
    for (uint32_t i = 0; i < a.n; ++i) {
      A[i] = static_cast<float>(i % 97) * 0.1f;
      B[i] = static_cast<float>(i % 61) * 0.2f;
    }
    add_region(l, "A", "input", A_ADDR, vec_bytes(A), true);
    add_region(l, "B", "input", B_ADDR, vec_bytes(B), true);
    add_region(l, "C", "output", C_ADDR, vec_bytes(C), true);
  } else if (a.inputs == "matmul" || a.inputs == "matmul-guard") {
    const size_t e = static_cast<size_t>(a.n) * a.n;
    std::vector<float> A(e), B(e);
    for (size_t i = 0; i < e; ++i) {
      A[i] = static_cast<float>(i % 17) * 0.1f;
      B[i] = static_cast<float>(i % 13) * 0.1f;
    }
    add_region(l, "A", "input", A_ADDR, vec_bytes(A), true);
    add_region(l, "B", "input", B_ADDR, vec_bytes(B), true);
    if (a.inputs == "matmul") {
      std::vector<float> C(e, 0.0f);
      add_region(l, "C", "output", C_ADDR, vec_bytes(C), true);
    } else {
      std::vector<uint32_t> C(e + 64, 0xa5a5a5a5u);
      add_region(l, "C", "output", C_ADDR, vec_bytes(C), true);
    }
  } else {
    return false;
  }
  add_region(l, "kernarg", "kernarg", KERNARG_ADDR, abc_kernarg(A_ADDR, B_ADDR, C_ADDR, a.n),
             false);
  return true;
}

hsa_kernel_dispatch_packet_t packet(uint16_t header_extra, uint32_t grid, uint16_t block,
                                    uint64_t kernel_object, uint64_t kernarg, uint64_t signal) {
  hsa_kernel_dispatch_packet_t pkt{};
  pkt.header = static_cast<uint16_t>(HSA_PACKET_TYPE_KERNEL_DISPATCH | header_extra);
  pkt.setup = 1;
  pkt.workgroup_size_x = block;
  pkt.workgroup_size_y = 1;
  pkt.workgroup_size_z = 1;
  pkt.grid_size_x = grid;
  pkt.grid_size_y = 1;
  pkt.grid_size_z = 1;
  pkt.kernel_object = kernel_object;
  pkt.kernarg_address = reinterpret_cast<void *>(kernarg);
  pkt.completion_signal.handle = signal;
  return pkt;
}

uint16_t fence(const std::string &scope, unsigned shift) {
  uint16_t s = HSA_FENCE_SCOPE_NONE;
  if (scope == "agent")
    s = HSA_FENCE_SCOPE_AGENT;
  else if (scope == "system")
    s = HSA_FENCE_SCOPE_SYSTEM;
  return static_cast<uint16_t>(s << shift);
}

std::unordered_map<uint64_t, CuPlace> cu_places(SoC *soc) {
  std::unordered_map<uint64_t, CuPlace> m;
  for (uint32_t xi = 0; xi < soc->num_xcds(); ++xi) {
    auto *xcd = soc->xcd(xi);
    for (uint32_t si = 0; si < xcd->num_shader_engines(); ++si) {
      auto *se = xcd->shader_engine(si);
      for (uint32_t ci = 0; ci < se->num_compute_units(); ++ci)
        m[static_cast<uint64_t>(se->compute_unit(ci)->id())] = {xi, si, ci};
    }
  }
  return m;
}

template <typename F> void for_each_cu(SoC *soc, F f) {
  for (uint32_t xi = 0; xi < soc->num_xcds(); ++xi) {
    auto *xcd = soc->xcd(xi);
    for (uint32_t si = 0; si < xcd->num_shader_engines(); ++si) {
      auto *se = xcd->shader_engine(si);
      for (uint32_t ci = 0; ci < se->num_compute_units(); ++ci)
        f(se->compute_unit(ci));
    }
  }
}

void exit_outcome(const simdojo::SimulationEngine &engine, Outcome &out) {
  const auto &ex = engine.last_exit();
  switch (ex.reason) {
  case simdojo::ExitReason::COMPLETED:
    out.engine = "completed";
    break;
  case simdojo::ExitReason::EXIT_REQUEST:
    out.engine = "exit-request";
    break;
  default:
    out.engine = "interrupted";
    break;
  }
  out.exit_code = ex.code;
  out.exit_message = ex.message;
}

/// Load the config, build the engine (threads, optional XCD partition) and attach the observer.
struct Sim {
  config::LoadedConfig loaded;
  std::unique_ptr<simdojo::SimulationEngine> engine;
  SoC *soc = nullptr;
  amdgpu::GpuMemory *mem = nullptr;
};

bool make_sim(const Args &a, Launch &l, Sim &s, std::string &err) {
  util::StringDiagnostic diag;
  auto loaded_or = a.host_threads == "auto"
                       ? config::load_config(a.config, kEmbeddedSchema, diag.emitter())
                       : config::load_config(a.config, kEmbeddedSchema, diag.emitter(),
                                             static_cast<uint32_t>(std::stoul(a.host_threads)));
  if (loaded_or.failed()) {
    err = "load_config: " + diag.message();
    return false;
  }
  s.loaded = std::move(loaded_or).value();
  s.soc = s.loaded.soc();
  s.mem = s.loaded.memory();
  s.loaded.engine_config.num_threads = a.engine_threads;
  if (a.dispatch_threads)
    s.soc->set_dispatch_threads(a.dispatch_threads);
  s.engine = std::make_unique<simdojo::SimulationEngine>(s.loaded.engine_config);
  s.engine->topology().set_root(s.loaded.take_root());
  if (s.loaded.wire_links(s.engine->topology(), diag.emitter()).failed()) {
    err = "wire_links: " + diag.message();
    return false;
  }
  if (a.partition_by_xcd &&
      !amdgpu::partition_topology_by_xcds(s.engine->topology(), s.soc, a.engine_threads)) {
    err = "partition_topology_by_xcds failed";
    return false;
  }
  if (s.engine->create(diag.emitter()).failed()) {
    err = "engine create: " + diag.message();
    return false;
  }
  l.engine_threads = a.engine_threads;
  l.partition_by_xcd = a.partition_by_xcd;
  l.dispatch_threads = s.soc->dispatch_threads(); // effective CPU dispatch threads
  l.load_config_host_threads = a.host_threads;
  l.cpu_limit = a.cpu_limit;
  if (a.cpu_limit == "baseline")
    for_each_cu(s.soc, [](amdgpu::ComputeUnitCore *cu) {
      cu->limit_arithmetic_cpu_level(RJ_CPU_BASELINE);
    });
  for_each_cu(s.soc, [&](amdgpu::ComputeUnitCore *cu) { ++l.cu_flags[cu->arithmetic_flags()]; });
  return true;
}

void attach(const Args &a, SoC *soc, Observed &obs, bool ordinal_is_xcd) {
  auto group = std::make_shared<ExecutionPluginGroup>(PluginSinkConfig{});
  (void)group->add(std::make_unique<Observer>(obs, a.trace, cu_places(soc), ordinal_is_xcd));
  soc->set_plugin_group(group);
}

/// Load the gfx950 code object as the test does and record the loaded ranges.
bool load_code(const Args &a, Launch &l, amdgpu::GpuMemory *mem, uint64_t base, std::string &err) {
  Executable exec(a.artifact);
  if (!exec.is_valid() || exec.num_code_objects(ROCJITSU_CODE_TARGET_GFX950) == 0) {
    err = "no gfx950 code object in " + a.artifact;
    return false;
  }
  const auto *co = exec.code_object(ROCJITSU_CODE_TARGET_GFX950, 0);
  l.device_elf = as_bytes(co->image_data(), co->image_size());
  l.load_base = base;
  RecordingLoader<amdgpu::GpuMemory> loader{mem, &l};
  if (a.load == "segments") {
    if (!co->load_to_memory(&loader, base)) {
      err = "load_to_memory failed";
      return false;
    }
  } else if (a.load == "sections") {
    // vector_add_test.cpp:100-108: .rodata and .text at base + vaddr.
    for (const auto *sec : co->rodata_sections())
      loader.load_image(reinterpret_cast<const uint8_t *>(sec->data()), sec->size(),
                        base + sec->vaddr());
    for (const auto *sec : co->text_sections())
      loader.load_image(reinterpret_cast<const uint8_t *>(sec->data()), sec->size(),
                        base + sec->vaddr());
  } else {
    err = "unknown --load " + a.load;
    return false;
  }
  const uint64_t kd = co->kernel_descriptor_offset(a.kernel);
  if (kd == 0) {
    err = "kernel descriptor " + a.kernel + ".kd not found";
    return false;
  }
  l.kernel_object = base + kd;
  l.kernel_descriptor.resize(64);
  mem->read_block(l.kernel_object, std::span<uint8_t>(l.kernel_descriptor.data(), 64));
  return true;
}

void load_regions(amdgpu::GpuMemory *mem, Launch &l) {
  for (const auto &r : l.regions)
    if (r.role != "code")
      mem->load_image(r.init.data(), r.init.size(), r.addr);
}

void read_back(amdgpu::GpuMemory *mem, Launch &l) {
  for (auto &r : l.regions) {
    if (!r.observed)
      continue;
    r.final.resize(r.init.size());
    mem->read_block(r.addr, std::span<uint8_t>(r.final.data(), r.final.size()));
  }
}

void finish_sim(Sim &s, Launch &l, Outcome &out) {
  exit_outcome(*s.engine, out);
  s.soc->flush_all();
  read_back(s.mem, l);
  for_each_cu(s.soc, [&](amdgpu::ComputeUnitCore *cu) { out.any_cu_active_after |= cu->has_active_wfs(); });
  out.wgs_per_xcd = s.soc->dispatched_workgroups_per_xcd();
  if (l.signal_initial >= 0)
    out.signal_after = static_cast<int64_t>(s.mem->read64(l.signal_addr + SIGNAL_VALUE_OFFSET));
}

int run_aql(const Args &a, Launch &l, Outcome &out, Observed &obs) {
  std::string err;
  Sim s;
  if (!make_sim(a, l, s, err) || !load_code(a, l, s.mem, KD_ADDR, err)) {
    std::fprintf(stderr, "kernelrec: %s\n", err.c_str());
    return 2;
  }
  if (!make_inputs(a, l)) {
    std::fprintf(stderr, "kernelrec: unknown --inputs %s\n", a.inputs.c_str());
    return 2;
  }
  const uint32_t nx = s.soc->num_xcds();
  if (a.driver == "fanout-primed") {
    // vector_add_test.cpp:438-458: stale -1.0f inputs reach the backing store and every XCD's
    // L2, then the real inputs are written behind the caches.
    l.prime = "A and B as -1.0f (0xbf800000) pulled through every XCD L2 before the real inputs "
              "were written to the backing store";
    const Region *ra = nullptr, *rb = nullptr;
    for (const auto &r : l.regions) {
      if (r.name == "A")
        ra = &r;
      if (r.name == "B")
        rb = &r;
    }
    std::vector<float> stale(ra->init.size() / 4, -1.0f);
    s.mem->load_image(reinterpret_cast<const uint8_t *>(stale.data()), ra->init.size(), A_ADDR);
    s.mem->load_image(reinterpret_cast<const uint8_t *>(stale.data()), rb->init.size(), B_ADDR);
    for (const auto &r : l.regions)
      if (r.name == "C" || r.name == "kernarg")
        s.mem->load_image(r.init.data(), r.init.size(), r.addr);
    std::vector<uint8_t> sink(ra->init.size());
    for (uint32_t xi = 0; xi < nx; ++xi) {
      auto *l2 = s.soc->xcd(xi)->l2_cache();
      l2->read(A_ADDR, sink.data(), static_cast<uint32_t>(sink.size()));
      l2->read(B_ADDR, sink.data(), static_cast<uint32_t>(sink.size()));
    }
    s.mem->load_image(ra->init.data(), ra->init.size(), A_ADDR);
    s.mem->load_image(rb->init.data(), rb->init.size(), B_ADDR);
  } else {
    load_regions(s.mem, l);
  }
  if (a.signal >= 0) {
    // amd_signal_t: kind (written only when --signal-kind is given), value.
    l.signal_addr = SIGNAL_ADDR;
    l.signal_initial = a.signal;
    l.signal_kind = a.signal_kind;
    if (a.signal_kind >= 0)
      s.mem->write64(SIGNAL_ADDR, static_cast<uint64_t>(a.signal_kind));
    s.mem->write64(SIGNAL_ADDR + SIGNAL_VALUE_OFFSET, static_cast<uint64_t>(a.signal));
  }
  attach(a, s.soc, obs, a.driver == "per-xcd");
  const uint64_t sig = a.signal >= 0 ? SIGNAL_ADDR : 0;
  const uint16_t fences = static_cast<uint16_t>(fence(a.acquire, HSA_PACKET_HEADER_SCACQUIRE_FENCE_SCOPE) |
                                                fence(a.release, HSA_PACKET_HEADER_SCRELEASE_FENCE_SCOPE));
  std::vector<std::unique_ptr<test::AqlQueue>> queues;
  if (a.driver == "per-xcd") {
    // vector_add_test.cpp:139-147, matmul_test.cpp:168-180.
    const uint32_t per = a.total_wgs / nx;
    for (uint32_t xi = 0; xi < nx; ++xi) {
      auto *cp = s.soc->xcd(xi)->command_processor();
      cp->set_workgroup_id_offset(xi * per);
      const uint64_t ring = 0xF0000000ULL + xi * 0x100000ULL;
      auto q = std::make_unique<test::AqlQueue>(s.mem, cp, ring, 4096, ring + 0x10000,
                                                ring + 0x10008, ring + 0x10010);
      auto pkt = packet(fences, per * a.block, static_cast<uint16_t>(a.block), l.kernel_object,
                        KERNARG_ADDR, sig);
      q->submit(pkt);
      l.dispatches.push_back({xi, "per-xcd", xi, xi * per, as_bytes(&pkt, sizeof pkt)});
      queues.push_back(std::move(q));
    }
  } else if (a.driver == "single") {
    auto *cp = s.soc->xcd(0)->command_processor();
    cp->set_workgroup_id_offset(0);
    const uint64_t ring = 0xF0000000ULL;
    auto q = std::make_unique<test::AqlQueue>(s.mem, cp, ring, 4096, ring + 0x10000,
                                              ring + 0x10008, ring + 0x10010);
    auto pkt = packet(fences, a.grid, static_cast<uint16_t>(a.block), l.kernel_object,
                      KERNARG_ADDR, sig);
    q->submit(pkt);
    l.dispatches.push_back({0, "single", 0, 0, as_bytes(&pkt, sizeof pkt)});
    queues.push_back(std::move(q));
  } else if (a.driver == "fanout" || a.driver == "fanout-primed") {
    auto *cp = s.soc->assign_queue_owner_cp(0);
    if (!cp) {
      std::fprintf(stderr, "kernelrec: no command processor owns the fan-out queue\n");
      return 2;
    }
    auto q = test::make_fanout_queue(s.mem, cp);
    auto pkt = packet(fences, a.grid, static_cast<uint16_t>(a.block), l.kernel_object,
                      KERNARG_ADDR, sig);
    q->submit(pkt);
    l.dispatches.push_back({0, "fanout", 0, 0, as_bytes(&pkt, sizeof pkt)});
    queues.push_back(std::move(q));
  } else {
    std::fprintf(stderr, "kernelrec: unknown --driver %s\n", a.driver.c_str());
    return 2;
  }
  s.engine->run();
  finish_sim(s, l, out);
  return 0;
}

// ---- kfd-scratch: xcd_fanout_kfd_test.cpp:59-396 -------------------------------------------

constexpr uint32_t kGpuId = 38144;
constexpr size_t kPage = 4096;
constexpr size_t kImageOffset = 0;
constexpr size_t kImageSize = 1u << 20;
constexpr size_t kOutOffset = kImageOffset + kImageSize;
constexpr size_t kOutSize = 128u << 10;
constexpr size_t kKernargOffset = kOutOffset + kOutSize;
constexpr size_t kRingOffset = kKernargOffset + kPage;
constexpr size_t kRingSize = 8192;
constexpr size_t kQueueDescOffset = kRingOffset + kRingSize;
constexpr size_t kSignalOffset = kQueueDescOffset + kPage;
constexpr size_t kArenaSize = kSignalOffset + kPage;
constexpr size_t kScratchAlign = 1u << 16;
constexpr size_t kScratchSize = 8u << 20;
/// Fixed host (= GPU) addresses of the two arenas, in place of the test's static arrays, so
/// that every recorded address is the same on every run.
constexpr uint64_t kArenaVa = 0x5a0000000000ULL;
constexpr uint64_t kScratchVa = 0x5a0100000000ULL;
static_assert(kScratchVa % kScratchAlign == 0);

struct HostImageLoader {
  uint8_t *base;
  size_t size;
  Launch *launch;
  bool ok = true;
  void load_image(const uint8_t *src, size_t n, uint64_t addr) {
    const uint64_t offset = addr - reinterpret_cast<uint64_t>(base);
    if (offset > size || n > size - offset) {
      ok = false;
      return;
    }
    std::memcpy(base + offset, src, n);
    Region r;
    r.name = "code+" + hex64(addr - launch->load_base);
    r.role = "code";
    r.addr = addr;
    r.init.assign(src, src + n);
    launch->regions.push_back(std::move(r));
  }
};

bool map_userptr(SimulatedKfd *driver, uint32_t pid, void *host, size_t size) {
  kfd_ioctl_alloc_memory_of_gpu_args alloc{};
  alloc.va_addr = reinterpret_cast<uint64_t>(host);
  alloc.mmap_offset = reinterpret_cast<uint64_t>(host);
  alloc.size = size;
  alloc.gpu_id = kGpuId;
  alloc.flags = KFD_IOC_ALLOC_MEM_FLAGS_USERPTR | KFD_IOC_ALLOC_MEM_FLAGS_WRITABLE;
  if (driver->ioctl(pid, AMDKFD_IOC_ALLOC_MEMORY_OF_GPU, &alloc) != 0)
    return false;
  uint32_t gpu_id = kGpuId;
  kfd_ioctl_map_memory_to_gpu_args map{};
  map.handle = alloc.handle;
  map.n_devices = 1;
  map.device_ids_array_ptr = reinterpret_cast<uint64_t>(&gpu_id);
  return driver->ioctl(pid, AMDKFD_IOC_MAP_MEMORY_TO_GPU, &map) == 0 && map.n_success == 1;
}

uint8_t *fixed_map(uint64_t va, size_t size) {
  void *p = ::mmap(reinterpret_cast<void *>(va), size, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (p == MAP_FAILED || reinterpret_cast<uint64_t>(p) != va)
    return nullptr;
  return static_cast<uint8_t *>(p);
}

int run_kfd(const Args &a, Launch &l, Outcome &out, Observed &obs) {
  util::StringDiagnostic diag;
  auto loaded_or = a.host_threads == "auto"
                       ? config::load_config(a.config, kEmbeddedSchema, diag.emitter())
                       : config::load_config(a.config, kEmbeddedSchema, diag.emitter(),
                                             static_cast<uint32_t>(std::stoul(a.host_threads)));
  if (loaded_or.failed()) {
    std::fprintf(stderr, "kernelrec: load_config: %s\n", diag.message().c_str());
    return 2;
  }
  auto loaded = std::move(loaded_or).value();
  SoC *soc = loaded.soc();
  auto root = loaded.take_root();
  loaded.engine_config.max_ticks = 0;
  loaded.engine_config.await_primaries = true;
  loaded.engine_config.num_threads = 1;
  l.engine_threads = 1;
  l.load_config_host_threads = a.host_threads;
  l.cpu_limit = a.cpu_limit;
  auto engine = std::make_unique<simdojo::SimulationEngine>(loaded.engine_config);
  auto soc_root = std::unique_ptr<SoC>(static_cast<SoC *>(root.release()));
  auto vm = std::make_unique<VirtualMachine>(std::move(soc_root));
  SimulatedKfd *driver = vm->driver();
  engine->topology().set_root(std::move(vm));
  if (loaded.wire_links(engine->topology(), diag.emitter()).failed()) {
    std::fprintf(stderr, "kernelrec: wire_links: %s\n", diag.message().c_str());
    return 2;
  }
  soc->wire_backing(engine->topology());
  if (engine->create(diag.emitter()).failed()) {
    std::fprintf(stderr, "kernelrec: engine create: %s\n", diag.message().c_str());
    return 2;
  }
  engine->register_as_primary();
  if (a.dispatch_threads)
    soc->set_dispatch_threads(a.dispatch_threads);
  l.dispatch_threads = soc->dispatch_threads();
  if (a.cpu_limit == "baseline")
    for_each_cu(soc, [](amdgpu::ComputeUnitCore *cu) { cu->limit_arithmetic_cpu_level(RJ_CPU_BASELINE); });
  for_each_cu(soc, [&](amdgpu::ComputeUnitCore *cu) { ++l.cu_flags[cu->arithmetic_flags()]; });
  const uint32_t nx = soc->num_xcds();
  if (!driver->setup_topology(loaded.device, nx)) {
    std::fprintf(stderr, "kernelrec: kfd setup_topology failed\n");
    return 2;
  }
  if (driver->open() < 0) {
    std::fprintf(stderr, "kernelrec: kfd open failed\n");
    return 2;
  }
  const uint32_t pid = driver->open_process();
  uint8_t *scratch = fixed_map(kScratchVa, kScratchSize);
  uint8_t *arena = fixed_map(kArenaVa, kArenaSize);
  if (!pid || !scratch || !arena || !map_userptr(driver, pid, scratch, kScratchSize) ||
      !map_userptr(driver, pid, arena, kArenaSize)) {
    std::fprintf(stderr, "kernelrec: kfd process / arena setup failed\n");
    return 2;
  }
  kfd_ioctl_set_scratch_backing_va_args sb{};
  sb.gpu_id = kGpuId;
  sb.va_addr = kScratchVa >> 16;
  if (driver->ioctl(pid, AMDKFD_IOC_SET_SCRATCH_BACKING_VA, &sb) != 0) {
    std::fprintf(stderr, "kernelrec: SET_SCRATCH_BACKING_VA failed\n");
    return 2;
  }

  Executable exec(a.artifact);
  if (!exec.is_valid() || exec.num_code_objects(ROCJITSU_CODE_TARGET_GFX950) == 0) {
    std::fprintf(stderr, "kernelrec: no gfx950 code object in %s\n", a.artifact.c_str());
    return 2;
  }
  const auto *co = exec.code_object(ROCJITSU_CODE_TARGET_GFX950, 0);
  l.device_elf = as_bytes(co->image_data(), co->image_size());
  uint8_t *image = arena + kImageOffset;
  l.load_base = reinterpret_cast<uint64_t>(image);
  HostImageLoader loader{image, kImageSize, &l};
  co->load_to_memory(&loader, reinterpret_cast<uint64_t>(image));
  const uint64_t kd_off = co->kernel_descriptor_offset(a.kernel);
  if (!loader.ok || kd_off == 0) {
    std::fprintf(stderr, "kernelrec: code object load failed\n");
    return 2;
  }
  l.kernel_object = reinterpret_cast<uint64_t>(image) + kd_off;
  l.kernel_descriptor = as_bytes(reinterpret_cast<const void *>(l.kernel_object), 64);
  amdhsa::kernel_descriptor_t kd{};
  std::memcpy(&kd, reinterpret_cast<const void *>(l.kernel_object), sizeof kd);

  auto *outp = reinterpret_cast<uint32_t *>(arena + kOutOffset);
  struct Kernarg {
    uint64_t out;
    uint32_t n;
    uint32_t workgroup_size;
  } karg{reinterpret_cast<uint64_t>(outp), a.grid, a.block};
  std::memcpy(arena + kKernargOffset, &karg, sizeof karg);
  add_region(l, "out", "output", reinterpret_cast<uint64_t>(outp),
             std::vector<uint8_t>(static_cast<size_t>(a.grid) * 4, 0), true);
  add_region(l, "kernarg", "kernarg", reinterpret_cast<uint64_t>(arena + kKernargOffset),
             as_bytes(&karg, sizeof karg), false);
  auto *signal = reinterpret_cast<uint64_t *>(arena + kSignalOffset);
  std::atomic_ref<uint64_t>(signal[1]).store(static_cast<uint64_t>(a.signal));
  l.signal_kind = a.signal_kind;
  if (a.signal_kind >= 0)
    std::atomic_ref<uint64_t>(signal[0]).store(static_cast<uint64_t>(a.signal_kind));
  l.signal_addr = reinterpret_cast<uint64_t>(signal);
  l.signal_initial = a.signal;

  const long page = ::sysconf(_SC_PAGESIZE);
  void *doorbell_page =
      driver->mmap(pid, nullptr, static_cast<size_t>(page), PROT_READ | PROT_WRITE, MAP_SHARED,
                   static_cast<off_t>(KFD_MMAP_TYPE_DOORBELL | kfd_mmap_gpu_id(kGpuId)));
  if (doorbell_page == MAP_FAILED) {
    std::fprintf(stderr, "kernelrec: doorbell mmap failed: %s\n", std::strerror(errno));
    return 2;
  }
  auto *ring = arena + kRingOffset;
  auto *queue_desc = reinterpret_cast<amd_queue_t *>(arena + kQueueDescOffset);
  kfd_ioctl_create_queue_args create{};
  create.gpu_id = kGpuId;
  create.queue_type = KFD_IOC_QUEUE_TYPE_COMPUTE_AQL;
  create.ring_base_address = reinterpret_cast<uint64_t>(ring);
  create.ring_size = static_cast<uint32_t>(kRingSize);
  create.read_pointer_address = reinterpret_cast<uint64_t>(&queue_desc->read_dispatch_id);
  queue_desc->scratch_backing_memory_location = kScratchVa;
  const uint64_t wave_stride =
      ((uint64_t{kd.private_segment_fixed_size} * a.block + 1023) / 1024) * 1024;
  constexpr uint32_t slots_per_xcc = 4;
  const uint32_t granule = isa_properties(soc->arch()).compute_tmpring_wavesize_granule;
  queue_desc->compute_tmpring_size =
      slots_per_xcc | (static_cast<uint32_t>(wave_stride / granule) << 12);
  create.write_pointer_address = reinterpret_cast<uint64_t>(&queue_desc->write_dispatch_id);
  create.queue_percentage = 100;
  if (driver->ioctl(pid, AMDKFD_IOC_CREATE_QUEUE, &create) != 0) {
    std::fprintf(stderr, "kernelrec: CREATE_QUEUE failed\n");
    return 2;
  }
  l.scratch_backing = kScratchVa;
  l.scratch_size = kScratchSize;
  l.compute_tmpring_size = queue_desc->compute_tmpring_size;

  attach(a, soc, obs, false);
  std::thread sim([&] { engine->run(); });

  auto pkt = packet(static_cast<uint16_t>(fence(a.acquire, HSA_PACKET_HEADER_SCACQUIRE_FENCE_SCOPE) |
                                          fence(a.release, HSA_PACKET_HEADER_SCRELEASE_FENCE_SCOPE)),
                    a.grid, static_cast<uint16_t>(a.block), l.kernel_object,
                    reinterpret_cast<uint64_t>(arena + kKernargOffset), l.signal_addr);
  pkt.private_segment_size = kd.private_segment_fixed_size;
  std::memcpy(ring, &pkt, sizeof pkt);
  l.dispatches.push_back({0, "kfd-fanout", 0, 0, as_bytes(&pkt, sizeof pkt)});
  std::atomic_ref<uint64_t>(const_cast<uint64_t &>(queue_desc->write_dispatch_id))
      .store(1, std::memory_order_release);
  auto *doorbell = reinterpret_cast<uint64_t *>(static_cast<char *>(doorbell_page) +
                                                (create.doorbell_offset % static_cast<size_t>(page)));
  std::atomic_ref<uint64_t>(*doorbell).store(1, std::memory_order_release);
  const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(60);
  bool dropped = false;
  while (!(dropped = std::atomic_ref<uint64_t>(signal[1]).load(std::memory_order_acquire) ==
                     static_cast<uint64_t>(a.signal - 1)) &&
         std::chrono::steady_clock::now() < deadline)
    std::this_thread::sleep_for(std::chrono::milliseconds(1));
  engine->request_exit(dropped ? "recording finished" : "completion signal timeout (60 s)");
  sim.join();
  exit_outcome(*engine, out);
  // The run is ended by request_exit once the signal has dropped; that is the normal end here.
  // A timeout stays an exit-request.
  if (dropped && out.engine == "exit-request" && out.exit_message == "recording finished")
    out.engine = "completed";
  out.signal_after = static_cast<int64_t>(std::atomic_ref<uint64_t>(signal[1]).load());
  for_each_cu(soc, [&](amdgpu::ComputeUnitCore *cu) { out.any_cu_active_after |= cu->has_active_wfs(); });
  out.wgs_per_xcd = soc->dispatched_workgroups_per_xcd();
  for (auto &r : l.regions)
    if (r.observed)
      r.final = as_bytes(reinterpret_cast<const void *>(r.addr), r.init.size());
  driver->close();
  return 0;
}

} // namespace

int run_launch(const Args &a, Launch &l, Outcome &out, Observed &obs) {
  l.fixture = a.fixture;
  l.corpus = a.corpus;
  l.driver = a.driver;
  l.artifact = a.artifact_label.empty() ? a.artifact : a.artifact_label;
  l.kernel = a.kernel;
  l.config = a.config_label.empty() ? a.config : a.config_label;
  l.load = a.load;
  if (a.driver == "kfd-scratch")
    return run_kfd(a, l, out, obs);
  return run_aql(a, l, out, obs);
}

} // namespace kernelrec
