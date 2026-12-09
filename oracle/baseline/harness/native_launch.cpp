// SPDX-License-Identifier: MIT
//
// Native gfx950 baseline launch on the pinned rocjitsu (rocm-systems e74d2436).
//
// Loads one kernel fixture from its original code object, places it and its
// inputs in simulator GPU memory at fixed addresses, dispatches one AQL kernel
// packet on XCD 0 of gfx950_mi350x.json with one engine thread and one CPU
// dispatch thread, runs the engine to completion and writes what it observed:
//   launch.json          host probe, arithmetic policy, launch inputs, outcome,
//                        per-wave state at dispatch and at halt, per-PC
//                        instruction counts
//   code_object.elf      the device code object rocjitsu extracted and executed
//   memory_initial.bin   every resident GPU memory page once the packet and the
//                        doorbell are written, before engine->run()
//   memory_final.bin     every resident GPU memory page after flush_all()
// A memory image is a sequence of (uint64 little-endian page address, 4096
// bytes), sorted by address.
//
// Arithmetic CPU tier: --cpu-limit baseline calls
// ComputeUnitCore::limit_arithmetic_cpu_level(RJ_CPU_BASELINE) on every CU after
// engine creation (the call execution_fuzz_core.cpp:435 uses); --cpu-limit
// detected leaves the detected tier. RJ_FORCE_SCALAR is reported, not set.
//
// Built against the object files of the pinned Release build by
// tools/baseline/build_harness.py; never against a modified tree.

#include "aql_queue.h"

#include "embedded_schema.h"
#include "rocjitsu/base/rj_version.h"
#include "rocjitsu/code/executable.h"
#include "rocjitsu/config/config_loader.h"
#include "rocjitsu/isa/instruction.h"
#include "rocjitsu/vm/amdgpu/compute_unit.h"
#include "rocjitsu/vm/amdgpu/gpu_memory.h"
#include "rocjitsu/vm/amdgpu/register_access.h"
#include "rocjitsu/vm/amdgpu/shader_engine.h"
#include "rocjitsu/vm/amdgpu/wavefront.h"
#include "rocjitsu/vm/amdgpu/xcd.h"
#include "rocjitsu/vm/plugins/execution_plugin.h"
#include "rocjitsu/vm/plugins/execution_plugin_group.h"
#include "rocjitsu/vm/soc.h"
#include "rj_cpu/rj_cpu.h"
#include "util/diagnostic.h"
#include "util/simd_control.h"

#include "simdojo/sim/simulation.h"
#include "simdojo/sim/topology.h"

#include <cfenv>
#include <cmath>
#include <cpuid.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <gnu/libc-version.h>
#include <map>
#include <memory>
#include <mutex>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>
#include <xmmintrin.h>

namespace {

using namespace rocjitsu;

// Fixed launch layout (same addresses as tests/matmul_test.cpp:101-105).
constexpr uint64_t KD_ADDR = 0x10000; // code object load base
constexpr uint64_t A_ADDR = 0x100000;
constexpr uint64_t B_ADDR = 0x200000;
constexpr uint64_t C_ADDR = 0x300000;
constexpr uint64_t KERNARG_ADDR = 0x400000;
constexpr uint64_t SIGNAL_ADDR = 0x500000;
constexpr uint32_t SIGNAL_VALUE_OFFSET = 8; // amd_signal_t::value
constexpr uint64_t RING_ADDR = 0xF0000000ULL;
constexpr uint32_t RING_SIZE = 4096;
constexpr uint32_t C_CANARY = 0xA5A5A5A5u;
constexpr uint32_t C_GUARD_WORDS = 64;

std::string hex_bytes(const void *data, size_t n) {
  static const char *digits = "0123456789abcdef";
  const auto *p = static_cast<const uint8_t *>(data);
  std::string s;
  s.reserve(n * 2);
  for (size_t i = 0; i < n; ++i) {
    s.push_back(digits[p[i] >> 4]);
    s.push_back(digits[p[i] & 15]);
  }
  return s;
}

std::string hex64(uint64_t v) {
  char buf[32];
  std::snprintf(buf, sizeof(buf), "0x%016llx", static_cast<unsigned long long>(v));
  return buf;
}

std::string hex32(uint32_t v) {
  char buf[16];
  std::snprintf(buf, sizeof(buf), "0x%08x", v);
  return buf;
}

std::string quote(const std::string &s) {
  std::string out = "\"";
  for (char c : s) {
    switch (c) {
    case '"':
      out += "\\\"";
      break;
    case '\\':
      out += "\\\\";
      break;
    case '\n':
      out += "\\n";
      break;
    case '\t':
      out += "\\t";
      break;
    default:
      if (static_cast<unsigned char>(c) < 0x20) {
        char buf[8];
        std::snprintf(buf, sizeof(buf), "\\u%04x", c);
        out += buf;
      } else {
        out.push_back(c);
      }
    }
  }
  return out + "\"";
}

// Register state of one wave, read through RegisterAccess while the wave is resident.
struct WaveState {
  uint32_t dispatch_id = 0, wg_id = 0, wave_in_group = 0, wf_id = 0, wf_size = 0;
  uint64_t cu_id = 0;
  uint32_t se_id = 0, cu_in_array = 0;
  uint64_t pc = 0, exec = 0, vcc = 0, scratch_base = 0;
  uint32_t m0 = 0, status = 0, mode = 0, trapsts = 0, state = 0, exec_error = 0;
  uint32_t num_sgprs = 0, num_vgprs = 0, accum_vgpr_base = 0, lds_base = 0, lds_size = 0;
  uint64_t arithmetic_flags = 0;
  std::vector<uint32_t> sgprs;
  std::vector<uint32_t> ttmps;
  std::vector<std::vector<uint32_t>> vgprs; // [reg][lane]
};

WaveState capture(amdgpu::Wavefront &wf) {
  WaveState s;
  s.dispatch_id = wf.dispatch_id();
  s.wg_id = wf.wg_id();
  s.wave_in_group = wf.wave_in_group();
  s.wf_id = wf.wf_id();
  s.wf_size = wf.wf_size();
  s.cu_id = static_cast<uint64_t>(wf.cu().id());
  s.se_id = wf.cu().shader_engine_id();
  s.cu_in_array = wf.cu().shader_array_cu_id();
  s.pc = wf.pc;
  s.exec = wf.exec();
  s.vcc = wf.vcc();
  s.scratch_base = wf.scratch_base();
  s.m0 = wf.m0();
  s.status = wf.status_raw();
  s.mode = wf.mode_raw();
  s.trapsts = wf.trapsts();
  s.state = static_cast<uint32_t>(wf.state());
  s.exec_error = static_cast<uint32_t>(wf.instruction_execution_error());
  s.num_sgprs = wf.num_sgprs();
  s.num_vgprs = wf.num_vgprs();
  s.accum_vgpr_base = wf.accum_vgpr_base();
  s.lds_base = wf.lds_base();
  s.lds_size = wf.lds_size();
  s.arithmetic_flags = wf.cu().arithmetic_flags();
  const amdgpu::RegisterAccess regs(wf);
  const uint32_t sbase = wf.sgpr_alloc().base;
  for (uint32_t i = 0; i < s.num_sgprs; ++i) {
    s.sgprs.push_back(regs.read_sgpr(sbase + i));
  }
  for (uint32_t i = 0; i < 16; ++i) {
    s.ttmps.push_back(wf.ttmp(i));
  }
  // VGPRs in unified allocation order: v0.. below accum_vgpr_base, then the AccVGPRs a0... rocjitsu
  // keeps AccVGPR n at logical VGPR 256 + n (Wavefront::vgpr_bank, wavefront.h:181-187), not at
  // accum_vgpr_base + n. Without ACCUM_OFFSET (accum_vgpr_base 0) every register is a VGPR.
  const uint32_t vbase = wf.vgpr_alloc().base;
  const auto capture_bank = [&](uint32_t first, uint32_t count) {
    for (uint32_t r = 0; r < count; ++r) {
      std::vector<uint32_t> lanes;
      for (uint32_t lane = 0; lane < s.wf_size; ++lane) {
        lanes.push_back(regs.read_vgpr(vbase + first + r, lane));
      }
      s.vgprs.push_back(std::move(lanes));
    }
  };
  const auto arch = wf.vgpr_bank(false);
  capture_bank(arch.base, arch.count);
  if (s.accum_vgpr_base != 0) {
    const auto acc = wf.vgpr_bank(true);
    capture_bank(acc.base, acc.count);
  }
  return s;
}

std::string wave_json(const WaveState &s, uint64_t code_base) {
  std::ostringstream o;
  o << "{\"dispatch_id\":" << s.dispatch_id << ",\"wg_id\":" << s.wg_id
    << ",\"wave_in_group\":" << s.wave_in_group << ",\"placement\":{\"cu_component\":" << s.cu_id
    << ",\"shader_engine\":" << s.se_id << ",\"shader_array_cu\":" << s.cu_in_array
    << ",\"wf_slot\":" << s.wf_id << "},\"wf_size\":" << s.wf_size
    << ",\"pc_offset\":" << quote(hex64(s.pc - code_base)) << ",\"exec\":" << quote(hex64(s.exec))
    << ",\"vcc\":" << quote(hex64(s.vcc)) << ",\"m0\":" << quote(hex32(s.m0))
    << ",\"status\":" << quote(hex32(s.status)) << ",\"mode\":" << quote(hex32(s.mode))
    << ",\"trapsts\":" << quote(hex32(s.trapsts)) << ",\"wf_state\":" << s.state
    << ",\"instruction_execution_error\":" << s.exec_error
    << ",\"scratch_base\":" << quote(hex64(s.scratch_base)) << ",\"lds_base\":" << s.lds_base
    << ",\"lds_size\":" << s.lds_size << ",\"num_sgprs\":" << s.num_sgprs
    << ",\"num_vgprs\":" << s.num_vgprs << ",\"accum_vgpr_base\":" << s.accum_vgpr_base
    << ",\"arithmetic_flags\":" << quote(hex64(s.arithmetic_flags)) << ",\"sgprs\":[";
  for (size_t i = 0; i < s.sgprs.size(); ++i) {
    o << (i ? "," : "") << quote(hex32(s.sgprs[i]));
  }
  o << "],\"ttmps\":[";
  for (size_t i = 0; i < s.ttmps.size(); ++i) {
    o << (i ? "," : "") << quote(hex32(s.ttmps[i]));
  }
  // One little-endian hex string of wf_size words per VGPR, lane 0 first.
  o << "],\"vgprs\":[";
  for (size_t r = 0; r < s.vgprs.size(); ++r) {
    o << (r ? "," : "") << quote(hex_bytes(s.vgprs[r].data(), s.vgprs[r].size() * 4));
  }
  o << "]}";
  return o.str();
}

struct InstRecord {
  std::string words;
  std::string mnemonic;
  std::string disasm;
  uint32_t size = 0;
  uint64_t count = 0;
};

// Observes the launch: wave state after init_wavefront_regs (dispatch hook,
// command_processor.cpp:2941-2943), wave state before resources are freed
// (halt hook, wavefront.cpp:390), and every synchronously executed instruction.
class BaselineObserver : public ExecutionPlugin, public AmdgpuTrapEntryObserver {
public:
  BaselineObserver() : ExecutionPlugin("lean_rj_isa_baseline") {}
  bool requires_serial_hot_hooks() const override { return true; }

  void onAmdgpuWavefrontDispatched(amdgpu::Wavefront &wf) override {
    std::lock_guard<std::mutex> lk(mu_);
    initial_.push_back(capture(wf));
  }
  void onAmdgpuWavefrontHalted(amdgpu::Wavefront &wf) override {
    std::lock_guard<std::mutex> lk(mu_);
    final_.push_back(capture(wf));
    halt_order_.push_back({wf.wg_id(), wf.wave_in_group()});
  }
  void onAmdgpuWavefrontCancelled(amdgpu::Wavefront &) override {
    std::lock_guard<std::mutex> lk(mu_);
    ++cancelled_;
  }
  void onAmdgpuTrapEntered(amdgpu::Wavefront &) override {
    std::lock_guard<std::mutex> lk(mu_);
    ++traps_;
  }
  void onAmdgpuBeforeExecuteInstruction(uint64_t pc, const Instruction &inst,
                                        amdgpu::Wavefront &wf,
                                        std::span<const uint32_t> fetch_window) override {
    std::lock_guard<std::mutex> lk(mu_);
    ++total_;
    if ((wf.cu().arithmetic_flags() & 0xffffu) != expected_cpu_bits_) {
      ++cpu_flag_violations_;
    }
    auto &rec = insts_[pc];
    if (rec.count == 0) {
      const size_t words = std::min<size_t>(fetch_window.size(), inst.size() / 4);
      rec.words = hex_bytes(fetch_window.data(), words * 4);
      rec.mnemonic = std::string(inst.mnemonic());
      rec.disasm = inst.disassemble();
      rec.size = static_cast<uint32_t>(inst.size());
    }
    ++rec.count;
    ++per_wave_[{wf.wg_id(), wf.wave_in_group()}];
  }
  void onAmdgpuBeforeExecuteInstruction(uint64_t, const Instruction &,
                                        amdgpu::Wavefront &) override {}

  void set_expected_cpu_bits(uint64_t bits) { expected_cpu_bits_ = bits; }

  std::mutex mu_;
  std::vector<WaveState> initial_, final_;
  std::vector<std::pair<uint32_t, uint32_t>> halt_order_;
  std::map<uint64_t, InstRecord> insts_;
  std::map<std::pair<uint32_t, uint32_t>, uint64_t> per_wave_;
  uint64_t total_ = 0, cpu_flag_violations_ = 0, expected_cpu_bits_ = 0;
  uint32_t cancelled_ = 0, traps_ = 0;
};

struct Args {
  std::string kernel_object, kernel, config, out, cpu_limit = "baseline";
  uint32_t n = 12, grid = 256, block = 64;
  bool observers = true;
};

bool parse_args(int argc, char **argv, Args &a) {
  for (int i = 1; i < argc; ++i) {
    std::string k = argv[i];
    auto next = [&](std::string &v) {
      if (i + 1 >= argc) {
        return false;
      }
      v = argv[++i];
      return true;
    };
    std::string v;
    if (k == "--kernel-object" && next(v)) {
      a.kernel_object = v;
    } else if (k == "--kernel" && next(v)) {
      a.kernel = v;
    } else if (k == "--config" && next(v)) {
      a.config = v;
    } else if (k == "--out" && next(v)) {
      a.out = v;
    } else if (k == "--cpu-limit" && next(v)) {
      a.cpu_limit = v;
    } else if (k == "--n" && next(v)) {
      a.n = static_cast<uint32_t>(std::stoul(v));
    } else if (k == "--grid" && next(v)) {
      a.grid = static_cast<uint32_t>(std::stoul(v));
    } else if (k == "--block" && next(v)) {
      a.block = static_cast<uint32_t>(std::stoul(v));
    } else if (k == "--observers" && next(v)) {
      a.observers = v == "on";
    } else {
      std::fprintf(stderr, "bad argument: %s\n", k.c_str());
      return false;
    }
  }
  return !a.kernel_object.empty() && !a.kernel.empty() && !a.config.empty() && !a.out.empty() &&
         (a.cpu_limit == "baseline" || a.cpu_limit == "detected");
}

// glibc fma/fmaf dispatch probe; same inputs as lean-rj-arith
// inventory/upstream.lock.json host.libm_dispatch.probe (docs/SPEC.md section 3).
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

std::string host_probe_json(uint64_t detected) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  bool fma = false, fma4 = false, avx2 = false, avx512f = false;
  if (__get_cpuid(1, &a, &b, &c, &d)) {
    fma = c & (1u << 12);
  }
  if (__get_cpuid_count(7, 0, &a, &b, &c, &d)) {
    avx2 = b & (1u << 5);
    avx512f = b & (1u << 16);
  }
  if (__get_cpuid(0x80000001u, &a, &b, &c, &d)) {
    fma4 = c & (1u << 16);
  }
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
    << ",\"util_force_scalar\":" << (util::force_scalar() ? "true" : "false") << "}";
  return o.str();
}

void write_memory_image(const amdgpu::GpuMemory &mem, const std::string &path) {
  std::map<uint64_t, simdojo::SparseMemory::Page> pages;
  mem.for_each_page([&](uint64_t addr, const simdojo::SparseMemory::Page &page) {
    pages.emplace(addr, page);
  });
  std::ofstream f(path, std::ios::binary);
  for (const auto &[addr, page] : pages) {
    f.write(reinterpret_cast<const char *>(&addr), 8);
    f.write(reinterpret_cast<const char *>(page.data()), page.size());
  }
}

std::vector<uint8_t> read_region(const amdgpu::GpuMemory &mem, uint64_t addr, size_t size) {
  std::vector<uint8_t> out(size);
  mem.read_block(addr, std::span<uint8_t>(out.data(), out.size()));
  return out;
}

int run(const Args &args) {
  util::StringDiagnostic diag;
  const uint64_t detected = rj_cpu_init_flags();

  // Inputs (same generator as tests/matmul_test.cpp:304-308).
  const uint32_t N = args.n;
  const size_t elems = static_cast<size_t>(N) * N;
  std::vector<float> A(elems), B(elems);
  for (size_t i = 0; i < elems; ++i) {
    A[i] = static_cast<float>(i % 17) * 0.1f;
    B[i] = static_cast<float>(i % 13) * 0.1f;
  }
  const size_t c_words = elems + C_GUARD_WORDS;
  std::vector<uint32_t> C(c_words, C_CANARY);
  uint8_t kernarg[32] = {};
  const uint64_t a_addr = A_ADDR, b_addr = B_ADDR, c_addr = C_ADDR;
  std::memcpy(kernarg + 0, &a_addr, 8);
  std::memcpy(kernarg + 8, &b_addr, 8);
  std::memcpy(kernarg + 16, &c_addr, 8);
  std::memcpy(kernarg + 24, &N, 4);

  auto loaded_or = config::load_config(args.config, kEmbeddedSchema, diag.emitter(), 1);
  if (loaded_or.failed()) {
    std::fprintf(stderr, "load_config: %s\n", diag.message().c_str());
    return 2;
  }
  auto loaded = std::move(loaded_or).value();
  SoC *soc = loaded.soc();
  amdgpu::GpuMemory *mem = loaded.memory();
  loaded.engine_config.num_threads = 1;
  soc->set_dispatch_threads(1);
  auto engine = std::make_unique<simdojo::SimulationEngine>(loaded.engine_config);
  engine->topology().set_root(loaded.take_root());
  if (loaded.wire_links(engine->topology(), diag.emitter()).failed() ||
      engine->create(diag.emitter()).failed()) {
    std::fprintf(stderr, "engine: %s\n", diag.message().c_str());
    return 2;
  }

  // Arithmetic CPU tier and the effective per-CU flags.
  std::map<uint64_t, uint32_t> cu_flags;
  std::map<bool, uint32_t> cu_force_scalar;
  uint32_t num_cus = 0;
  for (uint32_t xi = 0; xi < soc->num_xcds(); ++xi) {
    auto *xcd = soc->xcd(xi);
    for (uint32_t si = 0; si < xcd->num_shader_engines(); ++si) {
      auto *se = xcd->shader_engine(si);
      for (uint32_t ci = 0; ci < se->num_compute_units(); ++ci) {
        auto *cu = se->compute_unit(ci);
        if (args.cpu_limit == "baseline") {
          cu->limit_arithmetic_cpu_level(RJ_CPU_BASELINE);
        }
        ++cu_flags[cu->arithmetic_flags()];
        ++cu_force_scalar[cu->force_scalar()];
        ++num_cus;
      }
    }
  }

  Executable exec(args.kernel_object);
  if (!exec.is_valid() || exec.num_code_objects(ROCJITSU_CODE_TARGET_GFX950) == 0) {
    std::fprintf(stderr, "no gfx950 code object in %s\n", args.kernel_object.c_str());
    return 2;
  }
  auto *co = exec.code_object(ROCJITSU_CODE_TARGET_GFX950, 0);
  {
    std::ofstream f(args.out + "/code_object.elf", std::ios::binary);
    f.write(co->image_data(), static_cast<std::streamsize>(co->image_size()));
  }
  if (!co->load_to_memory(mem, KD_ADDR)) {
    std::fprintf(stderr, "load_to_memory failed\n");
    return 2;
  }
  const uint64_t kd_offset = co->kernel_descriptor_offset(args.kernel);
  if (kd_offset == 0) {
    std::fprintf(stderr, "kernel descriptor %s.kd not found\n", args.kernel.c_str());
    return 2;
  }
  const uint64_t kernel_object = KD_ADDR + kd_offset;

  mem->load_image(reinterpret_cast<const uint8_t *>(A.data()), elems * 4, A_ADDR);
  mem->load_image(reinterpret_cast<const uint8_t *>(B.data()), elems * 4, B_ADDR);
  mem->load_image(reinterpret_cast<const uint8_t *>(C.data()), c_words * 4, C_ADDR);
  mem->load_image(kernarg, sizeof(kernarg), KERNARG_ADDR);
  // amd_signal_t: kind = AMD_SIGNAL_KIND_USER (1), value = 1.
  mem->write64(SIGNAL_ADDR, 1);
  mem->write64(SIGNAL_ADDR + SIGNAL_VALUE_OFFSET, 1);

  auto observer_owned = std::make_unique<BaselineObserver>();
  BaselineObserver *observer = observer_owned.get();
  observer->set_expected_cpu_bits(args.cpu_limit == "baseline" ? 0 : (detected & 0xffff));
  if (args.observers) {
    auto group = std::make_shared<ExecutionPluginGroup>(PluginSinkConfig{});
    if (!group->add(std::move(observer_owned))) {
      std::fprintf(stderr, "plugin add failed\n");
      return 2;
    }
    soc->set_plugin_group(group);
  }

  amdgpu::CommandProcessor *cp = soc->xcd(0)->command_processor();
  cp->set_workgroup_id_offset(0);
  test::AqlQueue queue(mem, cp, RING_ADDR, RING_SIZE, RING_ADDR + 0x10000, RING_ADDR + 0x10008,
                       RING_ADDR + 0x10010);
  hsa_kernel_dispatch_packet_t pkt{};
  pkt.header = HSA_PACKET_TYPE_KERNEL_DISPATCH |
               (HSA_FENCE_SCOPE_SYSTEM << HSA_PACKET_HEADER_SCACQUIRE_FENCE_SCOPE) |
               (HSA_FENCE_SCOPE_SYSTEM << HSA_PACKET_HEADER_SCRELEASE_FENCE_SCOPE);
  pkt.setup = 1;
  pkt.workgroup_size_x = static_cast<uint16_t>(args.block);
  pkt.workgroup_size_y = 1;
  pkt.workgroup_size_z = 1;
  pkt.grid_size_x = args.grid;
  pkt.grid_size_y = 1;
  pkt.grid_size_z = 1;
  pkt.kernel_object = kernel_object;
  pkt.kernarg_address = reinterpret_cast<void *>(KERNARG_ADDR);
  pkt.completion_signal.handle = SIGNAL_ADDR;

  // submit() writes the packet, the write pointer and the doorbell word and queues
  // the doorbell event; nothing executes before engine->run(). The initial image
  // is therefore the complete memory the dispatch starts from.
  queue.submit(pkt);
  write_memory_image(*mem, args.out + "/memory_initial.bin");
  const auto kd_bytes = read_region(*mem, kernel_object, 64);

  engine->run();
  soc->flush_all();

  write_memory_image(*mem, args.out + "/memory_final.bin");
  const uint64_t signal_after = mem->read64(SIGNAL_ADDR + SIGNAL_VALUE_OFFSET);
  bool any_active = false;
  for (uint32_t xi = 0; xi < soc->num_xcds(); ++xi) {
    auto *xcd = soc->xcd(xi);
    for (uint32_t si = 0; si < xcd->num_shader_engines(); ++si) {
      auto *se = xcd->shader_engine(si);
      for (uint32_t ci = 0; ci < se->num_compute_units(); ++ci) {
        any_active |= se->compute_unit(ci)->has_active_wfs();
      }
    }
  }

  uint64_t text_vaddr = 0;
  if (!co->text_sections().empty()) {
    text_vaddr = co->text_sections()[0]->vaddr();
  }

  std::ostringstream o;
  o << "{\n\"harness\":\"lean-rj-isa oracle/baseline native_launch\",\n";
  o << "\"rocjitsu_version\":" << quote(rj_get_version_string()) << ",\n";
  o << "\"host_probe\":" << host_probe_json(detected) << ",\n";
  o << "\"arithmetic\":{\"cpu_limit\":" << quote(args.cpu_limit)
    << ",\"detected_flags\":" << quote(hex64(detected)) << ",\"num_cus\":" << num_cus
    << ",\"cu_flags\":{";
  {
    bool first = true;
    for (const auto &[flags, count] : cu_flags) {
      o << (first ? "" : ",") << quote(hex64(flags)) << ":" << count;
      first = false;
    }
  }
  o << "},\"cu_force_scalar\":{";
  {
    bool first = true;
    for (const auto &[fs, count] : cu_force_scalar) {
      o << (first ? "" : ",") << quote(fs ? "true" : "false") << ":" << count;
      first = false;
    }
  }
  o << "}},\n";
  o << "\"launch\":{\"kernel\":" << quote(args.kernel)
    << ",\"kernel_object_path\":" << quote(args.kernel_object)
    << ",\"config_path\":" << quote(args.config) << ",\"n\":" << N << ",\"grid\":[" << args.grid
    << ",1,1],\"workgroup\":[" << args.block << ",1,1]"
    << ",\"engine_threads\":1,\"dispatch_threads\":1,\"load_config_host_threads\":1"
    << ",\"queue\":{\"xcd\":0,\"ring\":" << quote(hex64(RING_ADDR))
    << ",\"ring_size\":" << RING_SIZE << ",\"read_ptr\":" << quote(hex64(RING_ADDR + 0x10000))
    << ",\"write_ptr\":" << quote(hex64(RING_ADDR + 0x10008))
    << ",\"doorbell\":" << quote(hex64(RING_ADDR + 0x10010)) << "}"
    << ",\"code_object_base\":" << quote(hex64(KD_ADDR))
    << ",\"kd_offset\":" << quote(hex64(kd_offset))
    << ",\"kernel_object\":" << quote(hex64(kernel_object))
    << ",\"text_vaddr\":" << quote(hex64(text_vaddr))
    << ",\"kernel_descriptor\":" << quote(hex_bytes(kd_bytes.data(), kd_bytes.size()))
    << ",\"kernarg_address\":" << quote(hex64(KERNARG_ADDR))
    << ",\"kernarg\":" << quote(hex_bytes(kernarg, sizeof(kernarg)))
    << ",\"aql_packet\":" << quote(hex_bytes(&pkt, sizeof(pkt)))
    << ",\"signal\":{\"address\":" << quote(hex64(SIGNAL_ADDR)) << ",\"initial\":1}"
    << ",\"regions\":{\"A\":{\"address\":" << quote(hex64(A_ADDR)) << ",\"bytes\":" << elems * 4
    << "},\"B\":{\"address\":" << quote(hex64(B_ADDR)) << ",\"bytes\":" << elems * 4
    << "},\"C\":{\"address\":" << quote(hex64(C_ADDR)) << ",\"bytes\":" << c_words * 4
    << ",\"output_bytes\":" << elems * 4 << ",\"canary\":" << quote(hex32(C_CANARY))
    << "}}},\n";
  o << "\"outcome\":{\"engine_run_returned\":true,\"signal_value_after\":" << signal_after
    << ",\"any_cu_active_after\":" << (any_active ? "true" : "false") << "},\n";
  o << "\"observers\":" << (args.observers ? "true" : "false");
  if (args.observers) {
    std::lock_guard<std::mutex> lk(observer->mu_);
    o << ",\n\"observed\":{\"waves_dispatched\":" << observer->initial_.size()
      << ",\"waves_halted\":" << observer->final_.size()
      << ",\"waves_cancelled\":" << observer->cancelled_ << ",\"traps\":" << observer->traps_
      << ",\"instructions\":" << observer->total_
      << ",\"cpu_flag_violations\":" << observer->cpu_flag_violations_ << ",\"halt_order\":[";
    for (size_t i = 0; i < observer->halt_order_.size(); ++i) {
      o << (i ? "," : "") << "[" << observer->halt_order_[i].first << ","
        << observer->halt_order_[i].second << "]";
    }
    o << "],\"per_wave_instructions\":[";
    {
      bool first = true;
      for (const auto &[key, count] : observer->per_wave_) {
        o << (first ? "" : ",") << "[" << key.first << "," << key.second << "," << count << "]";
        first = false;
      }
    }
    o << "],\"pcs\":[";
    {
      bool first = true;
      for (const auto &[pc, rec] : observer->insts_) {
        o << (first ? "" : ",") << "\n {\"pc_offset\":" << quote(hex64(pc - KD_ADDR))
          << ",\"words\":" << quote(rec.words) << ",\"size\":" << rec.size
          << ",\"mnemonic\":" << quote(rec.mnemonic) << ",\"disasm\":" << quote(rec.disasm)
          << ",\"count\":" << rec.count << "}";
        first = false;
      }
    }
    o << "],\n\"initial_waves\":[";
    for (size_t i = 0; i < observer->initial_.size(); ++i) {
      o << (i ? ",\n" : "\n") << wave_json(observer->initial_[i], KD_ADDR);
    }
    o << "],\n\"final_waves\":[";
    for (size_t i = 0; i < observer->final_.size(); ++i) {
      o << (i ? ",\n" : "\n") << wave_json(observer->final_[i], KD_ADDR);
    }
    o << "]}";
  }
  o << "\n}\n";
  std::ofstream f(args.out + "/launch.json");
  f << o.str();
  return 0;
}

} // namespace

int main(int argc, char **argv) {
  Args args;
  if (!parse_args(argc, argv, args)) {
    std::fprintf(stderr,
                 "usage: native_launch --kernel-object PATH --kernel NAME --config PATH --out DIR "
                 "[--n N] [--grid G] [--block B] [--cpu-limit baseline|detected] "
                 "[--observers on|off]\n");
    return 64;
  }
  return run(args);
}
