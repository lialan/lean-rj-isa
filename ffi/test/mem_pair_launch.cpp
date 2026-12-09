// SPDX-License-Identifier: MIT
//
// Level B memory check (docs/ffi.md, "Memory requests"; plan Phase 1, last paragraph): launches
// the resident-page store/load kernel ffi/test/mem_pair.s (one wave64 workgroup) on gfx950 with
// the execution backend RJ_EXECUTION_BACKEND selects, and writes what it observed to
// <out>/mem_pair.json:
//   events     plugin event counts: instructions, memory routing and routed accesses (per
//              mnemonic), VGPR read/write callbacks and lanes, SGPR reads, scalar writes;
//   accesses   every routed access (mnemonic, route, load, lanes, element size, the addresses
//              of the active lanes);
//   returned   the destination VGPRs (v6..v9) of every lane when the wave halts;
//   pages      the final bytes of the buf, out and src pages;
//   outcome    completion signal and halt.
// tools/ffi/mem_pair.py assembles the kernel, runs this harness natively, in lean and in shadow
// mode, checks the values and compares the runs.
//
// Built like oracle/baseline/harness/native_launch.cpp (tools/ffi/build_ffi_harness.py
// --source), whose launch sequence this follows.

#include "aql_queue.h"

#include "embedded_schema.h"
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
#include "rocjitsu/vm/plugins/memory_access_observation.h"
#include "rocjitsu/vm/soc.h"
#include "rj_cpu/rj_cpu.h"
#include "util/diagnostic.h"

#include "simdojo/sim/simulation.h"
#include "simdojo/sim/topology.h"

#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <map>
#include <memory>
#include <mutex>
#include <sstream>
#include <string>
#include <vector>

namespace {

using namespace rocjitsu;

constexpr uint64_t KD_ADDR = 0x10000;
constexpr uint64_t BUF_ADDR = 0x300000;
constexpr uint64_t OUT_ADDR = 0x310000;
constexpr uint64_t SRC_ADDR = 0x320000;
constexpr uint64_t KERNARG_ADDR = 0x400000;
constexpr uint64_t SIGNAL_ADDR = 0x500000;
constexpr uint32_t SIGNAL_VALUE_OFFSET = 8;
constexpr uint64_t RING_ADDR = 0xF0000000ULL;
constexpr uint32_t RING_SIZE = 4096;
constexpr uint32_t PAGE = 4096;
constexpr uint32_t N_ARG = 0x1234;
constexpr uint32_t FIRST_RETURNED = 6, RETURNED = 4; // v6..v9

std::string hex_bytes(const void *data, size_t n) {
  static const char *digits = "0123456789abcdef";
  const auto *p = static_cast<const uint8_t *>(data);
  std::string s;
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

std::string q(std::string_view s) { return "\"" + std::string(s) + "\""; }

// Counts the plugin events of the launch and records every routed access and the returned
// registers at halt.
class MemPairObserver : public ExecutionPlugin {
public:
  MemPairObserver() : ExecutionPlugin("lean_rj_isa_mem_pair") {}
  using ExecutionPlugin::onAmdgpuBeforeExecuteInstruction;
  using ExecutionPlugin::onAmdgpuMemoryAccessRouted;
  bool requires_serial_hot_hooks() const override { return true; }
  bool observes_memory_routing() const override { return true; }

  void onAmdgpuBeforeExecuteInstruction(uint64_t, const Instruction &inst,
                                        amdgpu::Wavefront &) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    ++counts_["executed:" + std::string(inst.mnemonic())];
  }
  void onAmdgpuAfterExecuteInstruction(uint64_t, const Instruction &, amdgpu::Wavefront &) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    ++counts_["after_execute"];
  }
  void onAmdgpuRouteMemoryInstruction(const Instruction &inst, amdgpu::Wavefront &) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    ++counts_["route:" + std::string(inst.mnemonic())];
  }
  void onAmdgpuMemoryAccessRouted(const amdgpu::MemoryAccessObservation &a) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    ++counts_["routed:" + std::string(a.mnemonic)];
    std::ostringstream o;
    o << "{\"mnemonic\":" << q(a.mnemonic) << ",\"route\":" << static_cast<int>(a.route)
      << ",\"is_load\":" << (a.is_load ? "true" : "false")
      << ",\"active_lanes\":" << q(hex64(a.active_lane_mask))
      << ",\"request_lanes\":" << q(hex64(a.request_lane_mask))
      << ",\"element_size\":" << a.element_size_bytes
      << ",\"elements_per_lane\":" << a.elements_per_lane << ",\"addresses\":[";
    bool first = true;
    for (size_t l = 0; l < a.addresses.size() && l < 64; ++l) {
      if (a.active_lane_mask >> l & 1) {
        o << (first ? "" : ",") << q(hex64(a.addresses[l]));
        first = false;
      }
    }
    o << "]}";
    accesses_.push_back(o.str());
  }
  void onAmdgpuReadVgprLanes(const amdgpu::Wavefront *, uint32_t, uint64_t lanes,
                             uint8_t) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    if (capturing_) {
      return;
    }
    ++counts_["vgpr_read_callbacks"];
    counts_["vgpr_read_lanes"] += static_cast<uint64_t>(std::popcount(lanes));
  }
  void onAmdgpuWriteVgprLanes(const amdgpu::Wavefront *, uint32_t, uint64_t lanes,
                              uint8_t) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    ++counts_["vgpr_write_callbacks"];
    counts_["vgpr_write_lanes"] += static_cast<uint64_t>(std::popcount(lanes));
  }
  void onAmdgpuReadSgpr(const amdgpu::Wavefront *, uint32_t) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    if (!capturing_) {
      ++counts_["sgpr_reads"];
    }
  }
  void onAmdgpuWriteScalarRegister(const amdgpu::Wavefront *, RegisterRef) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    ++counts_["scalar_writes"];
  }
  void onAmdgpuWavefrontHalted(amdgpu::Wavefront &wf) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    ++counts_["waves_halted"];
    capturing_ = true;
    const amdgpu::RegisterAccess regs(wf);
    std::ostringstream o;
    o << "{\"wg_id\":" << wf.wg_id() << ",\"exec\":" << q(hex64(wf.exec()))
      << ",\"error\":" << static_cast<uint32_t>(wf.instruction_execution_error())
      << ",\"vgprs\":[";
    for (uint32_t r = 0; r < RETURNED; ++r) {
      std::vector<uint32_t> lanes;
      for (uint32_t l = 0; l < wf.wf_size(); ++l) {
        lanes.push_back(regs.read_vgpr(wf.vgpr_alloc().base + FIRST_RETURNED + r, l));
      }
      o << (r ? "," : "") << q(hex_bytes(lanes.data(), lanes.size() * 4));
    }
    o << "]}";
    returned_.push_back(o.str());
    capturing_ = false;
  }

  // Recursive: the halt capture reads registers through RegisterAccess, which calls the read
  // hooks below.
  std::recursive_mutex mu_;
  bool capturing_ = false;
  std::map<std::string, uint64_t> counts_;
  std::vector<std::string> accesses_, returned_;
};

int run(const std::string &kernel_object, const std::string &config, const std::string &out) {
  util::StringDiagnostic diag;
  auto loaded_or = config::load_config(config, kEmbeddedSchema, diag.emitter(), 1);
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
  for (uint32_t xi = 0; xi < soc->num_xcds(); ++xi) {
    auto *xcd = soc->xcd(xi);
    for (uint32_t si = 0; si < xcd->num_shader_engines(); ++si) {
      auto *se = xcd->shader_engine(si);
      for (uint32_t ci = 0; ci < se->num_compute_units(); ++ci) {
        se->compute_unit(ci)->limit_arithmetic_cpu_level(RJ_CPU_BASELINE);
      }
    }
  }

  Executable exec(kernel_object);
  if (!exec.is_valid() || exec.num_code_objects(ROCJITSU_CODE_TARGET_GFX950) == 0) {
    std::fprintf(stderr, "no gfx950 code object in %s\n", kernel_object.c_str());
    return 2;
  }
  auto *co = exec.code_object(ROCJITSU_CODE_TARGET_GFX950, 0);
  if (!co->load_to_memory(mem, KD_ADDR)) {
    std::fprintf(stderr, "load_to_memory failed\n");
    return 2;
  }
  const uint64_t kd_offset = co->kernel_descriptor_offset("mem_pair");
  if (kd_offset == 0) {
    std::fprintf(stderr, "kernel descriptor mem_pair.kd not found\n");
    return 2;
  }

  // Resident pages: buf (filled with 0xB0B0B0B0), out (0xA5A5A5A5), src (word i = 0x5EC00000 + 7i).
  std::vector<uint32_t> buf(PAGE / 4, 0xB0B0B0B0u), outw(PAGE / 4, 0xA5A5A5A5u), src(PAGE / 4);
  for (uint32_t i = 0; i < src.size(); ++i) {
    src[i] = 0x5EC00000u + 7 * i;
  }
  mem->load_image(reinterpret_cast<const uint8_t *>(buf.data()), PAGE, BUF_ADDR);
  mem->load_image(reinterpret_cast<const uint8_t *>(outw.data()), PAGE, OUT_ADDR);
  mem->load_image(reinterpret_cast<const uint8_t *>(src.data()), PAGE, SRC_ADDR);
  uint8_t kernarg[32] = {};
  const uint64_t ka[3] = {BUF_ADDR, OUT_ADDR, SRC_ADDR};
  std::memcpy(kernarg, ka, sizeof(ka));
  std::memcpy(kernarg + 24, &N_ARG, 4);
  mem->load_image(kernarg, sizeof(kernarg), KERNARG_ADDR);
  mem->write64(SIGNAL_ADDR, 1);
  mem->write64(SIGNAL_ADDR + SIGNAL_VALUE_OFFSET, 1);

  auto observer_owned = std::make_unique<MemPairObserver>();
  MemPairObserver *observer = observer_owned.get();
  auto group = std::make_shared<ExecutionPluginGroup>(PluginSinkConfig{});
  if (!group->add(std::move(observer_owned))) {
    std::fprintf(stderr, "plugin add failed\n");
    return 2;
  }
  soc->set_plugin_group(group);

  amdgpu::CommandProcessor *cp = soc->xcd(0)->command_processor();
  cp->set_workgroup_id_offset(0);
  test::AqlQueue queue(mem, cp, RING_ADDR, RING_SIZE, RING_ADDR + 0x10000, RING_ADDR + 0x10008,
                       RING_ADDR + 0x10010);
  hsa_kernel_dispatch_packet_t pkt{};
  pkt.header = HSA_PACKET_TYPE_KERNEL_DISPATCH |
               (HSA_FENCE_SCOPE_SYSTEM << HSA_PACKET_HEADER_SCACQUIRE_FENCE_SCOPE) |
               (HSA_FENCE_SCOPE_SYSTEM << HSA_PACKET_HEADER_SCRELEASE_FENCE_SCOPE);
  pkt.setup = 1;
  pkt.workgroup_size_x = 64;
  pkt.workgroup_size_y = 1;
  pkt.workgroup_size_z = 1;
  pkt.grid_size_x = 64;
  pkt.grid_size_y = 1;
  pkt.grid_size_z = 1;
  pkt.kernel_object = KD_ADDR + kd_offset;
  pkt.kernarg_address = reinterpret_cast<void *>(KERNARG_ADDR);
  pkt.completion_signal.handle = SIGNAL_ADDR;
  queue.submit(pkt);

  engine->run();
  soc->flush_all();

  const uint64_t signal_after = mem->read64(SIGNAL_ADDR + SIGNAL_VALUE_OFFSET);
  auto page = [&](uint64_t addr) {
    std::vector<uint8_t> b(PAGE);
    mem->read_block(addr, std::span<uint8_t>(b.data(), b.size()));
    return hex_bytes(b.data(), b.size());
  };
  std::ostringstream o;
  std::lock_guard<std::recursive_mutex> lk(observer->mu_);
  o << "{\n\"harness\":\"lean-rj-isa ffi/test/mem_pair_launch\",\n\"n\":" << N_ARG
    << ",\n\"outcome\":{\"signal_value_after\":" << signal_after << "},\n\"events\":{";
  bool first = true;
  for (const auto &[k, v] : observer->counts_) {
    o << (first ? "" : ",") << "\n " << q(k) << ":" << v;
    first = false;
  }
  o << "},\n\"accesses\":[";
  for (size_t i = 0; i < observer->accesses_.size(); ++i) {
    o << (i ? ",\n " : "\n ") << observer->accesses_[i];
  }
  o << "],\n\"returned\":[";
  for (size_t i = 0; i < observer->returned_.size(); ++i) {
    o << (i ? ",\n " : "\n ") << observer->returned_[i];
  }
  o << "],\n\"pages\":{\"buf\":" << q(page(BUF_ADDR)) << ",\n\"out\":" << q(page(OUT_ADDR))
    << ",\n\"src\":" << q(page(SRC_ADDR)) << "}\n}\n";
  std::ofstream f(out + "/mem_pair.json");
  f << o.str();
  return 0;
}

} // namespace

int main(int argc, char **argv) {
  if (argc != 4) {
    std::fprintf(stderr, "usage: mem_pair_launch KERNEL_OBJECT CONFIG OUT_DIR\n");
    return 64;
  }
  return run(argv[1], argv[2], argv[3]);
}
