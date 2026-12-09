// SPDX-License-Identifier: MIT
//
// Level B kernel check (docs/ffi.md, "Events", "Modifier paths"): launches one kernel of a
// gfx950 code object with the execution backend RJ_EXECUTION_BACKEND selects, and writes what it
// observed to <out>/kernel_launch.json:
//   events     plugin event counts: instructions per mnemonic, VGPR read/write callbacks and
//              lanes, SGPR reads, scalar writes, halted waves;
//   callbacks  the register callbacks again, per mnemonic of the wave's current instruction
//              ("vgpr_write_callbacks@v_mov_b32");
//   halts      every halted wave (workgroup, wave in group, EXEC, execution error);
//   sendmsg    every message the CUs' message handler received (message, M0, workgroup, wave);
//   out        the final bytes of the output region;
//   outcome    completion signal.
// Kernel arguments: in (u64), out (u64). The input region holds IN_FILE; the output region
// OUT_PAGES pages of 0xA5. Every CU gets a trap handler (TBA 0x200000, TMA 0x300000, debugger
// off), so the HWREG trap address reads see nonzero addresses, and a message handler that records
// each message and accepts it. tools/ffi/ffi_kernels.py assembles the kernels, runs this harness
// natively, in lean and in shadow mode and compares the runs.
//
// Built like ffi/test/mem_pair_launch.cpp (tools/ffi/build_ffi_harness.py --source).

#include "aql_queue.h"

#include "embedded_schema.h"
#include "rocjitsu/code/executable.h"
#include "rocjitsu/config/config_loader.h"
#include "rocjitsu/isa/instruction.h"
#include "rocjitsu/vm/amdgpu/compute_unit.h"
#include "rocjitsu/vm/amdgpu/gpu_memory.h"
#include "rocjitsu/vm/amdgpu/shader_engine.h"
#include "rocjitsu/vm/amdgpu/wavefront.h"
#include "rocjitsu/vm/amdgpu/xcd.h"
#include "rocjitsu/vm/plugins/execution_plugin.h"
#include "rocjitsu/vm/plugins/execution_plugin_group.h"
#include "rocjitsu/vm/soc.h"
#include "rj_cpu/rj_cpu.h"
#include "util/diagnostic.h"

#include "simdojo/sim/simulation.h"
#include "simdojo/sim/topology.h"

#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iterator>
#include <map>
#include <memory>
#include <mutex>
#include <sstream>
#include <string>
#include <vector>

namespace {

using namespace rocjitsu;

constexpr uint64_t KD_ADDR = 0x10000;
constexpr uint64_t IN_ADDR = 0x300000;
constexpr uint64_t OUT_ADDR = 0x400000;
constexpr uint64_t KERNARG_ADDR = 0x600000;
constexpr uint64_t SIGNAL_ADDR = 0x610000;
constexpr uint32_t SIGNAL_VALUE_OFFSET = 8;
constexpr uint64_t RING_ADDR = 0xF0000000ULL;
constexpr uint32_t RING_SIZE = 4096;
constexpr uint32_t PAGE = 4096;
constexpr uint64_t TBA = 0x200000, TMA = 0x300000;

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

class KernelObserver : public ExecutionPlugin {
public:
  KernelObserver() : ExecutionPlugin("lean_rj_isa_kernel_launch") {}
  using ExecutionPlugin::onAmdgpuBeforeExecuteInstruction;
  bool requires_serial_hot_hooks() const override { return true; }

  void onAmdgpuBeforeExecuteInstruction(uint64_t, const Instruction &inst,
                                        amdgpu::Wavefront &wf) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    ++counts_["executed:" + std::string(inst.mnemonic())];
    current_[&wf] = std::string(inst.mnemonic());
  }
  void onAmdgpuReadVgprLanes(const amdgpu::Wavefront *wf, uint32_t, uint64_t lanes,
                             uint8_t) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    count(wf, "vgpr_read_callbacks", 1);
    count(wf, "vgpr_read_lanes", static_cast<uint64_t>(std::popcount(lanes)));
  }
  void onAmdgpuWriteVgprLanes(const amdgpu::Wavefront *wf, uint32_t, uint64_t lanes,
                              uint8_t) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    count(wf, "vgpr_write_callbacks", 1);
    count(wf, "vgpr_write_lanes", static_cast<uint64_t>(std::popcount(lanes)));
  }
  void onAmdgpuReadSgpr(const amdgpu::Wavefront *wf, uint32_t) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    count(wf, "sgpr_reads", 1);
  }
  void onAmdgpuWriteScalarRegister(const amdgpu::Wavefront *wf, RegisterRef) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    count(wf, "scalar_writes", 1);
  }
  // A register callback: the total and the count under the wave's current mnemonic.
  void count(const amdgpu::Wavefront *wf, const char *what, uint64_t n) {
    counts_[what] += n;
    const auto it = current_.find(wf);
    by_mnemonic_[std::string(what) + "@" + (it == current_.end() ? "-" : it->second)] += n;
  }
  void onAmdgpuWavefrontHalted(amdgpu::Wavefront &wf) override {
    std::lock_guard<std::recursive_mutex> lk(mu_);
    ++counts_["waves_halted"];
    std::ostringstream o;
    o << "{\"wg_id\":" << wf.wg_id() << ",\"wave_in_group\":" << wf.wave_in_group()
      << ",\"exec\":" << q(hex64(wf.exec_raw()))
      << ",\"error\":" << static_cast<uint32_t>(wf.instruction_execution_error()) << "}";
    halts_.push_back(o.str());
  }

  std::recursive_mutex mu_;
  std::map<std::string, uint64_t> counts_, by_mnemonic_;
  std::map<const amdgpu::Wavefront *, std::string> current_;
  std::vector<std::string> halts_, sendmsg_;
};

int run(const std::string &kernel_object, const std::string &kernel, const std::string &config,
        const std::string &out, uint32_t grid, uint32_t block, const std::string &in_file,
        uint32_t out_pages) {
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

  auto observer_owned = std::make_unique<KernelObserver>();
  KernelObserver *observer = observer_owned.get();
  for (uint32_t xi = 0; xi < soc->num_xcds(); ++xi) {
    auto *xcd = soc->xcd(xi);
    for (uint32_t si = 0; si < xcd->num_shader_engines(); ++si) {
      auto *se = xcd->shader_engine(si);
      for (uint32_t ci = 0; ci < se->num_compute_units(); ++ci) {
        auto *cu = se->compute_unit(ci);
        cu->limit_arithmetic_cpu_level(RJ_CPU_BASELINE);
        cu->set_trap_handler_resolver([](const amdgpu::Wavefront &) {
          return std::optional<amdgpu::ComputeUnitCore::TrapHandlerConfig>(
              amdgpu::ComputeUnitCore::TrapHandlerConfig{TBA, TMA, false});
        });
        cu->set_sendmsg_handler([observer](amdgpu::Wavefront &wf, uint32_t message) {
          std::lock_guard<std::recursive_mutex> lk(observer->mu_);
          std::ostringstream o;
          o << "{\"message\":" << message << ",\"m0\":" << wf.m0() << ",\"wg_id\":" << wf.wg_id()
            << ",\"wave_in_group\":" << wf.wave_in_group() << "}";
          observer->sendmsg_.push_back(o.str());
          return true;
        });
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
  const uint64_t kd_offset = co->kernel_descriptor_offset(kernel);
  if (kd_offset == 0) {
    std::fprintf(stderr, "kernel descriptor %s.kd not found\n", kernel.c_str());
    return 2;
  }

  std::ifstream inf(in_file, std::ios::binary);
  std::vector<uint8_t> in((std::istreambuf_iterator<char>(inf)), std::istreambuf_iterator<char>());
  in.resize((in.size() + PAGE - 1) / PAGE * PAGE);
  if (in.empty() || in.size() > OUT_ADDR - IN_ADDR) {
    std::fprintf(stderr, "input %s: %zu bytes\n", in_file.c_str(), in.size());
    return 2;
  }
  mem->load_image(in.data(), in.size(), IN_ADDR);
  const size_t out_bytes = size_t{out_pages} * PAGE;
  std::vector<uint8_t> outb(out_bytes, 0xA5);
  mem->load_image(outb.data(), outb.size(), OUT_ADDR);
  uint8_t kernarg[16] = {};
  const uint64_t ka[2] = {IN_ADDR, OUT_ADDR};
  std::memcpy(kernarg, ka, sizeof(ka));
  mem->load_image(kernarg, sizeof(kernarg), KERNARG_ADDR);
  mem->write64(SIGNAL_ADDR, 1);
  mem->write64(SIGNAL_ADDR + SIGNAL_VALUE_OFFSET, 1);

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
  pkt.workgroup_size_x = static_cast<uint16_t>(block);
  pkt.workgroup_size_y = 1;
  pkt.workgroup_size_z = 1;
  pkt.grid_size_x = grid;
  pkt.grid_size_y = 1;
  pkt.grid_size_z = 1;
  pkt.kernel_object = KD_ADDR + kd_offset;
  pkt.kernarg_address = reinterpret_cast<void *>(KERNARG_ADDR);
  pkt.completion_signal.handle = SIGNAL_ADDR;
  queue.submit(pkt);

  engine->run();
  soc->flush_all();

  const uint64_t signal_after = mem->read64(SIGNAL_ADDR + SIGNAL_VALUE_OFFSET);
  std::vector<uint8_t> outf(out_bytes);
  mem->read_block(OUT_ADDR, std::span<uint8_t>(outf.data(), outf.size()));
  std::ostringstream o;
  std::lock_guard<std::recursive_mutex> lk(observer->mu_);
  o << "{\n\"harness\":\"lean-rj-isa ffi/test/kernel_launch\",\n\"kernel\":" << q(kernel)
    << ",\n\"outcome\":{\"signal_value_after\":" << signal_after << "},\n\"events\":{";
  bool first = true;
  for (const auto &[k, v] : observer->counts_) {
    o << (first ? "" : ",") << "\n " << q(k) << ":" << v;
    first = false;
  }
  o << "},\n\"callbacks\":{";
  first = true;
  for (const auto &[k, v] : observer->by_mnemonic_) {
    o << (first ? "" : ",") << "\n " << q(k) << ":" << v;
    first = false;
  }
  o << "},\n\"halts\":[";
  for (size_t i = 0; i < observer->halts_.size(); ++i) {
    o << (i ? ",\n " : "\n ") << observer->halts_[i];
  }
  o << "],\n\"sendmsg\":[";
  for (size_t i = 0; i < observer->sendmsg_.size(); ++i) {
    o << (i ? ",\n " : "\n ") << observer->sendmsg_[i];
  }
  o << "],\n\"out\":" << q(hex_bytes(outf.data(), outf.size())) << "\n}\n";
  std::ofstream f(out + "/kernel_launch.json");
  f << o.str();
  return 0;
}

} // namespace

int main(int argc, char **argv) {
  if (argc != 9) {
    std::fprintf(stderr, "usage: kernel_launch KERNEL_OBJECT KERNEL CONFIG OUT_DIR GRID BLOCK "
                         "IN_FILE OUT_PAGES\n");
    return 64;
  }
  return run(argv[1], argv[2], argv[3], argv[4],
             static_cast<uint32_t>(std::strtoul(argv[5], nullptr, 10)),
             static_cast<uint32_t>(std::strtoul(argv[6], nullptr, 10)), argv[7],
             static_cast<uint32_t>(std::strtoul(argv[8], nullptr, 10)));
}
