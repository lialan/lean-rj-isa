// SPDX-License-Identifier: MIT
//
// Native launch-image exporter on the pinned rocjitsu (rocm-systems e74d2436): docs/launch.md.
//
// Loads one kernel from its original code object the way the rocjitsu tests do (Executable,
// AmdGpuCodeObject::load_to_memory, the ".kd" symbol), places the kernel arguments and buffers
// at the given addresses, submits one AQL kernel dispatch packet on XCD 0 of the given config
// (one engine thread, one CPU dispatch thread) and records the launch state:
//   launch.json   the inputs, the code object's kernel descriptor, rocjitsu's parse of the
//                 selected kernel's AMDHSA metadata, the kernarg bytes, the dispatch as the CP
//                 admitted it (onAmdgpuDispatchPacketProcessed), and every wave's state when
//                 onAmdgpuWavefrontDispatched fires (after init_wavefront_regs, before the
//                 wave's first instruction), with the number of instructions any wave had
//                 executed by then;
//   memory.bin    every resident GPU memory page when the first instruction is about to
//                 execute (or when the engine stops if none does): a sequence of (uint64
//                 little-endian page address, 4096 bytes), sorted by address.
// The run stops (std::_Exit) as soon as every expected wave has been dispatched and an
// instruction is about to execute, so kernels whose inputs are only placeholders never run.
//
// Kernel arguments: --arg I:HEX places explicit argument I (metadata order) at its metadata
// offset; --hidden clr fills the hidden arguments as docs/launch.md "Kernarg" says (block counts,
// group sizes, remainders, grid dims, dynamic LDS size; all others zero); --kernarg-hex replaces
// the whole segment. The metadata comes from rocjitsu's own parser (amdhsa::MetadataDocument).
//
// launch_export5 is launch_export.cpp generalised to gfx1250 (docs/launch.md, "gfx1250"); the
// cdna4 manifest pins launch_export.cpp, which stays as it is. Targets: --target gfx950 (the
// default: every gfx950 record is byte-identical to launch_export's, scripts/ci_launch_cdna5.sh)
// or gfx1250 (the mi455x config; wave32, so ⌈items / 32⌉ waves per workgroup). For gfx1250 the
// inputs name the target, each dispatch adds its cluster shape and code target, each wave its
// GFX12 wait counters and targets and its VGPR-MSB mode; the device has the SimulatedKfd flat
// apertures (as kernelrec5's); --cluster X,Y,Z submits the AMD extended
// kernel dispatch packet (the HIP runtime's clustered launch: cluster counts = workgroups /
// cluster size per dimension).
//
// Built against the object files of the pinned Release build by tools/baseline/build_harness.py
// (scripts/launch_full.sh); never against a modified tree.

#include "aql_queue.h"

#include "embedded_schema.h"
#include "rocjitsu/code/amdhsa_metadata.h"
#include "rocjitsu/code/executable.h"
#include "rocjitsu/code/kernel_descriptor_abi.h"
#include "rocjitsu/config/config_loader.h"
#include "rocjitsu/isa/instruction.h"
#include "rocjitsu/vm/amdgpu/aql/amd_vendor_packets.h"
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

#include "simdojo/sim/simulation.h"
#include "simdojo/sim/topology.h"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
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

constexpr uint64_t SIGNAL_ADDR_DEFAULT = 0x500000;
constexpr uint64_t RING_ADDR = 0xF0000000ULL;
constexpr uint64_t SHARED_APERTURE = 0x1000000000000ULL;  // gfx1250: SimulatedKfd GPU 0 LDS
constexpr uint64_t PRIVATE_APERTURE = 0x2000000000000ULL; // and scratch apertures
constexpr uint32_t RING_SIZE = 4096;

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

std::string quote(std::string_view s) {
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

bool parse_hex_bytes(const std::string &hex, std::vector<uint8_t> &out) {
  if (hex.size() % 2 != 0) {
    return false;
  }
  out.clear();
  for (size_t i = 0; i < hex.size(); i += 2) {
    auto nib = [](char c) -> int {
      if (c >= '0' && c <= '9')
        return c - '0';
      if (c >= 'a' && c <= 'f')
        return c - 'a' + 10;
      if (c >= 'A' && c <= 'F')
        return c - 'A' + 10;
      return -1;
    };
    int hi = nib(hex[i]), lo = nib(hex[i + 1]);
    if (hi < 0 || lo < 0) {
      return false;
    }
    out.push_back(static_cast<uint8_t>(hi * 16 + lo));
  }
  return true;
}

// The state of one wave, read while it is resident and before its first instruction; gfx12 adds
// the GFX12 wait counters and the VGPR-MSB mode.
std::string capture(amdgpu::Wavefront &wf, uint64_t instructions_before, bool gfx12) {
  std::ostringstream o;
  const auto &cu = wf.cu();
  o << "{\"wf_id\":" << wf.wf_id() << ",\"generation\":" << wf.dispatch_generation()
    << ",\"wg_id\":" << wf.wg_id() << ",\"wg_coord\":[" << wf.wg_coord()[0] << ","
    << wf.wg_coord()[1] << "," << wf.wg_coord()[2] << "]"
    << ",\"dispatch_id\":" << wf.dispatch_id() << ",\"queue_packet_id\":" << wf.queue_packet_id()
    << ",\"code_load_bias\":" << quote(hex64(wf.code_load_bias()))
    << ",\"wave_in_group\":" << wf.wave_in_group() << ",\"process_id\":" << wf.process_id()
    << ",\"queue_id\":" << wf.queue_id() << ",\"cluster_rank\":" << wf.cluster_rank()
    << ",\"cluster_size\":" << wf.cluster_size() << ",\"sgpr_alloc\":[" << wf.sgpr_alloc().base
    << "," << wf.sgpr_alloc().count << "],\"vgpr_alloc\":[" << wf.vgpr_alloc().base << ","
    << wf.vgpr_alloc().count << "]";
  o << ",\"cu\":{\"component\":" << static_cast<uint64_t>(cu.id())
    << ",\"path\":" << quote(cu.full_path()) << ",\"shader_engine\":" << cu.shader_engine_id()
    << ",\"shader_array\":" << cu.shader_array_id()
    << ",\"shader_array_cu\":" << cu.shader_array_cu_id()
    << ",\"cus_per_shader_array\":" << cu.cus_per_shader_array()
    << ",\"shader_engine_cu_count\":" << cu.shader_engine_cu_count() << ",\"xcc_id\":"
    << (cu.xcc_id() ? std::to_string(*cu.xcc_id()) : std::string("null"))
    << ",\"sgprs_per_wf\":" << cu.sgprs_per_wf()
    << ",\"vgpr_allocation_block_size\":" << cu.vgpr_allocation_block_size()
    << ",\"multiwave\":" << (cu.in_multiwave_workgroup() ? "true" : "false")
    << ",\"arithmetic_flags\":" << quote(hex64(cu.arithmetic_flags())) << "}";
  o << ",\"wf_size\":" << wf.wf_size() << ",\"num_sgprs\":" << wf.num_sgprs()
    << ",\"num_vgprs\":" << wf.num_vgprs() << ",\"accum_vgpr_base\":" << wf.accum_vgpr_base();
  o << ",\"pc\":" << quote(hex64(wf.pc)) << ",\"exec\":" << quote(hex64(wf.exec_raw()))
    << ",\"vcc\":" << quote(hex64(wf.vcc())) << ",\"m0\":" << quote(hex32(wf.m0()))
    << ",\"status\":" << quote(hex32(wf.status_raw())) << ",\"mode\":" << quote(hex32(wf.mode_raw()))
    << ",\"trapsts\":" << quote(hex32(wf.trapsts()))
    << ",\"vgpr_write_mask\":" << quote(hex64(wf.vgpr_write_mask()));
  o << ",\"ttmps\":[";
  for (uint32_t i = 0; i < 16; ++i) {
    o << (i ? "," : "") << quote(hex32(wf.ttmp(i)));
  }
  o << "]";
  o << ",\"scratch\":{\"flat_scratch\":" << quote(hex64(wf.scratch_base()))
    << ",\"lane_size\":" << wf.scratch_lane_size()
    << ",\"scoreboard_id\":" << wf.scratch_scoreboard_id()
    << ",\"shader_engine_id\":" << wf.shader_engine_id()
    << ",\"shared_aperture_base\":" << quote(hex64(wf.shared_aperture_base()))
    << ",\"shared_aperture_limit\":" << quote(hex64(wf.shared_aperture_limit()))
    << ",\"private_aperture_base\":" << quote(hex64(wf.private_aperture_base()))
    << ",\"private_aperture_limit\":" << quote(hex64(wf.private_aperture_limit()))
    << ",\"flat_pointer32\":" << (wf.flat_pointer32() ? "true" : "false")
    << ",\"use_wave_apertures\":" << (wf.use_wave_apertures() ? "true" : "false") << "}";
  o << ",\"lds\":{\"base\":" << wf.lds_base() << ",\"size\":" << wf.lds_size() << "}";
  const auto &wc = wf.wait_counters();
  o << ",\"wait\":[" << unsigned(wc.vmcnt) << "," << unsigned(wc.lgkmcnt) << ","
    << unsigned(wc.expcnt) << "," << unsigned(wc.vscnt) << "]";
  const auto &wt = wf.wait_target();
  o << ",\"wait_target\":[" << unsigned(wt.vmcnt) << "," << unsigned(wt.lgkmcnt) << ","
    << unsigned(wt.expcnt) << "," << unsigned(wt.vscnt) << "]";
  if (gfx12) {
    // dscnt, kmcnt, tensorcnt, asynccnt, samplecnt, bvhcnt.
    o << ",\"wait_gfx12\":[" << unsigned(wc.dscnt) << "," << unsigned(wc.kmcnt) << ","
      << unsigned(wc.tensorcnt) << "," << unsigned(wc.asynccnt) << "," << unsigned(wc.samplecnt)
      << "," << unsigned(wc.bvhcnt) << "],\"wait_target_gfx12\":[" << unsigned(wt.dscnt) << ","
      << unsigned(wt.kmcnt) << "," << unsigned(wt.tensorcnt) << "," << unsigned(wt.asynccnt)
      << "," << unsigned(wt.samplecnt) << "," << unsigned(wt.bvhcnt)
      << "],\"vgpr_msb_mode\":" << unsigned(wf.vgpr_msb_mode());
  }
  o << ",\"state\":" << static_cast<uint32_t>(wf.state())
    << ",\"end_reason\":" << static_cast<uint32_t>(wf.end_reason())
    << ",\"sleep_cycles\":" << wf.sleep_cycles()
    << ",\"sleep_wakeup\":" << (wf.sleep_wakeup() ? "true" : "false")
    << ",\"exec_error\":" << static_cast<uint32_t>(wf.instruction_execution_error());
  o << ",\"trap\":{\"in_trap_handler\":" << (wf.in_trap_handler() ? "true" : "false")
    << ",\"saved_status\":" << quote(hex32(wf.trap_saved_status()))
    << ",\"saved_exec\":" << quote(hex64(wf.trap_saved_exec()))
    << ",\"pending_alu_causes\":" << quote(hex32(wf.pending_alu_causes()))
    << ",\"memory_trap_pending\":" << (wf.memory_trap_pending() ? "true" : "false")
    << ",\"trap_id\":" << wf.trap_id()
    << ",\"interrupt_sent\":" << (wf.trap_interrupt_sent() ? "true" : "false")
    << ",\"queue_exception_status\":" << quote(hex64(wf.trap_queue_exception_status()))
    << ",\"runtime_exception_status\":" << quote(hex64(wf.trap_runtime_exception_status()))
    << ",\"self_halted\":" << (wf.self_halted() ? "true" : "false")
    << ",\"debug_halted\":" << (wf.debug_halted() ? "true" : "false")
    << ",\"debug_suspended\":" << (wf.debug_suspended() ? "true" : "false")
    << ",\"runtime_suspended\":" << (wf.runtime_suspended() ? "true" : "false")
    << ",\"fatal_exception_pending\":" << (wf.fatal_exception_pending() ? "true" : "false")
    << ",\"fatal_exception_cwsr_valid\":" << (wf.fatal_exception_cwsr_valid() ? "true" : "false")
    << ",\"single_step\":" << (wf.debug_single_step() ? "true" : "false") << "}";
  o << ",\"barrier\":{\"workgroup_complete\":"
    << (wf.workgroup_barrier_complete() ? "true" : "false")
    << ",\"trap_complete\":" << (wf.trap_barrier_complete() ? "true" : "false")
    << ",\"waiting_bit\":" << unsigned(wf.checkpoint_waiting_barrier()) << "}";
  o << ",\"ext\":{\"wave_sched_mode\":" << quote(hex32(wf.wave_sched_mode_raw()))
    << ",\"gfx12_excp_flag_user_extra\":" << quote(hex32(wf.gfx12_excp_flag_user_extra_raw()))
    << ",\"gfx12_trap_ctrl\":" << quote(hex32(wf.gfx12_trap_ctrl_raw()))
    << ",\"setreg_vgpr_msb_hazard\":" << (wf.setreg_vgpr_msb_hazard() ? "true" : "false") << "}";
  // Register blocks, wave-relative, nonzero words only: [index, value] and [reg, lane, value].
  const amdgpu::RegisterAccess regs(wf);
  const uint32_t sbase = wf.sgpr_alloc().base;
  const uint32_t sblock = cu.sgprs_per_wf();
  o << ",\"sgpr_block\":" << sblock << ",\"sgprs\":[";
  {
    bool first = true;
    for (uint32_t i = 0; i < sblock; ++i) {
      const uint32_t v = regs.read_sgpr(sbase + i);
      if (v != 0) {
        o << (first ? "" : ",") << "[" << i << "," << quote(hex32(v)) << "]";
        first = false;
      }
    }
  }
  const uint32_t vbase = wf.vgpr_alloc().base;
  const uint32_t vblock = cu.vgpr_allocation_block_size();
  o << "],\"vgpr_block\":" << vblock << ",\"vgprs\":[";
  {
    bool first = true;
    for (uint32_t r = 0; r < vblock; ++r) {
      for (uint32_t lane = 0; lane < wf.wf_size(); ++lane) {
        const uint32_t v = regs.read_vgpr(vbase + r, lane);
        if (v != 0) {
          o << (first ? "" : ",") << "[" << r << "," << lane << "," << quote(hex32(v)) << "]";
          first = false;
        }
      }
    }
  }
  o << "],\"instructions_before\":" << instructions_before << "}";
  return o.str();
}

struct Snapshot {
  std::map<uint64_t, std::vector<uint8_t>> pages;
};

Snapshot snapshot_memory(const amdgpu::GpuMemory &mem) {
  Snapshot s;
  mem.for_each_page([&](uint64_t addr, const simdojo::SparseMemory::Page &page) {
    s.pages.emplace(addr, std::vector<uint8_t>(page.data(), page.data() + page.size()));
  });
  return s;
}

void write_snapshot(const Snapshot &s, const std::string &path) {
  std::ofstream f(path, std::ios::binary);
  for (const auto &[addr, page] : s.pages) {
    f.write(reinterpret_cast<const char *>(&addr), 8);
    f.write(reinterpret_cast<const char *>(page.data()), static_cast<std::streamsize>(page.size()));
  }
}

class LaunchObserver : public ExecutionPlugin, public AmdgpuTrapEntryObserver {
public:
  LaunchObserver() : ExecutionPlugin("lean_rj_isa_launch") {}
  bool requires_serial_hot_hooks() const override { return true; }

  void onAmdgpuDispatchPacketProcessed(const KernelDispatchInfo &info) override {
    std::lock_guard<std::mutex> lk(mu_);
    std::ostringstream o;
    o << "{\"dispatch_id\":" << info.dispatch_id
      << ",\"kernel_object\":" << quote(hex64(info.kernel_object))
      << ",\"entry_pc\":" << quote(hex64(info.entry_pc))
      << ",\"lds_size_bytes\":" << info.lds_size_bytes << ",\"wave_size\":" << info.wave_size
      << ",\"grid\":[" << info.grid_size_x << "," << info.grid_size_y << "," << info.grid_size_z
      << "],\"workgroup\":[" << info.workgroup_size_x << "," << info.workgroup_size_y << ","
      << info.workgroup_size_z << "],\"workgroup_count\":" << info.workgroup_count
      << ",\"wfs_per_workgroup\":" << info.wfs_per_workgroup
      << ",\"sgprs_per_wf\":" << info.sgprs_per_wf << ",\"vgprs_per_wf\":" << info.vgprs_per_wf;
    if (gfx12_) {
      o << ",\"cluster\":[" << info.cluster_size_x << "," << info.cluster_size_y << ","
        << info.cluster_size_z << "],\"code_target\":" << static_cast<uint32_t>(info.code_target);
    }
    o << "}";
    dispatches_.push_back(o.str());
  }
  void onAmdgpuWavefrontDispatched(amdgpu::Wavefront &wf) override {
    std::lock_guard<std::mutex> lk(mu_);
    waves_.push_back(capture(wf, instructions_, gfx12_));
    if (waves_.size() == expected_waves_ && instructions_ != 0) {
      finish_locked("all waves dispatched after execution began");
    }
  }
  void onAmdgpuWavefrontCancelled(amdgpu::Wavefront &) override {
    std::lock_guard<std::mutex> lk(mu_);
    ++cancelled_;
  }
  void onAmdgpuTrapEntered(amdgpu::Wavefront &) override {}
  void onAmdgpuBeforeExecuteInstruction(uint64_t, const Instruction &, amdgpu::Wavefront &,
                                        std::span<const uint32_t>) override {
    before_instruction();
  }
  void onAmdgpuBeforeExecuteInstruction(uint64_t, const Instruction &,
                                        amdgpu::Wavefront &) override {
    before_instruction();
  }

  void before_instruction() {
    std::lock_guard<std::mutex> lk(mu_);
    if (instructions_++ == 0) {
      memory_ = snapshot_memory(*mem_);
      have_memory_ = true;
      if (waves_.size() == expected_waves_) {
        finish_locked("first instruction");
      }
    }
  }

  // Writes launch.json and memory.bin and ends the process: the launch state is complete.
  void finish_locked(const char *reason) {
    if (!have_memory_) {
      memory_ = snapshot_memory(*mem_);
      have_memory_ = true;
    }
    write_snapshot(memory_, out_ + "/memory.bin");
    std::ofstream f(out_ + "/launch.json");
    f << header_ << ",\n\"stop\":{\"reason\":" << quote(reason)
      << ",\"instructions\":" << instructions_ << ",\"cancelled\":" << cancelled_
      << ",\"expected_waves\":" << expected_waves_ << "},\n\"dispatches\":[";
    for (size_t i = 0; i < dispatches_.size(); ++i) {
      f << (i ? "," : "") << dispatches_[i];
    }
    f << "],\n\"waves\":[";
    for (size_t i = 0; i < waves_.size(); ++i) {
      f << (i ? ",\n" : "\n") << waves_[i];
    }
    f << "]\n}\n";
    f.close();
    std::fflush(nullptr);
    std::_Exit(0);
  }

  std::mutex mu_;
  const amdgpu::GpuMemory *mem_ = nullptr;
  std::string out_, header_;
  size_t expected_waves_ = 0;
  uint64_t instructions_ = 0;
  uint32_t cancelled_ = 0;
  bool have_memory_ = false;
  bool gfx12_ = false;
  Snapshot memory_;
  std::vector<std::string> dispatches_, waves_;
};

struct Args {
  std::string kernel_object, kernel, config, out;
  std::string target = "gfx950";
  uint32_t cluster[3] = {0, 0, 0};
  uint32_t grid[3] = {64, 1, 1}, block[3] = {64, 1, 1};
  uint32_t dims = 0;
  uint64_t code_base = 0x10000, kernarg_addr = 0x400000;
  std::map<uint32_t, std::vector<uint8_t>> args;
  std::string hidden = "clr";
  bool kernarg_override = false;
  std::vector<uint8_t> kernarg_bytes;
  std::vector<std::pair<uint64_t, std::vector<uint8_t>>> buffers;
  uint32_t group_segment_size = 0, private_segment_size = 0;
};

bool parse_triple(const std::string &v, uint32_t out[3]) {
  unsigned a = 0, b = 0, c = 0;
  if (std::sscanf(v.c_str(), "%u,%u,%u", &a, &b, &c) != 3) {
    return false;
  }
  out[0] = a;
  out[1] = b;
  out[2] = c;
  return true;
}

bool parse_args(int argc, char **argv, Args &a) {
  for (int i = 1; i < argc; ++i) {
    std::string k = argv[i];
    if (i + 1 >= argc) {
      std::fprintf(stderr, "missing value for %s\n", k.c_str());
      return false;
    }
    std::string v = argv[++i];
    if (k == "--kernel-object") {
      a.kernel_object = v;
    } else if (k == "--kernel") {
      a.kernel = v;
    } else if (k == "--config") {
      a.config = v;
    } else if (k == "--out") {
      a.out = v;
    } else if (k == "--grid") {
      if (!parse_triple(v, a.grid))
        return false;
    } else if (k == "--block") {
      if (!parse_triple(v, a.block))
        return false;
    } else if (k == "--dims") {
      a.dims = static_cast<uint32_t>(std::stoul(v));
    } else if (k == "--code-base") {
      a.code_base = std::stoull(v, nullptr, 0);
    } else if (k == "--kernarg-addr") {
      a.kernarg_addr = std::stoull(v, nullptr, 0);
    } else if (k == "--arg") {
      const auto colon = v.find(':');
      std::vector<uint8_t> bytes;
      if (colon == std::string::npos || !parse_hex_bytes(v.substr(colon + 1), bytes))
        return false;
      a.args[static_cast<uint32_t>(std::stoul(v.substr(0, colon)))] = bytes;
    } else if (k == "--hidden") {
      a.hidden = v;
    } else if (k == "--kernarg-hex") {
      a.kernarg_override = true;
      if (!parse_hex_bytes(v, a.kernarg_bytes))
        return false;
    } else if (k == "--buffer") {
      const auto colon = v.find(':');
      std::vector<uint8_t> bytes;
      if (colon == std::string::npos || !parse_hex_bytes(v.substr(colon + 1), bytes))
        return false;
      a.buffers.emplace_back(std::stoull(v.substr(0, colon), nullptr, 0), bytes);
    } else if (k == "--group-segment-size") {
      a.group_segment_size = static_cast<uint32_t>(std::stoul(v));
    } else if (k == "--private-segment-size") {
      a.private_segment_size = static_cast<uint32_t>(std::stoul(v));
    } else if (k == "--target") {
      a.target = v;
    } else if (k == "--cluster") {
      if (!parse_triple(v, a.cluster))
        return false;
    } else {
      std::fprintf(stderr, "bad argument: %s\n", k.c_str());
      return false;
    }
  }
  return !a.kernel_object.empty() && !a.kernel.empty() && !a.config.empty() && !a.out.empty() &&
         (a.hidden == "clr" || a.hidden == "zero") &&
         (a.target == "gfx950" || a.target == "gfx1250") &&
         (a.cluster[0] == 0 || (a.target == "gfx1250" && a.cluster[1] != 0 && a.cluster[2] != 0));
}

// JSON of one metadata value (rocjitsu's parse), integers as numbers.
void metadata_json(std::ostringstream &o, const amdhsa::MetadataValue &v) {
  using K = amdhsa::MetadataValue::Kind;
  switch (v.kind) {
  case K::Integer:
    o << v.integer;
    break;
  case K::String:
    o << quote(v.string);
    break;
  case K::Boolean:
    o << (v.integer ? "true" : "false");
    break;
  case K::Nil:
    o << "null";
    break;
  case K::Array: {
    o << "[";
    for (size_t i = 0; i < v.array.size(); ++i) {
      if (i)
        o << ",";
      metadata_json(o, v.array[i]);
    }
    o << "]";
    break;
  }
  case K::Map: {
    o << "{";
    bool first = true;
    for (const auto &[key, child] : v.map) {
      o << (first ? "" : ",") << quote(key) << ":";
      metadata_json(o, child);
      first = false;
    }
    o << "}";
    break;
  }
  }
}

void put_le(std::vector<uint8_t> &seg, uint64_t off, uint64_t size, uint64_t value) {
  for (uint64_t i = 0; i < size && off + i < seg.size(); ++i) {
    seg[off + i] = static_cast<uint8_t>(value >> (8 * i));
  }
}

int run(const Args &args) {
  util::StringDiagnostic diag;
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
  if (args.target == "gfx1250") {
    // As kernelrec5 (oracle/kernel/cdna5): the SimulatedKfd flat apertures of GPU 0
    // (simulated_kfd.cpp:3548, gpu_apertures(0) at 6886-6898).
    soc->set_apertures(SHARED_APERTURE, SHARED_APERTURE + 0xFFFFFFFFULL, PRIVATE_APERTURE,
                       PRIVATE_APERTURE + 0xFFFFFFFFULL);
  }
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

  std::ostringstream h;
  h << "{\n\"harness\":\"lean-rj-isa oracle/launch launch_export\",\n";
  h << "\"inputs\":{\"kernel_object_path\":" << quote(args.kernel_object)
    << ",\"kernel\":" << quote(args.kernel) << ",\"config_path\":" << quote(args.config)
    << ",\"grid\":[" << args.grid[0] << "," << args.grid[1] << "," << args.grid[2]
    << "],\"workgroup\":[" << args.block[0] << "," << args.block[1] << "," << args.block[2]
    << "],\"dims\":" << args.dims << ",\"code_base\":" << quote(hex64(args.code_base))
    << ",\"kernarg_address\":" << quote(hex64(args.kernarg_addr))
    << ",\"hidden\":" << quote(args.hidden)
    << ",\"group_segment_size\":" << args.group_segment_size
    << ",\"private_segment_size\":" << args.private_segment_size;
  const bool gfx12 = args.target == "gfx1250";
  if (gfx12) {
    h << ",\"target\":" << quote(args.target);
    if (args.cluster[0] != 0) {
      h << ",\"cluster\":[" << args.cluster[0] << "," << args.cluster[1] << "," << args.cluster[2]
        << "]";
    }
  }
  h << "},\n";

  Executable exec(args.kernel_object);
  if (!exec.is_valid()) {
    std::ofstream f(args.out + "/launch.json");
    f << h.str() << "\"load\":{\"outcome\":\"invalid executable\"}\n}\n";
    return 3;
  }
  const rj_code_target_id_t code_target =
      gfx12 ? ROCJITSU_CODE_TARGET_GFX1250 : ROCJITSU_CODE_TARGET_GFX950;
  const uint32_t count = exec.num_code_objects(code_target);
  h << "\"load\":{\"" << args.target << "_code_objects\":" << count;
  if (count == 0) {
    std::ofstream f(args.out + "/launch.json");
    f << h.str() << ",\"outcome\":\"no " << args.target << " code object\"}\n}\n";
    return 3;
  }
  auto *co = exec.code_object(code_target, 0);
  {
    std::ofstream f(args.out + "/code_object.elf", std::ios::binary);
    f.write(co->image_data(), static_cast<std::streamsize>(co->image_size()));
  }
  h << ",\"image_size\":" << co->image_size() << ",\"mem_size\":" << co->mem_size()
    << ",\"target_triple\":" << quote(co->target_triple());
  const uint64_t kd_offset = co->kernel_descriptor_offset(args.kernel);
  h << ",\"kd_offset\":" << quote(hex64(kd_offset));
  if (kd_offset == 0) {
    std::ofstream f(args.out + "/launch.json");
    f << h.str() << ",\"outcome\":\"kernel descriptor not found\"}\n}\n";
    return 3;
  }
  if (!co->load_to_memory(mem, args.code_base)) {
    std::ofstream f(args.out + "/launch.json");
    f << h.str() << ",\"outcome\":\"load_to_memory failed\"}\n}\n";
    return 3;
  }
  const uint64_t kernel_object = args.code_base + kd_offset;
  amdhsa::kernel_descriptor_t kd{};
  mem->read_block(kernel_object, std::span<uint8_t>(reinterpret_cast<uint8_t *>(&kd), sizeof(kd)));
  h << ",\"outcome\":\"loaded\",\"kernel_object\":" << quote(hex64(kernel_object))
    << ",\"kernel_descriptor\":" << quote(hex_bytes(&kd, sizeof(kd))) << "},\n";

  // rocjitsu's parse of the AMDHSA metadata, the selected kernel's entry and the kernarg segment.
  const std::span<const uint8_t> image(reinterpret_cast<const uint8_t *>(co->image_data()),
                                       co->image_size());
  std::string md_error;
  auto doc = amdhsa::MetadataDocument::parse(image, &md_error);
  const amdhsa::MetadataValue *entry = nullptr;
  h << "\"metadata\":";
  if (doc.failed()) {
    h << "{\"error\":" << quote(md_error) << "}";
  } else {
    const auto &root = doc.value().root();
    std::ostringstream m;
    m << "{\"version\":";
    if (const auto *ver = root.field("amdhsa.version")) {
      metadata_json(m, *ver);
    } else {
      m << "null";
    }
    m << ",\"kernel\":";
    if (const auto *kernels = root.field("amdhsa.kernels");
        kernels && kernels->kind == amdhsa::MetadataValue::Kind::Array) {
      for (const auto &k : kernels->array) {
        if (k.kind == amdhsa::MetadataValue::Kind::Map && k.text_field_is(".name", args.kernel)) {
          entry = &k;
          break;
        }
      }
    }
    if (entry) {
      metadata_json(m, *entry);
    } else {
      m << "null";
    }
    m << "}";
    h << m.str();
  }
  h << ",\n";

  std::vector<uint8_t> kernarg;
  if (args.kernarg_override) {
    kernarg = args.kernarg_bytes;
  } else {
    uint64_t size = kd.kernarg_size;
    if (entry) {
      if (auto s = entry->integer_field(".kernarg_segment_size")) {
        size = *s;
      }
    }
    kernarg.assign(size, 0);
    const uint32_t dims = args.dims != 0 ? args.dims : 1;
    const uint32_t gsz[3] = {args.grid[0], dims >= 2 ? args.grid[1] : 1, dims >= 3 ? args.grid[2] : 1};
    const uint32_t wsz[3] = {args.block[0], dims >= 2 ? args.block[1] : 1,
                             dims >= 3 ? args.block[2] : 1};
    const amdhsa::MetadataValue *arglist = entry ? entry->field(".args") : nullptr;
    if (arglist && arglist->kind == amdhsa::MetadataValue::Kind::Array) {
      uint32_t explicit_index = 0;
      for (const auto &arg : arglist->array) {
        const auto off = arg.integer_field(".offset");
        const auto sz = arg.integer_field(".size");
        const auto *kind = arg.field(".value_kind");
        if (!off || !sz || !kind || kind->kind != amdhsa::MetadataValue::Kind::String) {
          continue;
        }
        const std::string_view vk = kind->string;
        if (vk.rfind("hidden_", 0) != 0) {
          auto it = args.args.find(explicit_index++);
          if (it != args.args.end()) {
            for (uint64_t i = 0; i < *sz && i < it->second.size() && *off + i < kernarg.size(); ++i) {
              kernarg[*off + i] = it->second[i];
            }
          }
          continue;
        }
        if (args.hidden != "clr") {
          continue;
        }
        auto dim_of = [&](std::string_view base) -> int {
          for (int d = 0; d < 3; ++d) {
            if (vk == std::string(base) + static_cast<char>('x' + d)) {
              return d;
            }
          }
          return -1;
        };
        int d;
        if ((d = dim_of("hidden_block_count_")) >= 0) {
          put_le(kernarg, *off, *sz, wsz[d] == 0 ? 0 : (gsz[d] + wsz[d] - 1) / wsz[d]);
        } else if ((d = dim_of("hidden_group_size_")) >= 0) {
          put_le(kernarg, *off, *sz, wsz[d]);
        } else if ((d = dim_of("hidden_remainder_")) >= 0) {
          put_le(kernarg, *off, *sz, wsz[d] == 0 ? 0 : gsz[d] % wsz[d]);
        } else if (vk == "hidden_grid_dims") {
          put_le(kernarg, *off, *sz, dims);
        } else if (vk == "hidden_dynamic_lds_size") {
          put_le(kernarg, *off, *sz, args.group_segment_size);
        }
      }
    }
  }
  h << "\"kernarg\":{\"address\":" << quote(hex64(args.kernarg_addr))
    << ",\"bytes\":" << quote(hex_bytes(kernarg.data(), kernarg.size())) << "}";
  if (!kernarg.empty()) {
    mem->load_image(kernarg.data(), kernarg.size(), args.kernarg_addr);
  }
  for (const auto &[addr, bytes] : args.buffers) {
    if (!bytes.empty()) {
      mem->load_image(bytes.data(), bytes.size(), addr);
    }
  }
  // amd_signal_t: kind = AMD_SIGNAL_KIND_USER (1), value = 1.
  mem->write64(SIGNAL_ADDR_DEFAULT, 1);
  mem->write64(SIGNAL_ADDR_DEFAULT + 8, 1);

  auto observer_owned = std::make_unique<LaunchObserver>();
  LaunchObserver *observer = observer_owned.get();
  observer->mem_ = mem;
  observer->out_ = args.out;
  observer->gfx12_ = gfx12;
  const uint32_t dims = args.dims != 0 ? args.dims : 1;
  {
    // Waves the dispatch places: every workgroup of the grid, ceil(items / wave size) waves each
    // (gfx950 wave64, gfx1250 wave32: kernel_wavefront_size in amdgpu_code_object.cpp).
    auto ceil_div = [](uint64_t a, uint64_t b) { return b == 0 ? 1 : (a + b - 1) / b; };
    const uint64_t gx = ceil_div(args.grid[0], args.block[0] ? args.block[0] : 1);
    const uint64_t gy = dims >= 2 ? ceil_div(args.grid[1], args.block[1] ? args.block[1] : 1) : 1;
    const uint64_t gz = dims >= 3 ? ceil_div(args.grid[2], args.block[2] ? args.block[2] : 1) : 1;
    const uint64_t items = uint64_t{args.block[0]} * args.block[1] * args.block[2];
    observer->expected_waves_ =
        static_cast<size_t>(gx * gy * gz * ceil_div(items, gfx12 ? 32 : 64));
  }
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
  const uint16_t header_bits =
      static_cast<uint16_t>((HSA_FENCE_SCOPE_SYSTEM << HSA_PACKET_HEADER_SCACQUIRE_FENCE_SCOPE) |
                            (HSA_FENCE_SCOPE_SYSTEM << HSA_PACKET_HEADER_SCRELEASE_FENCE_SCOPE));
  hsa_kernel_dispatch_packet_t pkt{};
  amdgpu::AmdExtKernelDispatchPacket ext{};
  std::string packet_hex;
  if (args.cluster[0] != 0) {
    ext.header = static_cast<uint16_t>(HSA_PACKET_TYPE_VENDOR_SPECIFIC | header_bits);
    ext.amd_format = amdgpu::kHsaAmdPacketTypeExtKernelDispatch;
    ext.setup = static_cast<uint8_t>(dims);
    ext.workgroup_size_x = static_cast<uint16_t>(args.block[0]);
    ext.workgroup_size_y = static_cast<uint16_t>(args.block[1]);
    ext.workgroup_size_z = static_cast<uint16_t>(args.block[2]);
    uint32_t counts[3] = {};
    for (int d = 0; d < 3; ++d) {
      const uint32_t wgs = args.block[d] ? args.grid[d] / args.block[d] : 0;
      counts[d] = wgs / args.cluster[d];
    }
    ext.cluster_count_x = counts[0];
    ext.cluster_count_y = static_cast<uint16_t>(counts[1]);
    ext.cluster_count_z = static_cast<uint16_t>(counts[2]);
    ext.cluster_size_x = static_cast<uint8_t>(args.cluster[0]);
    ext.cluster_size_y = static_cast<uint8_t>(args.cluster[1]);
    ext.cluster_size_z = static_cast<uint8_t>(args.cluster[2]);
    ext.private_segment_size = args.private_segment_size;
    ext.group_segment_size = args.group_segment_size;
    ext.kernel_object = kernel_object;
    ext.kernarg_address = reinterpret_cast<void *>(args.kernarg_addr);
    ext.completion_signal.handle = SIGNAL_ADDR_DEFAULT;
    packet_hex = hex_bytes(&ext, sizeof(ext));
  } else {
    pkt.header = HSA_PACKET_TYPE_KERNEL_DISPATCH | header_bits;
    pkt.setup = static_cast<uint16_t>(dims);
    pkt.workgroup_size_x = static_cast<uint16_t>(args.block[0]);
    pkt.workgroup_size_y = static_cast<uint16_t>(args.block[1]);
    pkt.workgroup_size_z = static_cast<uint16_t>(args.block[2]);
    pkt.grid_size_x = args.grid[0];
    pkt.grid_size_y = args.grid[1];
    pkt.grid_size_z = args.grid[2];
    pkt.private_segment_size = args.private_segment_size;
    pkt.group_segment_size = args.group_segment_size;
    pkt.kernel_object = kernel_object;
    pkt.kernarg_address = reinterpret_cast<void *>(args.kernarg_addr);
    pkt.completion_signal.handle = SIGNAL_ADDR_DEFAULT;
    packet_hex = hex_bytes(&pkt, sizeof(pkt));
  }
  h << ",\n\"queue\":{\"xcd\":0,\"ring\":" << quote(hex64(RING_ADDR)) << ",\"ring_size\":" << RING_SIZE
    << ",\"read_ptr\":" << quote(hex64(RING_ADDR + 0x10000))
    << ",\"write_ptr\":" << quote(hex64(RING_ADDR + 0x10008))
    << ",\"doorbell\":" << quote(hex64(RING_ADDR + 0x10010))
    << ",\"signal\":" << quote(hex64(SIGNAL_ADDR_DEFAULT))
    << ",\"aql_packet\":" << quote(packet_hex) << "}";
  observer->header_ = h.str();

  if (args.cluster[0] != 0) {
    queue.submit(ext);
  } else {
    queue.submit(pkt);
  }
  engine->run();
  // The engine stopped without the observer ending the process: no instruction executed after
  // every expected wave was dispatched (an admission failure, or fewer waves than expected).
  std::lock_guard<std::mutex> lk(observer->mu_);
  observer->finish_locked("engine stopped");
  return 0;
}

} // namespace

int main(int argc, char **argv) {
  Args args;
  if (!parse_args(argc, argv, args)) {
    std::fprintf(stderr,
                 "usage: launch_export --kernel-object PATH --kernel NAME --config PATH --out DIR "
                 "[--grid X,Y,Z] [--block X,Y,Z] [--dims N] [--code-base A] [--kernarg-addr A] "
                 "[--arg I:HEX]... [--hidden clr|zero] [--kernarg-hex HEX] [--buffer A:HEX]... "
                 "[--group-segment-size N] [--private-segment-size N] [--target gfx950|gfx1250] "
                 "[--cluster X,Y,Z (gfx1250)]\n");
    return 64;
  }
  return run(args);
}
