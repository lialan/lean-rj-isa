// SPDX-License-Identifier: MIT
/// @file kernelrec5.cpp
/// @brief kernelrec5: record one gfx1250 O3 kernel launch (docs/o3.md, "gfx1250").
///
/// The gfx1250 counterpart of kernelrec (oracle/kernel/src, which stays the gfx950 recorder: its
/// sources are part of the gfx950 corpus identity). One launch from a spec directory (written by
/// rjhip, oracle/kernel/rjhip, or by tools/o3/o3_cdna5.py): the code object loaded as the
/// rocjitsu tests load it (Executable, the first gfx1250 code object, load_to_memory at 0x10000,
/// the `.kd` symbol), the kernarg segment at its address, every declared region, one AQL kernel
/// dispatch packet (or, with a cluster shape, the AMD extended kernel dispatch packet) on XCD 0 of
/// the given config with one engine thread and one CPU dispatch thread, a completion signal at
/// 0x500000, the SimulatedKfd flat apertures of GPU 0 (as the HIP runtime's device has them). The
/// observer records every wave's live-outs at the halt (or cancel) hook, as
/// kernelrec does, and the declared regions after the dispatch completed.
///
/// Spec (spec.txt, one item per line):
///   fixture ID | artifact PATH | kernel NAME | grid X Y Z | block X Y Z | dims N
///   group_segment N | private_segment N | cluster X Y Z | kernarg ADDR HEX
///   region NAME ROLE ADDR SIZE FILE    (FILE: the region's initial bytes, relative to the spec)
///
/// Usage: kernelrec5 --spec DIR --out FILE [--final-out FILE] --config PATH [--config-label TEXT]
///   [--corpus ID] [--artifact-label TEXT] [--cpu-limit baseline|none] [--trace]
/// --final-out writes every observed region after the run as (u64 address, u64 size, bytes).
/// Exit status: 0 recorded, 2 the launch could not be set up, 64 bad arguments.
#include "aql_queue.h"

#include "embedded_schema.h"
#include "rocjitsu/code/executable.h"
#include "rocjitsu/code/kernel_descriptor_abi.h"
#include "rocjitsu/config/config_loader.h"
#include "rocjitsu/isa/instruction.h"
#include "rocjitsu/vm/amdgpu/aql/amd_vendor_packets.h"
#include "rocjitsu/vm/amdgpu/command_processor.h"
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

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <map>
#include <memory>
#include <mutex>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>

namespace {

using namespace rocjitsu;

constexpr uint64_t CODE_BASE = 0x10000;
constexpr uint64_t SIGNAL_ADDR = 0x500000;
constexpr uint64_t RING_ADDR = 0xF0000000ULL;
constexpr uint64_t SHARED_APERTURE = 0x1000000000000ULL;  // SimulatedKfd GPU 0 LDS aperture
constexpr uint64_t PRIVATE_APERTURE = 0x2000000000000ULL; // and scratch aperture
constexpr const char *TARGET = "gfx1250";

// ---- text helpers --------------------------------------------------------------------------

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

std::string quote(const std::string &s) {
  std::string out = "\"";
  for (char c : s) {
    switch (c) {
    case '"': out += "\\\""; break;
    case '\\': out += "\\\\"; break;
    case '\n': out += "\\n"; break;
    case '\t': out += "\\t"; break;
    default:
      if (static_cast<unsigned char>(c) < 0x20) {
        char buf[8];
        std::snprintf(buf, sizeof buf, "\\u%04x", c);
        out += buf;
      } else {
        out.push_back(c);
      }
    }
  }
  return out + "\"";
}

std::string bytes_json(const std::vector<uint8_t> &v) { return quote(hex_bytes(v.data(), v.size())); }

bool parse_hex(const std::string &hex, std::vector<uint8_t> &out) {
  if (hex.size() % 2)
    return false;
  out.clear();
  for (size_t i = 0; i < hex.size(); i += 2) {
    auto nib = [](char c) -> int {
      if (c >= '0' && c <= '9') return c - '0';
      if (c >= 'a' && c <= 'f') return c - 'a' + 10;
      if (c >= 'A' && c <= 'F') return c - 'A' + 10;
      return -1;
    };
    const int hi = nib(hex[i]), lo = nib(hex[i + 1]);
    if (hi < 0 || lo < 0)
      return false;
    out.push_back(static_cast<uint8_t>(hi * 16 + lo));
  }
  return true;
}

const char *exec_error_name(unsigned e) {
  static constexpr const char *names[] = {
      "none",          "invalidInstructionEncoding", "unsupportedOperandValue",
      "missingExecutionBackend", "invalidRegisterAccess", "unimplementedInstruction",
      "decodeFailure", "illegalInstruction",         "pluginFailure",
      "gwsFailure"};
  return e < std::size(names) ? names[e] : "unknown";
}

// ---- spec ----------------------------------------------------------------------------------

struct Region {
  std::string name, role;
  uint64_t addr = 0;
  std::vector<uint8_t> init, final;
  bool observed = false;
};

struct Spec {
  std::string fixture, artifact, kernel;
  uint32_t grid[3] = {1, 1, 1}, block[3] = {1, 1, 1}, cluster[3] = {0, 0, 0};
  uint32_t dims = 1, group_segment = 0, private_segment = 0;
  uint64_t kernarg_addr = 0x400000;
  std::vector<uint8_t> kernarg;
  std::vector<Region> regions;
};

bool read_spec(const std::string &dir, Spec &s, std::string &err) {
  std::ifstream f(dir + "/spec.txt");
  if (!f) {
    err = "cannot read " + dir + "/spec.txt";
    return false;
  }
  std::string line;
  while (std::getline(f, line)) {
    std::istringstream in(line);
    std::string k;
    in >> k;
    if (k.empty())
      continue;
    if (k == "fixture") {
      in >> s.fixture;
    } else if (k == "artifact") {
      std::getline(in >> std::ws, s.artifact);
    } else if (k == "kernel") {
      in >> s.kernel;
    } else if (k == "grid") {
      in >> s.grid[0] >> s.grid[1] >> s.grid[2];
    } else if (k == "block") {
      in >> s.block[0] >> s.block[1] >> s.block[2];
    } else if (k == "cluster") {
      in >> s.cluster[0] >> s.cluster[1] >> s.cluster[2];
    } else if (k == "dims") {
      in >> s.dims;
    } else if (k == "group_segment") {
      in >> s.group_segment;
    } else if (k == "private_segment") {
      in >> s.private_segment;
    } else if (k == "kernarg") {
      std::string a, h;
      in >> a >> h;
      s.kernarg_addr = std::stoull(a, nullptr, 0);
      if (!parse_hex(h, s.kernarg)) {
        err = "bad kernarg hex";
        return false;
      }
    } else if (k == "region") {
      Region r;
      std::string a, file;
      uint64_t size = 0;
      in >> r.name >> r.role >> a >> size >> file;
      r.addr = std::stoull(a, nullptr, 0);
      std::ifstream b(dir + "/" + file, std::ios::binary);
      r.init.assign(std::istreambuf_iterator<char>(b), std::istreambuf_iterator<char>());
      if (r.init.size() != size) {
        err = "region " + r.name + ": " + file + " is not " + std::to_string(size) + " bytes";
        return false;
      }
      r.observed = r.role != "kernarg";
      s.regions.push_back(std::move(r));
    } else {
      err = "unknown spec item " + k;
      return false;
    }
    if (in.fail()) {
      err = "bad spec line: " + line;
      return false;
    }
  }
  return !s.fixture.empty() && !s.artifact.empty() && !s.kernel.empty();
}

// ---- observation ---------------------------------------------------------------------------

struct WaveRec {
  uint32_t wg_id = 0, wave_in_group = 0, raw_dispatch_id = 0;
  uint32_t wg_coord[3] = {0, 0, 0};
  uint32_t xcd = 0, se = 0, cu = 0, slot = 0;
  uint64_t generation = 0;
  uint32_t sgpr_base = 0, vgpr_base = 0, lds_base = 0, lds_size = 0;
  uint32_t cluster_rank = 0, cluster_size = 1;
  uint64_t dispatch_seq = 0, end_seq = 0;
  std::string end = "halted", exec_error = "none";
  uint64_t pc = 0, exec = 0, vcc = 0, flat_scratch = 0;
  uint32_t m0 = 0, status = 0, mode = 0, trapsts = 0;
  uint32_t num_sgprs = 0, num_vgprs = 0, accum_base = 0, wf_size = 0;
  uint32_t ttmp[16] = {};
  uint32_t wave_sched_mode = 0, excp_flag_user_extra = 0, trap_ctrl = 0;
  bool setreg_vgpr_msb_hazard = false;
  std::vector<uint32_t> sgpr;
  std::vector<std::vector<uint32_t>> vgpr;
  uint64_t insts = 0;
  uint32_t traps = 0;
};

struct CuPlace {
  uint32_t xcd = 0, se = 0, cu = 0;
};

struct Observed {
  std::mutex mu;
  std::vector<WaveRec> waves;
  uint64_t dispatched = 0, halted = 0, cancelled = 0, traps = 0, instructions = 0;
  std::map<std::string, uint64_t> mnemonics;
  std::map<std::tuple<uint32_t, uint32_t>, WaveRec> resident;
};

class Observer final : public ExecutionPlugin, public AmdgpuTrapEntryObserver {
public:
  Observer(Observed &obs, bool trace, std::unordered_map<uint64_t, CuPlace> places)
      : ExecutionPlugin("lean_rj_isa_o3_cdna5"), obs_(obs), trace_(trace), places_(std::move(places)) {}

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
    if (auto it = obs_.resident.find(key(w)); it != obs_.resident.end())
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
  using Key = std::tuple<uint32_t, uint32_t>;
  static Key key(const WaveRec &w) { return {w.wg_id, w.wave_in_group}; }

  void identity(amdgpu::Wavefront &wf, WaveRec &w) {
    const auto it = places_.find(static_cast<uint64_t>(wf.cu().id()));
    const CuPlace p = it == places_.end() ? CuPlace{} : it->second;
    w.xcd = p.xcd;
    w.se = p.se;
    w.cu = p.cu;
    w.raw_dispatch_id = wf.dispatch_id();
    w.wg_id = wf.wg_id();
    w.wave_in_group = wf.wave_in_group();
    for (int d = 0; d < 3; ++d)
      w.wg_coord[d] = wf.wg_coord()[d];
    w.slot = wf.wf_id();
    w.generation = wf.dispatch_generation();
    w.sgpr_base = wf.sgpr_alloc().base;
    w.vgpr_base = wf.vgpr_alloc().base;
    w.lds_base = wf.lds_base();
    w.lds_size = wf.lds_size();
    w.cluster_rank = wf.cluster_rank();
    w.cluster_size = wf.cluster_size();
  }

  void count(const Instruction &inst, amdgpu::Wavefront &wf) {
    std::lock_guard<std::mutex> lk(obs_.mu);
    ++obs_.instructions;
    ++obs_.mnemonics[std::string(inst.mnemonic())];
    WaveRec w;
    identity(wf, w);
    if (auto it = obs_.resident.find(key(w)); it != obs_.resident.end())
      ++it->second.insts;
  }

  void finish(amdgpu::Wavefront &wf, const char *how) {
    std::lock_guard<std::mutex> lk(obs_.mu);
    WaveRec w;
    identity(wf, w);
    if (auto it = obs_.resident.find(key(w)); it != obs_.resident.end()) {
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
    w.wave_sched_mode = wf.wave_sched_mode_raw();
    w.excp_flag_user_extra = wf.gfx12_excp_flag_user_extra_raw();
    w.trap_ctrl = wf.gfx12_trap_ctrl_raw();
    w.setreg_vgpr_msb_hazard = wf.setreg_vgpr_msb_hazard();
    const amdgpu::RegisterAccess regs(wf);
    const uint32_t sbase = wf.sgpr_alloc().base;
    for (uint32_t i = 0; i < w.num_sgprs; ++i)
      w.sgpr.push_back(regs.read_sgpr(sbase + i));
    const uint32_t vbase = wf.vgpr_alloc().base;
    const auto bank = wf.vgpr_bank(false);
    for (uint32_t r = 0; r < bank.count; ++r) {
      std::vector<uint32_t> lanes(w.wf_size);
      for (uint32_t lane = 0; lane < w.wf_size; ++lane)
        lanes[lane] = regs.read_vgpr(vbase + bank.base + r, lane);
      w.vgpr.push_back(std::move(lanes));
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
  uint64_t seq_ = 0;
};

template <typename F> void for_each_cu(SoC *soc, F f) {
  for (uint32_t xi = 0; xi < soc->num_xcds(); ++xi) {
    auto *xcd = soc->xcd(xi);
    for (uint32_t si = 0; si < xcd->num_shader_engines(); ++si) {
      auto *se = xcd->shader_engine(si);
      for (uint32_t ci = 0; ci < se->num_compute_units(); ++ci)
        f(xi, si, ci, se->compute_unit(ci));
    }
  }
}

// ---- recording -----------------------------------------------------------------------------

struct Args {
  std::string spec, out, final_out, config, config_label, corpus, artifact_label;
  std::string cpu_limit = "baseline";
  bool trace = false;
};

struct Run {
  Spec spec;
  std::string artifact_label, config_label;
  uint64_t kernel_object = 0;
  std::vector<uint8_t> device_elf, kernel_descriptor, packet;
  std::vector<Region> code;
  std::map<uint64_t, uint32_t> cu_flags;
  uint64_t max_ticks = 0;
  bool ext_packet = false;
  // outcome
  std::string engine = "completed", exit_message;
  int exit_code = 0;
  bool any_cu_active_after = false;
  int64_t signal_after = -1;
  std::vector<uint64_t> wgs_per_xcd;
};

void wave_json(std::ostringstream &o, const WaveRec &w) {
  o << "{\"key\":{\"dispatch\":0,\"wg\":" << w.wg_id << ",\"wave\":" << w.wave_in_group << "}"
    << ",\"wg_coord\":[" << w.wg_coord[0] << "," << w.wg_coord[1] << "," << w.wg_coord[2] << "]"
    << ",\"placement\":{\"xcd\":" << w.xcd << ",\"se\":" << w.se << ",\"cu\":" << w.cu
    << ",\"slot\":" << w.slot << ",\"generation\":" << w.generation
    << ",\"sgpr_base\":" << w.sgpr_base << ",\"vgpr_base\":" << w.vgpr_base
    << ",\"lds_base\":" << w.lds_base << ",\"lds_size\":" << w.lds_size
    << ",\"raw_dispatch_id\":" << w.raw_dispatch_id << ",\"cluster_rank\":" << w.cluster_rank
    << ",\"cluster_size\":" << w.cluster_size << "}"
    << ",\"seq\":{\"dispatch\":" << w.dispatch_seq << ",\"end\":" << w.end_seq << "}"
    << ",\"end\":" << quote(w.end) << ",\"exec_error\":" << quote(w.exec_error)
    << ",\"traps\":" << w.traps << ",\"insts\":" << w.insts << ",\"wf_size\":" << w.wf_size
    << ",\"num_sgprs\":" << w.num_sgprs << ",\"num_vgprs\":" << w.num_vgprs
    << ",\"accum_base\":" << w.accum_base << ",\"pc\":" << quote(hex64(w.pc))
    << ",\"exec\":" << quote(hex64(w.exec)) << ",\"vcc\":" << quote(hex64(w.vcc))
    << ",\"flat_scratch\":" << quote(hex64(w.flat_scratch)) << ",\"m0\":" << quote(hex32(w.m0))
    << ",\"status\":" << quote(hex32(w.status)) << ",\"mode\":" << quote(hex32(w.mode))
    << ",\"trapsts\":" << quote(hex32(w.trapsts)) << ",\"ttmp\":[";
  for (unsigned i = 0; i < 16; ++i)
    o << (i ? "," : "") << quote(hex32(w.ttmp[i]));
  o << "],\"ext\":{\"wave_sched_mode\":" << quote(hex32(w.wave_sched_mode))
    << ",\"excp_flag_user_extra\":" << quote(hex32(w.excp_flag_user_extra))
    << ",\"trap_ctrl\":" << quote(hex32(w.trap_ctrl))
    << ",\"setreg_vgpr_msb_hazard\":" << (w.setreg_vgpr_msb_hazard ? "true" : "false")
    << "},\"sgpr\":[";
  for (size_t i = 0; i < w.sgpr.size(); ++i)
    o << (i ? "," : "") << quote(hex32(w.sgpr[i]));
  o << "],\"vgpr\":[";
  for (size_t r = 0; r < w.vgpr.size(); ++r)
    o << (r ? "," : "") << quote(hex_bytes(w.vgpr[r].data(), w.vgpr[r].size() * 4));
  o << "]}";
}

std::string recording_json(const Args &a, const Run &r, Observed &obs) {
  std::lock_guard<std::mutex> lk(obs.mu);
  const Spec &s = r.spec;
  std::ostringstream o;
  o << "{\"v\":1,\"schema\":\"lean-rj-isa/o3-recording/v1+cdna5\",\"fixture\":" << quote(s.fixture)
    << ",\"corpus\":" << quote(a.corpus) << ",\n\"launch\":{\"target\":" << quote(TARGET)
    << ",\"driver\":" << quote(r.ext_packet ? "single-cluster" : "single")
    << ",\"config\":{\"path\":" << quote(r.config_label) << ",\"engine_threads\":1"
    << ",\"partition_by_xcd\":false,\"dispatch_threads\":1,\"load_config_host_threads\":\"1\""
    << ",\"cpu_limit\":" << quote(a.cpu_limit) << ",\"max_ticks\":" << r.max_ticks
    << ",\"cu_arithmetic_flags\":{";
  {
    bool f = true;
    for (const auto &[flags, n] : r.cu_flags) {
      o << (f ? "" : ",") << quote(hex64(flags)) << ":" << n;
      f = false;
    }
  }
  o << "}}"
    << ",\n\"code\":{\"artifact\":" << quote(r.artifact_label) << ",\"kernel\":" << quote(s.kernel)
    << ",\"load\":\"segments\",\"load_base\":" << quote(hex64(CODE_BASE))
    << ",\"kernel_object\":" << quote(hex64(r.kernel_object))
    << ",\"kernel_descriptor\":" << bytes_json(r.kernel_descriptor)
    << ",\"device_elf\":" << bytes_json(r.device_elf) << "}"
    << ",\n\"memory\":[";
  std::vector<const Region *> regions;
  for (const auto &c : r.code)
    regions.push_back(&c);
  for (const auto &x : s.regions)
    regions.push_back(&x);
  for (size_t i = 0; i < regions.size(); ++i) {
    const Region &x = *regions[i];
    o << (i ? ",\n" : "\n") << "{\"name\":" << quote(x.name) << ",\"role\":" << quote(x.role)
      << ",\"addr\":" << quote(hex64(x.addr)) << ",\"bytes\":" << bytes_json(x.init) << "}";
  }
  o << "],\n\"dispatches\":[\n{\"ordinal\":0,\"queue\":\"single\",\"xcd\":0,\"wg_id_offset\":0"
    << ",\"packet\":" << bytes_json(r.packet) << "}],\n\"signal\":{\"addr\":"
    << quote(hex64(SIGNAL_ADDR)) << ",\"initial\":1,\"kind\":1},\"scratch\":null,\"prime\":\"\"}";

  uint64_t exec_errors = 0;
  for (const auto &w : obs.waves)
    exec_errors += w.exec_error != "none";
  o << ",\n\"outcome\":{\"engine\":" << quote(r.engine) << ",\"exit_code\":" << r.exit_code
    << ",\"exit_message\":" << quote(r.exit_message)
    << ",\"any_cu_active_after\":" << (r.any_cu_active_after ? "true" : "false")
    << ",\"signal_after\":" << r.signal_after << ",\"waves_dispatched\":" << obs.dispatched
    << ",\"waves_halted\":" << obs.halted << ",\"waves_cancelled\":" << obs.cancelled
    << ",\"waves_resident\":" << obs.resident.size() << ",\"traps\":" << obs.traps
    << ",\"exec_errors\":" << exec_errors << ",\"wgs_per_xcd\":[";
  for (size_t i = 0; i < r.wgs_per_xcd.size(); ++i)
    o << (i ? "," : "") << r.wgs_per_xcd[i];
  o << "]}";

  std::vector<const WaveRec *> waves;
  for (const auto &w : obs.waves)
    waves.push_back(&w);
  std::sort(waves.begin(), waves.end(), [](const WaveRec *x, const WaveRec *y) {
    return std::tie(x->wg_id, x->wave_in_group, x->end_seq) <
           std::tie(y->wg_id, y->wave_in_group, y->end_seq);
  });
  o << ",\n\"waves\":[";
  for (size_t i = 0; i < waves.size(); ++i) {
    o << (i ? ",\n" : "\n");
    wave_json(o, *waves[i]);
  }
  o << "],\n\"memory\":[";
  bool first = true;
  for (const Region &x : s.regions) {
    if (!x.observed)
      continue;
    o << (first ? "\n" : ",\n") << "{\"name\":" << quote(x.name)
      << ",\"addr\":" << quote(hex64(x.addr));
    if (x.final == x.init)
      o << ",\"unchanged\":true}";
    else
      o << ",\"bytes\":" << bytes_json(x.final) << "}";
    first = false;
  }
  o << "],\n\"trace\":";
  if (a.trace) {
    o << "{\"instructions\":" << obs.instructions << ",\"mnemonics\":{";
    bool f = true;
    for (const auto &[m, n] : obs.mnemonics) {
      o << (f ? "" : ",") << quote(m) << ":" << n;
      f = false;
    }
    o << "}}";
  } else {
    o << "null";
  }
  o << "}\n";
  return o.str();
}

/// Forwards load_image to the simulator memory and records every loaded range as a code region.
struct RecordingLoader {
  amdgpu::GpuMemory *mem;
  std::vector<Region> *code;
  void load_image(const uint8_t *src, size_t n, uint64_t addr) {
    mem->load_image(src, n, addr);
    Region r;
    r.name = "code+" + hex64(addr - CODE_BASE);
    r.role = "code";
    r.addr = addr;
    r.init.assign(src, src + n);
    code->push_back(std::move(r));
  }
};

int run(const Args &a) {
  Run r;
  std::string err;
  if (!read_spec(a.spec, r.spec, err)) {
    std::fprintf(stderr, "kernelrec5: %s\n", err.empty() ? "incomplete spec" : err.c_str());
    return 2;
  }
  Spec &s = r.spec;
  r.artifact_label = a.artifact_label.empty() ? s.artifact : a.artifact_label;
  r.config_label = a.config_label.empty() ? a.config : a.config_label;

  util::StringDiagnostic diag;
  auto loaded_or = config::load_config(a.config, kEmbeddedSchema, diag.emitter(), 1);
  if (loaded_or.failed()) {
    std::fprintf(stderr, "kernelrec5: load_config: %s\n", diag.message().c_str());
    return 2;
  }
  auto loaded = std::move(loaded_or).value();
  SoC *soc = loaded.soc();
  amdgpu::GpuMemory *mem = loaded.memory();
  loaded.engine_config.num_threads = 1;
  r.max_ticks = loaded.engine_config.max_ticks;
  soc->set_dispatch_threads(1);
  // The flat apertures the HIP runtime's device gets from SimulatedKfd (simulated_kfd.cpp:3548,
  // gpu_apertures(0) at 6886-6898): without them src_shared_base reads 0 and flat accesses to
  // LDS or scratch are global (compute_unit.cpp:1879).
  soc->set_apertures(SHARED_APERTURE, SHARED_APERTURE + 0xFFFFFFFFULL, PRIVATE_APERTURE,
                     PRIVATE_APERTURE + 0xFFFFFFFFULL);
  auto engine = std::make_unique<simdojo::SimulationEngine>(loaded.engine_config);
  engine->topology().set_root(loaded.take_root());
  if (loaded.wire_links(engine->topology(), diag.emitter()).failed() ||
      engine->create(diag.emitter()).failed()) {
    std::fprintf(stderr, "kernelrec5: engine: %s\n", diag.message().c_str());
    return 2;
  }
  std::unordered_map<uint64_t, CuPlace> places;
  for_each_cu(soc, [&](uint32_t xi, uint32_t si, uint32_t ci, amdgpu::ComputeUnitCore *cu) {
    if (a.cpu_limit == "baseline")
      cu->limit_arithmetic_cpu_level(RJ_CPU_BASELINE);
    ++r.cu_flags[cu->arithmetic_flags()];
    places[static_cast<uint64_t>(cu->id())] = {xi, si, ci};
  });

  Executable exec(s.artifact);
  if (!exec.is_valid() || exec.num_code_objects(ROCJITSU_CODE_TARGET_GFX1250) == 0) {
    std::fprintf(stderr, "kernelrec5: no gfx1250 code object in %s\n", s.artifact.c_str());
    return 2;
  }
  const auto *co = exec.code_object(ROCJITSU_CODE_TARGET_GFX1250, 0);
  r.device_elf.assign(reinterpret_cast<const uint8_t *>(co->image_data()),
                      reinterpret_cast<const uint8_t *>(co->image_data()) + co->image_size());
  RecordingLoader loader{mem, &r.code};
  if (!co->load_to_memory(&loader, CODE_BASE)) {
    std::fprintf(stderr, "kernelrec5: load_to_memory failed\n");
    return 2;
  }
  const uint64_t kd = co->kernel_descriptor_offset(s.kernel);
  if (kd == 0) {
    std::fprintf(stderr, "kernelrec5: kernel descriptor %s.kd not found\n", s.kernel.c_str());
    return 2;
  }
  r.kernel_object = CODE_BASE + kd;
  r.kernel_descriptor.resize(64);
  mem->read_block(r.kernel_object, std::span<uint8_t>(r.kernel_descriptor.data(), 64));

  // The kernarg segment is a declared (unobserved) region; the buffers follow.
  {
    Region k;
    k.name = "kernarg";
    k.role = "kernarg";
    k.addr = s.kernarg_addr;
    k.init = s.kernarg;
    s.regions.insert(s.regions.begin(), std::move(k));
  }
  for (const auto &x : s.regions)
    if (!x.init.empty())
      mem->load_image(x.init.data(), x.init.size(), x.addr);
  // amd_signal_t: kind = AMD_SIGNAL_KIND_USER (1), value = 1.
  mem->write64(SIGNAL_ADDR, 1);
  mem->write64(SIGNAL_ADDR + 8, 1);

  Observed obs;
  auto group = std::make_shared<ExecutionPluginGroup>(PluginSinkConfig{});
  (void)group->add(std::make_unique<Observer>(obs, a.trace, std::move(places)));
  soc->set_plugin_group(group);

  amdgpu::CommandProcessor *cp = soc->xcd(0)->command_processor();
  cp->set_workgroup_id_offset(0);
  test::AqlQueue queue(mem, cp, RING_ADDR, 4096, RING_ADDR + 0x10000, RING_ADDR + 0x10008,
                       RING_ADDR + 0x10010);
  const uint16_t header_bits =
      static_cast<uint16_t>((1u << HSA_PACKET_HEADER_BARRIER) |
                            (HSA_FENCE_SCOPE_SYSTEM << HSA_PACKET_HEADER_SCACQUIRE_FENCE_SCOPE) |
                            (HSA_FENCE_SCOPE_SYSTEM << HSA_PACKET_HEADER_SCRELEASE_FENCE_SCOPE));
  r.ext_packet = s.cluster[0] != 0;
  if (r.ext_packet) {
    // The HIP runtime's clustered launch (clr rocvirtual.cpp): grid = cluster count x cluster
    // size x workgroup size per dimension; setup (dimensions) in byte 3.
    amdgpu::AmdExtKernelDispatchPacket pkt{};
    pkt.header = static_cast<uint16_t>(HSA_PACKET_TYPE_VENDOR_SPECIFIC | header_bits);
    pkt.amd_format = amdgpu::kHsaAmdPacketTypeExtKernelDispatch;
    pkt.setup = static_cast<uint8_t>(s.dims);
    pkt.workgroup_size_x = static_cast<uint16_t>(s.block[0]);
    pkt.workgroup_size_y = static_cast<uint16_t>(s.block[1]);
    pkt.workgroup_size_z = static_cast<uint16_t>(s.block[2]);
    uint32_t counts[3] = {};
    for (int d = 0; d < 3; ++d) {
      const uint32_t wgs = s.block[d] ? s.grid[d] / s.block[d] : 0;
      counts[d] = wgs / (s.cluster[d] ? s.cluster[d] : 1);
    }
    pkt.cluster_count_x = counts[0];
    pkt.cluster_count_y = static_cast<uint16_t>(counts[1]);
    pkt.cluster_count_z = static_cast<uint16_t>(counts[2]);
    pkt.cluster_size_x = static_cast<uint8_t>(s.cluster[0] ? s.cluster[0] : 1);
    pkt.cluster_size_y = static_cast<uint8_t>(s.cluster[1] ? s.cluster[1] : 1);
    pkt.cluster_size_z = static_cast<uint8_t>(s.cluster[2] ? s.cluster[2] : 1);
    pkt.private_segment_size = s.private_segment;
    pkt.group_segment_size = s.group_segment;
    pkt.kernel_object = r.kernel_object;
    pkt.kernarg_address = reinterpret_cast<void *>(s.kernarg_addr);
    pkt.completion_signal.handle = SIGNAL_ADDR;
    r.packet.assign(reinterpret_cast<const uint8_t *>(&pkt),
                    reinterpret_cast<const uint8_t *>(&pkt) + sizeof pkt);
    queue.submit(pkt);
  } else {
    hsa_kernel_dispatch_packet_t pkt{};
    pkt.header = static_cast<uint16_t>(HSA_PACKET_TYPE_KERNEL_DISPATCH | header_bits);
    pkt.setup = static_cast<uint16_t>(s.dims);
    pkt.workgroup_size_x = static_cast<uint16_t>(s.block[0]);
    pkt.workgroup_size_y = static_cast<uint16_t>(s.block[1]);
    pkt.workgroup_size_z = static_cast<uint16_t>(s.block[2]);
    pkt.grid_size_x = s.grid[0];
    pkt.grid_size_y = s.grid[1];
    pkt.grid_size_z = s.grid[2];
    pkt.private_segment_size = s.private_segment;
    pkt.group_segment_size = s.group_segment;
    pkt.kernel_object = r.kernel_object;
    pkt.kernarg_address = reinterpret_cast<void *>(s.kernarg_addr);
    pkt.completion_signal.handle = SIGNAL_ADDR;
    r.packet.assign(reinterpret_cast<const uint8_t *>(&pkt),
                    reinterpret_cast<const uint8_t *>(&pkt) + sizeof pkt);
    queue.submit(pkt);
  }
  engine->run();

  const auto &ex = engine->last_exit();
  r.engine = ex.reason == simdojo::ExitReason::COMPLETED      ? "completed"
             : ex.reason == simdojo::ExitReason::EXIT_REQUEST ? "exit-request"
                                                               : "interrupted";
  r.exit_code = ex.code;
  r.exit_message = ex.message;
  soc->flush_all();
  for (auto &x : s.regions) {
    if (!x.observed)
      continue;
    x.final.resize(x.init.size());
    mem->read_block(x.addr, std::span<uint8_t>(x.final.data(), x.final.size()));
  }
  for_each_cu(soc, [&](uint32_t, uint32_t, uint32_t, amdgpu::ComputeUnitCore *cu) {
    r.any_cu_active_after |= cu->has_active_wfs();
  });
  r.wgs_per_xcd = soc->dispatched_workgroups_per_xcd();
  r.signal_after = static_cast<int64_t>(mem->read64(SIGNAL_ADDR + 8));

  {
    std::ofstream f(a.out, std::ios::binary);
    f << recording_json(a, r, obs);
    if (!f.good())
      return 2;
  }
  if (!a.final_out.empty()) {
    std::ofstream f(a.final_out, std::ios::binary);
    for (const auto &x : s.regions) {
      if (!x.observed)
        continue;
      const uint64_t hdr[2] = {x.addr, x.final.size()};
      f.write(reinterpret_cast<const char *>(hdr), sizeof hdr);
      f.write(reinterpret_cast<const char *>(x.final.data()),
              static_cast<std::streamsize>(x.final.size()));
    }
    if (!f.good())
      return 2;
  }
  return 0;
}

bool parse(int argc, char **argv, Args &a) {
  for (int i = 1; i < argc; ++i) {
    const std::string k = argv[i];
    if (k == "--trace") {
      a.trace = true;
      continue;
    }
    if (i + 1 >= argc)
      return false;
    const std::string v = argv[++i];
    if (k == "--spec") a.spec = v;
    else if (k == "--out") a.out = v;
    else if (k == "--final-out") a.final_out = v;
    else if (k == "--config") a.config = v;
    else if (k == "--config-label") a.config_label = v;
    else if (k == "--corpus") a.corpus = v;
    else if (k == "--artifact-label") a.artifact_label = v;
    else if (k == "--cpu-limit") a.cpu_limit = v;
    else return false;
  }
  return !a.spec.empty() && !a.out.empty() && !a.config.empty() &&
         (a.cpu_limit == "baseline" || a.cpu_limit == "none");
}

} // namespace

int main(int argc, char **argv) {
  Args a;
  if (!parse(argc, argv, a)) {
    std::fprintf(stderr, "usage: kernelrec5 --spec DIR --out FILE [--final-out FILE] --config PATH "
                         "[--config-label TEXT] [--corpus ID] [--artifact-label TEXT] "
                         "[--cpu-limit baseline|none] [--trace]\n");
    return 64;
  }
  return run(a);
}
