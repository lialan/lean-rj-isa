// SPDX-License-Identifier: MIT
/// @file barrier5rec.cpp
/// @brief barrier5rec: record one gfx1250 barrier case on a whole device (p8-cluster).
///
/// One dispatch of raw gfx1250 code (a kernel descriptor at 0x10000, the code after it) on XCD 0
/// of the given config, as the rocjitsu gfx1250 simulation tests launch their split-barrier
/// kernels (tests/cdna5_sim_test_common.h `write_kernel`, tests/aql_queue.h `dispatch`,
/// `dispatch_clustered`): one engine thread, one dispatch thread, baseline CPU arithmetic. Every
/// wave's full state is recorded when the command processor dispatches it (the seed of a replay)
/// and when it halts or is cancelled; every workgroup's CU and wave count is recorded when it is
/// dispatched.
///
/// Spec (one item per line):
///   case NAME | code HEX... | waves N | wgs N | cluster N | named_blocks N | vgprs N | sgprs N
///   wg_id_x 0|1 | workitem N | lds N | data ADDR HEX... | observe ADDR SIZE
/// `waves` is the waves per workgroup (workgroup size 32 x waves), `wgs` the workgroups,
/// `cluster` the cluster size (0: an ordinary dispatch packet), `lds` the packet's group segment
/// size; `data` loads words at an address before the dispatch, `observe` records a range after it.
/// The record lists every used CU's LDS size.
///
/// Usage: barrier5rec --spec FILE --out FILE --config PATH [--config-label TEXT]
/// Exit status: 0 recorded, 2 the case could not be set up, 64 bad arguments.
#include "aql_queue.h"

#include "embedded_schema.h"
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

constexpr uint64_t KD_ADDR = 0x10000;
constexpr uint64_t SIGNAL_ADDR = 0x500000;
constexpr uint64_t RING_ADDR = 0xF0000000ULL;
constexpr uint32_t VGPR_GRANULE = 8;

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

std::string q(const std::string &s) { return "\"" + s + "\""; }

std::string lanes_hex(const std::vector<uint32_t> &v) {
  std::string s;
  char b[16];
  for (uint32_t x : v) {
    std::snprintf(b, sizeof b, "%08x", x);
    s += b;
  }
  return s;
}

std::string bytes_hex(const std::vector<uint8_t> &v) {
  std::string s;
  char b[4];
  for (uint8_t x : v) {
    std::snprintf(b, sizeof b, "%02x", x);
    s += b;
  }
  return s;
}

const char *exec_error_name(unsigned e) {
  static constexpr const char *names[] = {
      "none",          "invalidInstructionEncoding", "unsupportedOperandValue",
      "missingExecutionBackend", "invalidRegisterAccess", "unimplementedInstruction",
      "decodeFailure", "illegalInstruction",         "pluginFailure",
      "gwsFailure"};
  return e < std::size(names) ? names[e] : "unknown";
}

struct Data {
  uint64_t addr = 0;
  std::vector<uint32_t> words;
};

struct Observe {
  uint64_t addr = 0, size = 0;
  std::vector<uint8_t> bytes;
};

struct Spec {
  std::string name;
  std::vector<uint32_t> code;
  uint32_t waves = 1, wgs = 1, cluster = 0, named_blocks = 0, vgprs = 32, sgprs = 104;
  uint32_t wg_id_x = 0, workitem = 0, lds = 0;
  std::vector<Data> data;
  std::vector<Observe> observe;
};

bool read_spec(const std::string &path, Spec &s) {
  std::ifstream f(path);
  if (!f)
    return false;
  std::string line;
  while (std::getline(f, line)) {
    std::istringstream in(line);
    std::string k;
    if (!(in >> k))
      continue;
    if (k == "case") {
      in >> s.name;
    } else if (k == "code") {
      std::string w;
      while (in >> w)
        s.code.push_back(static_cast<uint32_t>(std::stoul(w, nullptr, 16)));
    } else if (k == "data") {
      Data d;
      std::string w;
      if (!(in >> w))
        return false;
      d.addr = std::stoull(w, nullptr, 16);
      while (in >> w)
        d.words.push_back(static_cast<uint32_t>(std::stoul(w, nullptr, 16)));
      s.data.push_back(std::move(d));
    } else if (k == "observe") {
      Observe ob;
      std::string a;
      if (!(in >> a >> ob.size))
        return false;
      ob.addr = std::stoull(a, nullptr, 16);
      s.observe.push_back(std::move(ob));
    } else {
      uint32_t v = 0;
      if (!(in >> v))
        return false;
      if (k == "waves") s.waves = v;
      else if (k == "wgs") s.wgs = v;
      else if (k == "cluster") s.cluster = v;
      else if (k == "named_blocks") s.named_blocks = v;
      else if (k == "vgprs") s.vgprs = v;
      else if (k == "sgprs") s.sgprs = v;
      else if (k == "wg_id_x") s.wg_id_x = v;
      else if (k == "workitem") s.workitem = v;
      else if (k == "lds") s.lds = v;
      else return false;
    }
  }
  return !s.name.empty() && !s.code.empty() && s.waves && s.wgs && s.vgprs % VGPR_GRANULE == 0 &&
         s.sgprs % 8 == 0;
}

struct State {
  uint64_t pc = 0, exec = 0, vcc = 0, flat_scratch = 0;
  uint32_t m0 = 0, status = 0, mode = 0, trapsts = 0;
  uint32_t ttmp[16] = {};
  uint32_t wave_sched_mode = 0, excp_flag_user_extra = 0, trap_ctrl = 0;
  uint32_t xnack_state_priv = 0, xnack_mask = 0;
  bool setreg_vgpr_msb_hazard = false;
  std::vector<uint32_t> sgpr;
  std::vector<std::vector<uint32_t>> vgpr;
};

struct CuPlace {
  uint32_t xcd = 0, se = 0, cu = 0;
};

struct WaveRec {
  CuPlace place;
  uint32_t slot = 0, dispatch_id = 0, wg = 0, wave = 0, cluster_rank = 0, cluster_size = 1;
  uint64_t generation = 0;
  uint32_t process_id = 0, queue_id = 0, sgpr_base = 0, vgpr_base = 0, lds_base = 0, lds_size = 0;
  uint32_t num_sgprs = 0, num_vgprs = 0, wf_size = 0;
  uint64_t dispatch_seq = 0, end_seq = 0, insts = 0;
  std::string end, exec_error = "none";
  State init, fin;
  bool done = false;
};

struct WgRec {
  uint32_t dispatch_id = 0, wg = 0, waves = 0;
  CuPlace place;
  uint64_t seq = 0;
};

class Observer final : public ExecutionPlugin {
public:
  explicit Observer(std::unordered_map<uint64_t, CuPlace> places)
      : ExecutionPlugin("lean_rj_isa_barrier5"), places_(std::move(places)) {}

  bool requires_serial_hot_hooks() const override { return true; }
  bool observes_hot_hooks_for_wavefront(const amdgpu::Wavefront *) const override { return true; }
  bool observes_before_execute_instruction() const override { return true; }
  bool observes_after_execute_instruction() const override { return false; }
  bool observes_async_instruction_issued() const override { return false; }
  bool observes_memory_instruction_routing() const override { return false; }
  bool observes_vgpr_reads() const override { return false; }
  bool observes_vgpr_writes() const override { return false; }
  bool observes_scalar_register_writes() const override { return false; }
  bool observes_sgpr_reads() const override { return false; }

  void onAmdgpuWorkgroupDispatched(uint32_t dispatch_id, uint32_t wg_id, uint32_t, uint32_t,
                                   std::span<amdgpu::Wavefront *> wfs) override {
    std::lock_guard<std::mutex> lk(mu);
    WgRec g;
    g.dispatch_id = dispatch_id;
    g.wg = wg_id;
    g.waves = static_cast<uint32_t>(wfs.size());
    if (!wfs.empty())
      g.place = place(*wfs[0]);
    g.seq = seq_++;
    wgs.push_back(g);
  }
  void onAmdgpuWavefrontDispatched(amdgpu::Wavefront &wf) override {
    std::lock_guard<std::mutex> lk(mu);
    WaveRec w;
    identity(wf, w);
    w.init = capture(wf);
    w.dispatch_seq = seq_++;
    live_[&wf] = waves.size();
    waves.push_back(std::move(w));
  }
  void onAmdgpuWavefrontHalted(amdgpu::Wavefront &wf) override { finish(wf, "halted"); }
  void onAmdgpuWavefrontCancelled(amdgpu::Wavefront &wf) override { finish(wf, "cancelled"); }
  void onAmdgpuBeforeExecuteInstruction(uint64_t, const Instruction &, amdgpu::Wavefront &wf,
                                        std::span<const uint32_t>) override {
    count(wf);
  }
  void onAmdgpuBeforeExecuteInstruction(uint64_t, const Instruction &,
                                        amdgpu::Wavefront &wf) override {
    count(wf);
  }

  std::mutex mu;
  std::vector<WaveRec> waves;
  std::vector<WgRec> wgs;

private:
  CuPlace place(amdgpu::Wavefront &wf) {
    const auto it = places_.find(static_cast<uint64_t>(wf.cu().id()));
    return it == places_.end() ? CuPlace{} : it->second;
  }

  void identity(amdgpu::Wavefront &wf, WaveRec &w) {
    w.place = place(wf);
    w.slot = wf.wf_id();
    w.dispatch_id = wf.dispatch_id();
    w.wg = wf.wg_id();
    w.wave = wf.wave_in_group();
    w.cluster_rank = wf.cluster_rank();
    w.cluster_size = wf.cluster_size();
    w.generation = wf.dispatch_generation();
    w.process_id = wf.process_id();
    w.queue_id = wf.queue_id();
    w.sgpr_base = wf.sgpr_alloc().base;
    w.vgpr_base = wf.vgpr_alloc().base;
    w.lds_base = wf.lds_base();
    w.lds_size = wf.lds_size();
    w.num_sgprs = wf.num_sgprs();
    w.num_vgprs = wf.num_vgprs();
    w.wf_size = wf.wf_size();
  }

  static State capture(amdgpu::Wavefront &wf) {
    State s;
    s.pc = wf.pc;
    s.exec = wf.exec_raw();
    s.vcc = wf.vcc();
    s.flat_scratch = wf.scratch_base();
    s.m0 = wf.m0();
    s.status = wf.status_raw();
    s.mode = wf.mode_raw();
    s.trapsts = wf.trapsts();
    for (unsigned i = 0; i < 16; ++i)
      s.ttmp[i] = wf.ttmp(i);
    s.wave_sched_mode = wf.wave_sched_mode_raw();
    s.excp_flag_user_extra = wf.gfx12_excp_flag_user_extra_raw();
    s.trap_ctrl = wf.gfx12_trap_ctrl_raw();
    s.xnack_state_priv = wf.gfx1250_xnack_state_priv_raw();
    s.xnack_mask = wf.gfx1250_xnack_mask_raw();
    s.setreg_vgpr_msb_hazard = wf.setreg_vgpr_msb_hazard();
    const amdgpu::RegisterAccess regs(wf);
    const uint32_t sbase = wf.sgpr_alloc().base;
    for (uint32_t i = 0; i < wf.num_sgprs(); ++i)
      s.sgpr.push_back(regs.read_sgpr(sbase + i));
    const uint32_t vbase = wf.vgpr_alloc().base;
    const auto bank = wf.vgpr_bank(false);
    for (uint32_t r = 0; r < bank.count; ++r) {
      std::vector<uint32_t> lanes(wf.wf_size());
      for (uint32_t lane = 0; lane < wf.wf_size(); ++lane)
        lanes[lane] = regs.read_vgpr(vbase + bank.base + r, lane);
      s.vgpr.push_back(std::move(lanes));
    }
    return s;
  }

  void count(amdgpu::Wavefront &wf) {
    std::lock_guard<std::mutex> lk(mu);
    if (auto it = live_.find(&wf); it != live_.end())
      ++waves[it->second].insts;
  }

  void finish(amdgpu::Wavefront &wf, const char *how) {
    std::lock_guard<std::mutex> lk(mu);
    auto it = live_.find(&wf);
    if (it == live_.end())
      return;
    WaveRec &w = waves[it->second];
    live_.erase(it);
    w.fin = capture(wf);
    w.end = how;
    w.exec_error = exec_error_name(static_cast<unsigned>(wf.instruction_execution_error()));
    w.end_seq = seq_++;
    w.done = true;
  }

  std::unordered_map<uint64_t, CuPlace> places_;
  std::unordered_map<const amdgpu::Wavefront *, size_t> live_;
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

void state_json(std::ostringstream &o, const State &s) {
  o << "{\"pc\":" << q(hex64(s.pc)) << ",\"exec\":" << q(hex64(s.exec))
    << ",\"vcc\":" << q(hex64(s.vcc)) << ",\"flat_scratch\":" << q(hex64(s.flat_scratch))
    << ",\"m0\":" << q(hex32(s.m0)) << ",\"status\":" << q(hex32(s.status))
    << ",\"mode\":" << q(hex32(s.mode)) << ",\"trapsts\":" << q(hex32(s.trapsts)) << ",\"ttmp\":[";
  for (unsigned i = 0; i < 16; ++i)
    o << (i ? "," : "") << q(hex32(s.ttmp[i]));
  o << "],\"sched_mode\":" << q(hex32(s.wave_sched_mode))
    << ",\"excp_flag_user_extra\":" << q(hex32(s.excp_flag_user_extra))
    << ",\"trap_ctrl\":" << q(hex32(s.trap_ctrl))
    << ",\"xnack_state_priv\":" << q(hex32(s.xnack_state_priv))
    << ",\"xnack_mask\":" << q(hex32(s.xnack_mask))
    << ",\"setreg_msb_hazard\":" << (s.setreg_vgpr_msb_hazard ? "true" : "false") << ",\"sgpr\":[";
  for (size_t i = 0; i < s.sgpr.size(); ++i)
    o << (i ? "," : "") << q(hex32(s.sgpr[i]));
  o << "],\"vgpr\":[";
  for (size_t r = 0; r < s.vgpr.size(); ++r)
    o << (r ? "," : "") << q(lanes_hex(s.vgpr[r]));
  o << "]}";
}

std::string place_json(const CuPlace &p) {
  return "[" + std::to_string(p.xcd) + "," + std::to_string(p.se) + "," + std::to_string(p.cu) +
         "]";
}

struct Args {
  std::string spec, out, config, config_label;
};

int run(const Args &a) {
  Spec s;
  if (!read_spec(a.spec, s)) {
    std::fprintf(stderr, "barrier5rec: bad spec %s\n", a.spec.c_str());
    return 2;
  }
  util::StringDiagnostic diag;
  auto loaded_or = config::load_config(a.config, kEmbeddedSchema, diag.emitter(), 1);
  if (loaded_or.failed()) {
    std::fprintf(stderr, "barrier5rec: load_config: %s\n", diag.message().c_str());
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
    std::fprintf(stderr, "barrier5rec: engine: %s\n", diag.message().c_str());
    return 2;
  }
  std::unordered_map<uint64_t, CuPlace> places;
  std::map<uint64_t, uint32_t> cu_flags;
  std::map<std::tuple<uint32_t, uint32_t, uint32_t>, uint64_t> lds_bytes;
  for_each_cu(soc, [&](uint32_t xi, uint32_t si, uint32_t ci, amdgpu::ComputeUnitCore *cu) {
    cu->limit_arithmetic_cpu_level(RJ_CPU_BASELINE);
    ++cu_flags[cu->arithmetic_flags()];
    places[static_cast<uint64_t>(cu->id())] = {xi, si, ci};
    lds_bytes[{xi, si, ci}] = cu->lds().size_bytes();
  });

  // The kernel descriptor of tests/cdna5_sim_test_common.h `write_kernel`.
  using namespace rocjitsu::amdhsa;
  kernel_descriptor_t kd{};
  kd.kernel_code_entry_byte_offset = sizeof(kernel_descriptor_t);
  RJ_AMDHSA_BITS_SET(kd.compute_pgm_rsrc1, COMPUTE_PGM_RSRC1_GRANULATED_WORKITEM_VGPR_COUNT,
                     ((s.vgprs / VGPR_GRANULE) - 1));
  RJ_AMDHSA_BITS_SET(kd.compute_pgm_rsrc1, COMPUTE_PGM_RSRC1_GRANULATED_WAVEFRONT_SGPR_COUNT,
                     ((s.sgprs / 8) - 1));
  RJ_AMDHSA_BITS_SET(kd.compute_pgm_rsrc2, COMPUTE_PGM_RSRC2_GFX125_USER_SGPR_COUNT, 2);
  RJ_AMDHSA_BITS_SET(kd.compute_pgm_rsrc2, COMPUTE_PGM_RSRC2_ENABLE_SGPR_WORKGROUP_ID_X,
                     s.wg_id_x);
  RJ_AMDHSA_BITS_SET(kd.compute_pgm_rsrc2, COMPUTE_PGM_RSRC2_ENABLE_VGPR_WORKITEM_ID, s.workitem);
  RJ_AMDHSA_BITS_SET(kd.compute_pgm_rsrc3, COMPUTE_PGM_RSRC3_GFX125_NAMED_BAR_CNT, s.named_blocks);
  mem->load_image(reinterpret_cast<const uint8_t *>(&kd), sizeof(kd), KD_ADDR);
  const uint64_t code_addr = KD_ADDR + sizeof(kernel_descriptor_t);
  mem->load_image(reinterpret_cast<const uint8_t *>(s.code.data()), s.code.size() * 4, code_addr);
  for (const Data &d : s.data)
    mem->load_image(reinterpret_cast<const uint8_t *>(d.words.data()), d.words.size() * 4, d.addr);
  mem->write64(SIGNAL_ADDR, 1);
  mem->write64(SIGNAL_ADDR + 8, 1);

  auto group = std::make_shared<ExecutionPluginGroup>(PluginSinkConfig{});
  auto obs_owned = std::make_unique<Observer>(std::move(places));
  Observer &obs = *obs_owned;
  (void)group->add(std::move(obs_owned));
  soc->set_plugin_group(group);

  amdgpu::CommandProcessor *cp = soc->xcd(0)->command_processor();
  cp->set_workgroup_id_offset(0);
  test::AqlQueue queue(mem, cp, RING_ADDR, 4096, RING_ADDR + 0x10000, RING_ADDR + 0x10008,
                       RING_ADDR + 0x10010);
  const uint16_t wg_size = static_cast<uint16_t>(32 * s.waves);
  if (s.cluster) {
    amdgpu::AmdExtKernelDispatchPacket pkt{};
    pkt.header = HSA_PACKET_TYPE_VENDOR_SPECIFIC;
    pkt.amd_format = amdgpu::kHsaAmdPacketTypeExtKernelDispatch;
    pkt.setup = 1;
    pkt.workgroup_size_x = wg_size;
    pkt.workgroup_size_y = 1;
    pkt.workgroup_size_z = 1;
    pkt.cluster_count_x = s.wgs / s.cluster;
    pkt.cluster_count_y = 1;
    pkt.cluster_count_z = 1;
    pkt.cluster_size_x = static_cast<uint8_t>(s.cluster);
    pkt.cluster_size_y = 1;
    pkt.cluster_size_z = 1;
    pkt.group_segment_size = s.lds;
    pkt.kernel_object = KD_ADDR;
    pkt.completion_signal.handle = SIGNAL_ADDR;
    queue.submit(pkt);
  } else {
    hsa_kernel_dispatch_packet_t pkt{};
    pkt.header = HSA_PACKET_TYPE_KERNEL_DISPATCH;
    pkt.setup = 1;
    pkt.workgroup_size_x = wg_size;
    pkt.workgroup_size_y = 1;
    pkt.workgroup_size_z = 1;
    pkt.grid_size_x = wg_size * s.wgs;
    pkt.grid_size_y = 1;
    pkt.grid_size_z = 1;
    pkt.group_segment_size = s.lds;
    pkt.kernel_object = KD_ADDR;
    pkt.completion_signal.handle = SIGNAL_ADDR;
    queue.submit(pkt);
  }
  engine->run();
  const auto &ex = engine->last_exit();
  const std::string outcome = ex.reason == simdojo::ExitReason::COMPLETED      ? "completed"
                              : ex.reason == simdojo::ExitReason::EXIT_REQUEST ? "exit-request"
                                                                                : "interrupted";
  const int64_t signal_after = static_cast<int64_t>(mem->read64(SIGNAL_ADDR + 8));
  soc->flush_all();
  for (Observe &ob : s.observe) {
    ob.bytes.resize(ob.size);
    mem->read_block(ob.addr, std::span<uint8_t>(ob.bytes.data(), ob.bytes.size()));
  }

  std::lock_guard<std::mutex> lk(obs.mu);
  std::ostringstream o;
  o << "{\"v\":1,\"schema\":\"lean-rj-isa/barrier5/v1\",\"case\":" << q(s.name)
    << ",\"config\":" << q(a.config_label.empty() ? a.config : a.config_label)
    << ",\"cu_arithmetic_flags\":[";
  {
    bool f = true;
    for (const auto &[flags, n] : cu_flags) {
      o << (f ? "" : ",") << q(hex64(flags));
      f = false;
    }
  }
  o << "],\n\"launch\":{\"kernel_object\":" << q(hex64(KD_ADDR)) << ",\"code_addr\":"
    << q(hex64(code_addr)) << ",\"waves\":" << s.waves << ",\"wgs\":" << s.wgs
    << ",\"cluster\":" << s.cluster << ",\"named_blocks\":" << s.named_blocks
    << ",\"vgprs\":" << s.vgprs << ",\"sgprs\":" << s.sgprs << ",\"wg_id_x\":" << s.wg_id_x
    << ",\"workitem\":" << s.workitem << ",\"lds\":" << s.lds << ",\"data\":[";
  for (size_t i = 0; i < s.data.size(); ++i) {
    o << (i ? "," : "") << "{\"addr\":" << q(hex64(s.data[i].addr)) << ",\"words\":[";
    for (size_t k = 0; k < s.data[i].words.size(); ++k)
      o << (k ? "," : "") << q(hex32(s.data[i].words[k]));
    o << "]}";
  }
  o << "],\"code\":[";
  for (size_t i = 0; i < s.code.size(); ++i)
    o << (i ? "," : "") << q(hex32(s.code[i]));
  o << "]},\n\"outcome\":{\"engine\":" << q(outcome) << ",\"signal_after\":" << signal_after
    << "},\n\"observed\":[";
  for (size_t i = 0; i < s.observe.size(); ++i)
    o << (i ? "," : "") << "{\"addr\":" << q(hex64(s.observe[i].addr))
      << ",\"bytes\":" << q(bytes_hex(s.observe[i].bytes)) << "}";
  o << "],\n\"cus\":[";
  {
    bool f = true;
    for (const auto &[k, n] : lds_bytes) {
      bool used = false;
      for (const WaveRec &w : obs.waves)
        used |= std::tuple(w.place.xcd, w.place.se, w.place.cu) == k;
      if (!used)
        continue;
      o << (f ? "" : ",") << "{\"cu\":[" << std::get<0>(k) << "," << std::get<1>(k) << ","
        << std::get<2>(k) << "],\"lds_bytes\":" << n << "}";
      f = false;
    }
  }
  o << "],\n\"workgroups\":[";
  for (size_t i = 0; i < obs.wgs.size(); ++i) {
    const WgRec &g = obs.wgs[i];
    o << (i ? "," : "") << "{\"dispatch_id\":" << g.dispatch_id << ",\"wg\":" << g.wg
      << ",\"waves\":" << g.waves << ",\"cu\":" << place_json(g.place) << ",\"seq\":" << g.seq
      << "}";
  }
  o << "],\n\"waves\":[";
  for (size_t i = 0; i < obs.waves.size(); ++i) {
    const WaveRec &w = obs.waves[i];
    o << (i ? ",\n" : "\n") << "{\"cu\":" << place_json(w.place) << ",\"slot\":" << w.slot
      << ",\"dispatch_id\":" << w.dispatch_id << ",\"wg\":" << w.wg << ",\"wave\":" << w.wave
      << ",\"cluster_rank\":" << w.cluster_rank << ",\"cluster_size\":" << w.cluster_size
      << ",\"generation\":" << w.generation << ",\"process_id\":" << w.process_id
      << ",\"queue_id\":" << w.queue_id << ",\"sgpr_base\":" << w.sgpr_base
      << ",\"vgpr_base\":" << w.vgpr_base << ",\"lds_base\":" << w.lds_base
      << ",\"lds_size\":" << w.lds_size << ",\"num_sgprs\":" << w.num_sgprs
      << ",\"num_vgprs\":" << w.num_vgprs << ",\"wf_size\":" << w.wf_size
      << ",\"seq\":{\"dispatch\":" << w.dispatch_seq << ",\"end\":" << w.end_seq << "}"
      << ",\"insts\":" << w.insts << ",\"end\":" << q(w.done ? w.end : "resident")
      << ",\"exec_error\":" << q(w.exec_error) << ",\n\"init\":";
    state_json(o, w.init);
    o << ",\n\"final\":";
    if (w.done)
      state_json(o, w.fin);
    else
      o << "null";
    o << "}";
  }
  o << "]}\n";
  std::ofstream f(a.out, std::ios::binary);
  f << o.str();
  return f.good() ? 0 : 2;
}

bool parse(int argc, char **argv, Args &a) {
  for (int i = 1; i + 1 < argc; i += 2) {
    const std::string k = argv[i], v = argv[i + 1];
    if (k == "--spec") a.spec = v;
    else if (k == "--out") a.out = v;
    else if (k == "--config") a.config = v;
    else if (k == "--config-label") a.config_label = v;
    else return false;
  }
  return argc % 2 == 1 && !a.spec.empty() && !a.out.empty() && !a.config.empty();
}

} // namespace

int main(int argc, char **argv) {
  Args a;
  if (!parse(argc, argv, a)) {
    std::fprintf(stderr, "usage: barrier5rec --spec FILE --out FILE --config PATH "
                         "[--config-label TEXT]\n");
    return 64;
  }
  return run(a);
}
