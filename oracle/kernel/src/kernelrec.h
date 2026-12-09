// SPDX-License-Identifier: MIT
/// @file kernelrec.h
/// @brief O3 kernel recorder: shared types and the canonical JSON writer.
///
/// The recorder runs one eligible gfx950 test launch (inventory/isa/cdna4/o3_fixtures.json) on
/// the pinned rocjitsu build and writes one recording (docs/o3.md, "Recording format"): the
/// normalized launch inputs, the outcome, the schedule, every wave's live-outs at the halt hook
/// and the declared memory regions after dispatch completion.
#pragma once

#include <cstdint>
#include <cstdio>
#include <map>
#include <mutex>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace kernelrec {

std::string hex32(uint32_t v);
std::string hex64(uint64_t v);
std::string hex_bytes(const void *data, size_t n);
std::string quote(const std::string &s);

/// One wave's state at the halt (or cancel) hook, read while its registers are still live.
struct WaveRec {
  // identity
  uint32_t dispatch = 0; ///< ordinal of the launch dispatch (packet) the wave belongs to
  uint32_t raw_dispatch_id = 0, wg_id = 0, wave_in_group = 0;
  uint32_t wg_coord[3] = {0, 0, 0};
  // placement
  uint32_t xcd = 0, se = 0, cu = 0, slot = 0;
  uint64_t generation = 0;
  uint32_t sgpr_base = 0, vgpr_base = 0, lds_base = 0, lds_size = 0;
  uint64_t dispatch_seq = 0, end_seq = 0;
  // live-outs
  std::string end = "halted"; ///< halted | cancelled
  std::string exec_error = "none";
  uint64_t pc = 0, exec = 0, vcc = 0, flat_scratch = 0;
  uint32_t m0 = 0, status = 0, mode = 0, trapsts = 0;
  uint32_t num_sgprs = 0, num_vgprs = 0, accum_base = 0, wf_size = 0;
  uint32_t ttmp[16] = {};
  std::vector<uint32_t> sgpr;
  std::vector<std::vector<uint32_t>> vgpr; ///< [reg][lane], v0.. then a0.. (AccVGPR n at 256+n)
  uint64_t insts = 0;                      ///< instructions issued (trace mode only)
  uint32_t traps = 0;
};

/// A memory region of the launch: its bytes before the run and after dispatch completion.
struct Region {
  std::string name;
  std::string role; ///< code | input | output | inout | kernarg
  uint64_t addr = 0;
  std::vector<uint8_t> init;
  std::vector<uint8_t> final;
  bool observed = false; ///< recorded after the run
};

/// One AQL packet the launch submits.
struct DispatchRec {
  uint32_t ordinal = 0;
  std::string queue; ///< per-xcd | fanout | kfd-fanout | single
  uint32_t xcd = 0;
  uint32_t wg_id_offset = 0;
  std::vector<uint8_t> packet; ///< the 64-byte AQL packet as written to the ring
};

/// Everything a recording holds besides the waves (which the observer collects).
struct Launch {
  std::string fixture, corpus, driver, artifact, kernel, config, load;
  uint64_t load_base = 0, kernel_object = 0;
  std::vector<uint8_t> device_elf, kernel_descriptor;
  std::vector<Region> regions;
  std::vector<DispatchRec> dispatches;
  uint32_t engine_threads = 1;
  uint32_t dispatch_threads = 1; ///< effective SoC::dispatch_threads() after setup
  bool partition_by_xcd = false;
  std::string load_config_host_threads = "auto";
  std::string cpu_limit = "none";
  // scratch (kfd driver)
  uint64_t scratch_backing = 0, scratch_size = 0;
  uint32_t compute_tmpring_size = 0;
  // signal
  uint64_t signal_addr = 0;
  int64_t signal_initial = -1; ///< -1: no completion signal
  int64_t signal_kind = -1;    ///< amd_signal_t::kind the launch wrote, -1: left 0
  /// Effective ComputeUnitCore::arithmetic_flags() of every CU -> number of CUs.
  std::map<uint64_t, uint32_t> cu_flags;
  // cache priming (fanout-primed driver)
  std::string prime;
};

struct Outcome {
  std::string engine = "completed"; ///< completed | exit-request | interrupted
  int exit_code = 0;
  std::string exit_message;
  bool any_cu_active_after = false;
  int64_t signal_after = -1;
  std::vector<uint64_t> wgs_per_xcd;
};

/// Hook data, filled by the observer plugin (serialized by its mutex).
struct Observed {
  std::mutex mu;
  std::vector<WaveRec> waves; ///< in end order
  uint64_t dispatched = 0, halted = 0, cancelled = 0, traps = 0;
  uint64_t instructions = 0;
  std::map<std::string, uint64_t> mnemonics; ///< trace mode
  /// (dispatch, wg, wave) -> placement at dispatch, for waves that never end.
  std::map<std::tuple<uint32_t, uint32_t, uint32_t>, WaveRec> resident;
};

std::string recording_json(const Launch &l, const Outcome &o, Observed &obs, bool trace);

} // namespace kernelrec
