// SPDX-License-Identifier: MIT
/// @file harness.h
/// @brief Run one O3 launch (one fixture of inventory/isa/cdna4/o3_fixtures.json) in rocjitsu.
#pragma once

#include "kernelrec.h"

#include <cstdint>
#include <string>

namespace kernelrec {

/// Command-line parameters of one launch; tools/kernel/o3.py builds them from the fixture's
/// `recorder` block.
struct Args {
  std::string fixture, corpus, driver, artifact, artifact_label, kernel, config, config_label, out;
  std::string load = "segments";     ///< segments (load_to_memory) | sections (.rodata + .text)
  std::string inputs;                ///< vector_add | matmul | matmul-guard (aql drivers)
  std::string host_threads = "auto"; ///< load_config host threads: auto (the loader's policy) or N
  std::string acquire = "none", release = "none";
  std::string cpu_limit = "none"; ///< none | baseline (limit_arithmetic_cpu_level on every CU)
  uint32_t n = 0, grid = 0, block = 64, total_wgs = 0;
  uint32_t engine_threads = 1, dispatch_threads = 0;
  bool partition_by_xcd = false;
  int64_t signal = -1; ///< initial completion-signal value, -1 for none
  int64_t signal_kind = -1; ///< amd_signal_t::kind written at the signal, -1 to leave it 0
  bool trace = false;
};

/// Run the launch; fills @p l and @p out, the observer fills @p obs. Returns 0 when the launch
/// ran (whatever its outcome), 2 when it could not be set up.
int run_launch(const Args &a, Launch &l, Outcome &out, Observed &obs);

} // namespace kernelrec
