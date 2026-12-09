// SPDX-License-Identifier: MIT
/// @file harness.h
/// @brief Run one case on a fresh one-wave gfx950 compute unit.
///
/// Two boundaries:
///  * callback: load the full pre-state, call ComputeUnitCore::execute_instruction once with the
///    decoded instruction (static ISA diagnostics, TTMP/SCC rule, discard rule, the class
///    callback), capture the full post-state;
///  * issue: write the words at the PC, load the state and call ComputeUnitCore::step() once
///    (fetch, decode, VSKIP, trap entry, execute, PC advance, ALU exception delivery).
/// Every case gets a fresh CU so no CU-level state leaks between records.
#pragma once

#include "isarec.h"

#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace isarec {

struct Decoded {
  bool ok = false;
  std::string error;
  int id = -1; ///< class id (index of the execute callback in the cdna4 backend table)
  unsigned size = 0;
  std::string dis;
};

struct Effects {
  bool result_ok = true;           ///< callback: execute_instruction() succeeded
  std::string exec_error = "none"; ///< Wavefront::instruction_execution_error()
  std::string detail;              ///< failure detail text
  bool halted = false;             ///< onAmdgpuWavefrontHalted fired (post = halt snapshot)
  bool cancelled = false;          ///< onAmdgpuWavefrontCancelled fired (post = cancel snapshot)
  unsigned trap_entries = 0;       ///< AmdgpuTrapEntryObserver calls
  std::vector<std::pair<uint32_t, uint32_t>> sendmsg; ///< (message, M0) per delivery
  std::vector<uint32_t> alu_exceptions;               ///< pending causes per ALU handler call
  uint64_t isa_diagnostics = 0;                       ///< isa_diagnostic_count() delta
  bool step = false;                                  ///< issue: step() return value
  bool slot_released = false; ///< the wave was reset without a halt/cancel snapshot
};

struct RunResult {
  Decoded dec;
  FullState pre;  ///< the pre-state as read back from the CU after loading
  FullState post; ///< the post-state
  Effects fx;
  uint64_t arith_flags = 0;
  std::string load_mismatch; ///< non-empty when the read-back pre-state differs from the case
  /// The CU clocks after the boundary: the values an S_MEMTIME / S_MEMREALTIME of the
  /// recorded instruction read (`shader_cycles()`, `realtime_clock()`).
  uint64_t shader_cycles = 0, realtime = 0;
};

class Harness {
public:
  Harness();
  ~Harness();
  Decoded decode(const std::vector<uint32_t> &words) const;
  RunResult run(const Case &c) const;

private:
  struct Impl;
  std::unique_ptr<Impl> impl_;
};

/// JSON object: glibc, tunables, CPUID, libm probe, MXCSR, rounding, rj_cpu flags, scalar
/// overrides, and the effective arithmetic flags of a CU per semantics mode.
std::string host_probe_json();

const char *exec_error_name(unsigned e);
const char *run_state_name(unsigned s);
const char *end_reason_name(unsigned s);

} // namespace isarec
