// SPDX-License-Identifier: MIT
/// @file harness.h
/// @brief Run one case on a fresh one-wave gfx1250 compute unit.
///
/// Three boundaries:
///  * callback: load the full pre-state, call ComputeUnitCore::execute_instruction once with the
///    decoded instruction (setreg VGPR-MSB hazard consumption, static ISA diagnostics, TTMP/SCC
///    rule, discard rule, the class callback), capture the full post-state;
///  * issue: write the words at the PC, load the state and call ComputeUnitCore::step() once
///    (fetch, decode, VSKIP, trap entry, execute, PC advance, ALU exception delivery);
///  * sequence: write several instructions at the PC and call step() once per instruction,
///    capturing a summary after every step (the gate witnesses, gate.cpp).
/// Every case gets a fresh CU so no CU-level state leaks between records.
#pragma once

#include "isarec.h"

#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace isarec5 {

struct Decoded {
  bool ok = false;
  std::string error;
  int id = -1; ///< class id (index of the execute callback in the cdna5 backend table)
  unsigned size = 0;
  std::string dis;
};

struct Effects {
  bool result_ok = true;
  std::string exec_error = "none";
  std::string detail;
  bool halted = false;
  bool cancelled = false;
  unsigned trap_entries = 0;
  std::vector<std::pair<uint32_t, uint32_t>> sendmsg; ///< (message, M0) per delivery
  std::vector<uint32_t> alu_exceptions;
  uint64_t isa_diagnostics = 0;
  bool step = false;
  bool slot_released = false;
};

/// One step of a sequence case: step()'s return, the wave summary after it and the CU's
/// isa_diagnostic_count() delta of the step.
struct StepSummary {
  bool ret = false;
  std::string run;
  uint64_t pc = 0, exec = 0, vcc = 0;
  uint32_t mode = 0;
  bool setreg_msb_hazard = false;
  uint64_t isa_diagnostics = 0;
};

struct RunResult {
  Decoded dec;
  FullState pre;
  FullState post;
  Effects fx;
  uint64_t arith_flags = 0;
  std::string load_mismatch;
  uint64_t shader_cycles = 0, realtime = 0;
  std::vector<StepSummary> steps; ///< sequence boundary
  std::vector<Decoded> seq_decode; ///< sequence boundary: every instruction's decode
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

std::string host_probe_json();

const char *exec_error_name(unsigned e);
const char *run_state_name(unsigned s);
const char *end_reason_name(unsigned s);

} // namespace isarec5
