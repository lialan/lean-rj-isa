// SPDX-License-Identifier: MIT
/// @file harness.h
/// @brief Run one region case on a fresh one-wave gfx950 compute unit.
///
/// The CU is the O1 memory recorder's (oracle/isarec/mem/harness.cpp): cdna4/gfx950, one wave
/// slot, 112-SGPR block, 64 KiB LDS, FUNCTIONAL mode, memory-wait diagnostics off, CPU tier capped
/// at the baseline, the case's semantics mode. The wave owns a RegionModel address space (code
/// fetched through it), its LDS window, scratch and FLAT apertures, and starts at kCodePc in the
/// case's pre-state (including its wait counters). Handlers: sendmsg, ALU exception, memory
/// violation, execution failure and aperture violation record and decline; the trap handler
/// resolver returns {kTba, kTma, false} when the case has a handler.
///
/// The run: before step k, the case's releases for k (`Wavefront::release_wait_counter`); then
/// `ComputeUnitCore::step()`. It stops when the wave halted or was cancelled (the observer
/// snapshots the state before the CU frees the registers), when step() returns false, or after
/// `budget` steps.
#pragma once

#include "model.h"
#include "rec.h"

#include <array>
#include <cstdint>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace regionrec {

struct Effects {
  std::string exec_error = "none";
  std::string detail;
  bool halted = false;
  bool cancelled = false;
  bool slot_released = false;
  unsigned trap_entries = 0;
  std::vector<std::pair<uint32_t, uint32_t>> sendmsg;
  std::vector<uint32_t> alu_exceptions;
  uint64_t isa_diagnostics = 0;
  bool step = false; ///< the last step()'s return value
};

struct StepInfo {
  bool ret = false;
  std::string run; ///< run state after the step; "halted"/"cancelled" at the end
  uint64_t pc = 0;
  std::array<uint8_t, 10> wait{};
  uint32_t sleep = 0;
};

/// An instruction the CU executed (the before-execute hook): the step index and its PC.
struct Executed {
  unsigned step = 0;
  uint64_t pc = 0;
  std::string mnemonic;
};

struct MemViolOffer {
  uint64_t addr = 0;
  bool is_write = false;
  uint64_t issue_pc = 0;
};

struct RunResult {
  std::string error; ///< harness failure (CU creation, dispatch)
  uint64_t arith_flags = 0;
  FullState pre, post;
  std::string load_mismatch;
  Effects fx;
  std::string outcome; ///< halted | cancelled | idle | budget
  std::vector<StepInfo> steps;
  std::vector<Executed> executed;
  std::vector<uint64_t> shader_cycles, realtime; ///< values of the clock reads, in order
  std::vector<BackingAccess> accesses;
  std::vector<VmFault> faults;
  std::vector<MemViolOffer> memviol;
  unsigned fetches = 0, translation_faults = 0, execution_failures = 0, aperture_violations = 0;
  std::map<uint64_t, std::array<uint8_t, kPage>> pages;
  std::vector<uint8_t> lds_pre, lds;
};

RunResult run_case(const Case &c);

const char *exec_error_name(unsigned e);
const char *run_state_name(unsigned s);
const char *end_reason_name(unsigned s);

} // namespace regionrec
