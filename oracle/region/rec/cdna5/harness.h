// SPDX-License-Identifier: MIT
/// @file harness.h
/// @brief Run one region case on a fresh one-wave gfx1250 compute unit.
///
/// The CU is the gfx1250 O1 memory recorder's (oracle/isarec/mem/cdna5/harness.cpp): cdna5/gfx1250,
/// one wave slot, 128-SGPR block, 1024 VGPRs, 64 KiB LDS, FUNCTIONAL mode, memory-wait
/// diagnostics off, CPU tier capped at the baseline, the case's semantics mode. The wave (wave32,
/// 106 SGPRs, 1024 VGPRs, no AGPRs) owns a RegionModel address space (code fetched through it), its
/// LDS window, scratch and FLAT apertures, and starts at kCodePc in the case's pre-state (including
/// its wait counters and the setreg hazard latch). Handlers: sendmsg, ALU exception, memory
/// violation, execution failure and aperture violation record and decline; the trap handler
/// resolver returns {kTba, kTma, false} when the case has a handler. A case with a cluster gets
/// ClusterOperations and the deferring multicast engine (rec.h, Cluster).
///
/// The run: before step k, the case's releases for k (`Wavefront::release_wait_counter`) and, for
/// a delivery step, every held multicast transaction delivered as the immediate engine writes it
/// and completed; then `ComputeUnitCore::step()`. It stops when the wave halted or was cancelled
/// (the observer snapshots the state before the CU frees the registers), when step() returns
/// false, or after `budget` steps.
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

namespace regionrec5 {

using Fields = std::vector<std::pair<std::string, std::string>>;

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
  bool hazard = false; ///< the setreg hazard latch after the step
  uint32_t mode = 0;   ///< MODE after the step (the VGPR-MSB banks are MODE[19:12])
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

/// The cluster multicast witness: what the engine was handed and what each delivery did.
struct Multicast {
  struct TargetsCall {
    uint32_t dispatch_id = 0, wg_id = 0, mask = 0;
    unsigned returned = 0;
  };
  struct Delivery {
    unsigned step = 0;          ///< delivered before this step
    unsigned delivered = 0;     ///< transactions delivered and completed
    unsigned bytes_written = 0; ///< LDS bytes the delivery wrote
  };
  std::vector<TargetsCall> targets_calls; ///< ClusterOperations::lds_targets calls
  std::vector<Fields> submits;            ///< every transaction the engine was handed
  std::vector<Delivery> deliveries;
  unsigned held_at_end = 0; ///< transactions still held when the run stopped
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
  std::vector<BackingAccess> accesses;
  std::vector<VmFault> faults;
  std::vector<MemViolOffer> memviol;
  unsigned fetches = 0, translation_faults = 0, execution_failures = 0, aperture_violations = 0;
  std::map<uint64_t, std::array<uint8_t, kPage>> pages;
  std::vector<uint8_t> lds_pre, lds;
  Multicast multicast;
};

RunResult run_case(const Case &c);

/// Whether @p name is a release counter name (`vmcnt` ... `bvhcnt`, the twelve WaitCounterType
/// names in lower case).
bool is_counter_name(const std::string &name);

const char *exec_error_name(unsigned e);
const char *run_state_name(unsigned s);
const char *end_reason_name(unsigned s);

} // namespace regionrec5
