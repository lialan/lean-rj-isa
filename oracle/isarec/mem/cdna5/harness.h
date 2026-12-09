// SPDX-License-Identifier: MIT
/// @file harness.h
/// @brief Run one memory case on fresh one-wave gfx1250 compute units, at both boundaries.
///
///  * callback: load the full pre-state, call ComputeUnitCore::execute_instruction once (the
///    class body prepares the VectorMemState/ScalarMemState request), capture the prepared
///    request and the post-state. No memory is accessed at this boundary (the record keeps the
///    backing log to show it). Tensor DMA (VIMAGE TENSOR_*) is the exception: its class body
///    performs the transfer, so its callback boundary does access memory.
///  * issue: the wave owns a MemModel address space (code fetched through it), its LDS window,
///    scratch and FLAT apertures; ComputeUnitCore::step() fetches, decodes, executes, routes and
///    completes the access synchronously (FUNCTIONAL). While the wave stays in VM_RETRY (an
///    injected Unavailable), step() is called again, up to Case::max_steps times. Recorded: the
///    request at the routing hook, every routed-access observation, the backing access log in
///    completion order with the wave's counters at each access, VM faults, memory-violation
///    offers, the final bytes of every touched page and of the CU's LDS, and the post-state.
///  * deferred gate (Case::gate): after the issue boundary, the wave steps once more (the
///    S_WAIT_ASYNCCNT in Case::tail), the recorder delivers every transaction its multicast
///    engine holds (the issuing participant's own LDS writes, as the immediate engine does) and
///    invokes each completion, then steps until the wait retires. Recorded in RunResult::gate.
#pragma once

#include "json.h"
#include "mem_model.h"
#include "memrec.h"

#include <array>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace memrec {

struct Decoded {
  bool ok = false;
  std::string error;
  int id = -1;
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
  std::vector<std::pair<uint32_t, uint32_t>> sendmsg;
  std::vector<uint32_t> alu_exceptions;
  uint64_t isa_diagnostics = 0;
  bool step = false;
  bool slot_released = false;
};

struct StepInfo {
  bool ret = false;
  std::string run; ///< wave run state after the step, "released" when the slot was reset
  uint64_t pc = 0;
  std::array<uint8_t, 10> wait{};
};

struct MemViolOffer {
  uint64_t addr = 0;
  bool is_write = false;
  uint64_t issue_pc = 0;
};

struct Boundary {
  FullState post;
  Effects fx;
  std::string request_tag; ///< scalar | global | local | none | other
  Fields request;          ///< empty when the instruction prepared no request
  std::vector<Fields> routed;
  std::vector<BackingAccess> accesses;
  std::vector<VmFault> faults;
  std::vector<MemViolOffer> memviol;
  std::vector<StepInfo> steps;
  unsigned fetches = 0, translation_faults = 0, execution_failures = 0, aperture_violations = 0;
  std::map<uint64_t, std::array<uint8_t, kPage>> pages; ///< final bytes of touched data pages
  std::vector<uint8_t> lds;                              ///< final CU LDS bytes
  std::string load_mismatch;
};

/// The deferred cluster-multicast witness of a gate case.
struct GateRun {
  struct TargetsCall {
    uint32_t dispatch_id = 0, wg_id = 0, mask = 0;
    unsigned returned = 0;
  };
  std::vector<TargetsCall> targets_calls; ///< ClusterOperations::lds_targets calls
  std::vector<Fields> submits;            ///< every transaction the engine was handed
  std::vector<StepInfo> wait_steps;       ///< step()s before delivery (the S_WAIT_ASYNCCNT)
  FullState at_wait;                      ///< state after them, before delivery
  std::vector<uint8_t> lds_at_wait;       ///< CU LDS bytes before delivery
  unsigned delivered = 0;                 ///< transactions delivered and completed
  unsigned bytes_written = 0;             ///< LDS bytes the delivery wrote
  std::vector<StepInfo> after_steps;      ///< step()s after the completions
  FullState after;                        ///< state after them
  std::vector<uint8_t> lds_after;         ///< CU LDS bytes after them
};

struct RunResult {
  Decoded dec;
  FullState pre; ///< the pre-state as read back from the CU (issue run)
  uint64_t arith_flags = 0;
  Boundary cb, issue;
  std::vector<uint8_t> lds_pre; ///< initial CU LDS bytes
  GateRun gate;                 ///< filled for gate cases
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
  void run_boundary(const Case &c, bool issue, RunResult &out) const;
};

std::string host_probe_json();
const char *exec_error_name(unsigned e);
const char *run_state_name(unsigned s);
const char *end_reason_name(unsigned s);

} // namespace memrec
