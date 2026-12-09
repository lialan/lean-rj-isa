// SPDX-License-Identifier: MIT
/// @file harness.h
/// @brief Run one memory case on fresh one-wave gfx950 compute units, at both boundaries.
///
///  * callback: load the full pre-state, call ComputeUnitCore::execute_instruction once (the
///    class body prepares the VectorMemState/ScalarMemState request; CDNA4 destination
///    qualification follows), capture the prepared request and the post-state. No memory is
///    accessed at this boundary (the record keeps the backing log to show it).
///  * issue: the wave owns a MemModel address space (code fetched through it), its LDS window,
///    scratch and FLAT apertures; ComputeUnitCore::step() fetches, decodes, executes, routes and
///    completes the access synchronously (FUNCTIONAL). While the wave stays in VM_RETRY (an
///    injected Unavailable), step() is called again, up to Case::max_steps times. Recorded: the
///    request at the routing hook, every routed-access observation, the backing access log in
///    completion order with the wave's counters at each access, VM faults, memory-violation
///    offers, the final bytes of every touched page and of the CU's LDS, and the post-state.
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
  std::string request_tag; ///< scalar | global | local | none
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

struct RunResult {
  Decoded dec;
  FullState pre; ///< the pre-state as read back from the CU (issue run)
  uint64_t arith_flags = 0;
  Boundary cb, issue;
  std::vector<uint8_t> lds_pre; ///< initial CU LDS bytes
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
