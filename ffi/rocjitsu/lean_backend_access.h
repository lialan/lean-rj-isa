// SPDX-License-Identifier: MIT
// rjisa::LeanBackendAccess, shared by the cdna4 and cdna5 adapters (lean_backend_cdna4.cpp,
// cdna5/lean_backend_cdna5.cpp): one definition of the friend patch 0001 declares.
#ifndef RJISA_LEAN_BACKEND_ACCESS_H_
#define RJISA_LEAN_BACKEND_ACCESS_H_

#include "rocjitsu/vm/amdgpu/compute_unit.h"
#include "rocjitsu/vm/amdgpu/wavefront.h"

#include <cstdint>
#include <utility>
#include <vector>

namespace rjisa {

// Friend of amdgpu::Wavefront and amdgpu::ComputeUnitCore (patch 0001): the owning compute unit,
// whose raw register storage the request gather and the shadow snapshots read without producing
// observation callbacks, the trap state no getter returns, and the shadow capture of the CU-side
// events of one native callback.
struct LeanBackendAccess {
  using Wf = ::rocjitsu::amdgpu::Wavefront;
  using Cu = ::rocjitsu::amdgpu::ComputeUnitCore;

  static const Cu &cu(const Wf &wf) { return wf.raw_cu(); }
  static bool trap_resume_exec_edited(const Wf &wf) { return wf.trap_resume_exec_edited_; }
  static uint64_t icache_epoch(const Wf &wf) { return wf.raw_cu().inst_cache_.epoch(); }
  // The CU's concrete GPU target (ComputeUnitCore::Config::target), the target its decoder was
  // created for; ROCJITSU_CODE_TARGET_INVALID when the CU was created from its ISA family.
  static rj_code_target_id_t target(const Wf &wf) { return wf.raw_cu().config_.target; }

  // What a native callback made the CU do: messages with the live M0, trap completions, the
  // functional-yield request.
  struct CuEvents {
    std::vector<std::pair<uint32_t, uint32_t>> sendmsg;
    uint32_t trap_complete = 0;
    bool yield = false;
  };

  // Run `body` with the CU's message and trap-completion handlers wrapped (each call recorded,
  // then forwarded to the installed handler) and the yield request cleared; restore all three
  // afterwards (the yield request ORed with the body's).
  template <typename F> static CuEvents capture(Wf &wf, F &&body) {
    Cu &cu = wf.raw_cu();
    CuEvents ev;
    struct Restore {
      Cu &cu;
      Cu::SendmsgHandler send;
      Cu::TrapCompletionHandler done;
      bool yield;
      ~Restore() {
        cu.functional_yield_requested_ = yield || cu.functional_yield_requested_;
        cu.sendmsg_handler_ = std::move(send);
        cu.trap_completion_handler_ = std::move(done);
      }
    } restore{cu, std::move(cu.sendmsg_handler_), std::move(cu.trap_completion_handler_),
              std::exchange(cu.functional_yield_requested_, false)};
    cu.sendmsg_handler_ = [&restore, &ev](Wf &w, uint32_t message) {
      ev.sendmsg.emplace_back(message, w.m0());
      return restore.send && restore.send(w, message);
    };
    cu.trap_completion_handler_ = [&restore, &ev](Wf &w) {
      ++ev.trap_complete;
      if (restore.done) {
        restore.done(w);
      }
    };
    body();
    ev.yield = cu.functional_yield_requested_;
    return ev;
  }
};

} // namespace rjisa

#endif // RJISA_LEAN_BACKEND_ACCESS_H_
