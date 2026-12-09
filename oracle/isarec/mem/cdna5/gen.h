// SPDX-License-Identifier: MIT
/// @file gen.h
/// @brief The memory case schedule of a class and the deterministic case builder.
///
/// Every case is a function of (class, schedule entry, per-record seed): the register and
/// memory backgrounds come from the seed, and the operand values, lane masks, addresses,
/// memory overrides, descriptors and injected backing responses from an Rng seeded with it.
#pragma once

#include "memrec.h"

#include <optional>
#include <string>
#include <vector>

namespace memrec {

struct Sched {
  std::string label; ///< variant[/k]: the record's control
  int mode = 7;      ///< rj-arith semantics mode
};

std::vector<Sched> schedule(const PlanClass &pc);

/// The case, or nullopt with @p why when the variant does not apply to the class.
std::optional<Case> build_case(const PlanClass &pc, const Sched &s, uint64_t seed,
                               std::string &why);

} // namespace memrec
