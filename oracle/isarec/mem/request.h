// SPDX-License-Identifier: MIT
/// @file request.h
/// @brief Every field of a prepared memory request (VectorMemState / ScalarMemState) and of a
/// routed-access observation (MemoryAccessObservation), as ordered JSON fields. The field lists
/// are the comparison schema of docs/memory_oracle.md.
#pragma once

#include "json.h"

namespace rocjitsu {
class Instruction;
namespace amdgpu {
struct MemoryAccessObservation;
}
} // namespace rocjitsu

namespace memrec {

/// scalar | global | local | none (no dynamic state) | other (another pipeline tag).
std::string request_tag(const rocjitsu::Instruction &inst);
/// The request's fields; empty for tag none/other.
Fields request_fields(const rocjitsu::Instruction &inst);
Fields observation_fields(const rocjitsu::amdgpu::MemoryAccessObservation &a);

const char *atomic_op_name(unsigned op);

} // namespace memrec
