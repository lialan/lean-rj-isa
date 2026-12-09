// SPDX-License-Identifier: MIT
// Memory request records and rocjitsu's request states (docs/ffi.md, "Memory requests").
//
// A record (wire::MemRecord, schema 1) holds the `exact` fields of a prepared request; build()
// turns it into the VectorMemState or ScalarMemState a native class body would hand to set_data,
// so the compute unit routes, translates, completes and writes it back as usual. fields_of() is
// the inverse view of a native state (every `exact` field, record encoding) and compare() the
// shadow-mode comparison of two states.
#ifndef RJISA_LEAN_MEM_CDNA4_H_
#define RJISA_LEAN_MEM_CDNA4_H_

#include "rjisa_wire.hpp"

#include <cstdint>
#include <memory>
#include <string>
#include <vector>

namespace rocjitsu {
class DynamicInstState;
class Instruction;
} // namespace rocjitsu

namespace rjisa::mem {

// The request state of a record: VectorMemState(GLOBAL_MEM) for kind 1, VectorMemState(LOCAL_MEM)
// for kind 2, ScalarMemState for kind 3, with the record's fields over the member initializers.
// `dst_reg_base` and `ds2_dst_reg_base` are relative to the wave's VGPR allocation in the record;
// `vgpr_base` (vgpr_alloc().base) is added. With `inst`, the state is acquired from the instruction
// (acquire_data, reusing its retired state as the native bodies do), otherwise freshly allocated.
// Null, with `why`, when a value does not fit its member or cannot be rebuilt from the record
// (`image_bc_format` set, a non-empty `aux_state`).
std::unique_ptr<rocjitsu::DynamicInstState> build(const wire::MemRecord &m, uint32_t vgpr_base,
                                                  rocjitsu::Instruction *inst, std::string &why);

// The record kind of a state (0 for a tag other than SCALAR_MEM, GLOBAL_MEM, LOCAL_MEM) and every
// `exact` field of it in schema order, encoded as in a record.
uint16_t kind_of(const rocjitsu::DynamicInstState &d);
std::vector<wire::MemField> fields_of(const rocjitsu::DynamicInstState &d);

struct FieldDiff {
  std::string loc; // field key, with [lane] or [byte] for arrays and byte strings
  uint64_t lean = 0, native = 0;
};

// Differences between Lean's request state and the native one: the kind, then every `exact`
// field; per-lane fields (64-lane arrays) only in the lanes of exec_mask (both states' masks,
// which are themselves compared exactly), every other field exactly.
std::vector<FieldDiff> compare(const rocjitsu::DynamicInstState &lean,
                               const rocjitsu::DynamicInstState &native);

} // namespace rjisa::mem

#endif // RJISA_LEAN_MEM_CDNA4_H_
