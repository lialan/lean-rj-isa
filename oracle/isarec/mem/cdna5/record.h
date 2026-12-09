// SPDX-License-Identifier: MIT
/// @file record.h
/// @brief One O1 memory record as a JSON line (format: docs/memory_oracle.md).
#pragma once

#include "harness.h"
#include "memrec.h"

#include <string>

namespace memrec {

struct RecordId {
  unsigned cls = 0;
  std::string mnemonic, family;
  unsigned index = 0; ///< position in the class schedule
  std::string corpus; ///< corpus identity (tools/isarec/gen_mem_cdna5.py)
};

std::string record_json(const RecordId &id, const Case &c, const RunResult &r);

} // namespace memrec
