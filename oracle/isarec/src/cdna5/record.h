// SPDX-License-Identifier: MIT
/// @file record.h
/// @brief One gfx1250 O1 record as a JSON line (format: oracle/isarec/README.md, "cdna5").
#pragma once

#include "harness.h"
#include "isarec.h"

#include <string>

namespace isarec5 {

struct RecordId {
  unsigned cls = 0;
  std::string mnemonic, family;
  unsigned index = 0; ///< position in the class schedule
  std::string corpus; ///< corpus identity (tools/isarec/gen_cdna5.py)
};

std::string record_json(const RecordId &id, const Case &c, const RunResult &r);

std::string json_quote(const std::string &s);
std::string hex32(uint32_t v);
std::string hex64(uint64_t v);

} // namespace isarec5
