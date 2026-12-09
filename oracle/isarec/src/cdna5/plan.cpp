// SPDX-License-Identifier: MIT
// Plan reader and background fill (gfx1250).
//
// Plan format (tools/isarec/gen_cdna5.py writes it; tab-separated, one class per C line followed by
// its operand O lines):
//   C id class mnemonic encoding ir_encoding opcode kind other_kind modifier family fp
//     rejected_modes(csv or -) implicit(csv or -) budget(csv or -)
//   O name dir type size format implicit(0|1)
#include "isarec.h"

#include <fstream>
#include <sstream>

namespace isarec5 {

void fill_background(FullState &s, uint64_t seed) {
  for (unsigned i = 0; i < kSgprBlock; ++i)
    s.sgpr[i] = background(seed, bg_key_sgpr(i));
  for (unsigned i = 0; i < 16; ++i)
    s.ttmp[i] = background(seed, bg_key_ttmp(i));
  for (unsigned r = 0; r < kVgprBlock; ++r)
    for (unsigned l = 0; l < kLanes; ++l)
      s.v(r, l) = background(seed, bg_key_vgpr(r, l));
}

namespace {
std::vector<std::string> split(const std::string &s, char sep) {
  std::vector<std::string> out;
  std::string cur;
  for (char ch : s) {
    if (ch == sep) {
      out.push_back(cur);
      cur.clear();
    } else {
      cur += ch;
    }
  }
  out.push_back(cur);
  return out;
}
} // namespace

std::vector<PlanClass> read_plan(const std::string &path, std::string &error) {
  std::vector<PlanClass> out;
  std::ifstream in(path);
  if (!in) {
    error = "cannot open " + path;
    return {};
  }
  std::string line;
  unsigned n = 0;
  while (std::getline(in, line)) {
    ++n;
    if (line.empty())
      continue;
    auto f = split(line, '\t');
    if (f[0] == "C" && f.size() == 15) {
      PlanClass c;
      c.id = static_cast<unsigned>(std::stoul(f[1]));
      c.cls = f[2];
      c.mnemonic = f[3];
      c.encoding = f[4];
      c.ir_encoding = f[5];
      c.opcode = std::stoi(f[6]);
      c.kind = f[7];
      c.other_kind = f[8];
      c.modifier = f[9];
      c.family = f[10];
      c.fp = f[11] == "1";
      if (f[12] != "-")
        for (const auto &m : split(f[12], ','))
          c.rejected_modes.push_back(std::stoi(m));
      if (f[13] != "-")
        c.implicit = split(f[13], ',');
      if (f[14] != "-")
        c.budget = split(f[14], ',');
      out.push_back(std::move(c));
    } else if (f[0] == "O" && f.size() == 7 && !out.empty()) {
      PlanOperand o;
      o.name = f[1];
      o.dir = f[2];
      o.type = f[3];
      o.size = static_cast<unsigned>(std::stoul(f[4]));
      o.format = f[5];
      o.implicit = f[6] == "1";
      out.back().operands.push_back(std::move(o));
    } else {
      error = path + ":" + std::to_string(n) + ": bad plan line";
      return {};
    }
  }
  return out;
}

} // namespace isarec5
