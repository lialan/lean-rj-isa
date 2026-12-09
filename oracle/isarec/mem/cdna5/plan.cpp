// SPDX-License-Identifier: MIT
// Plan reader and register background.
//
// Plan format (tools/isarec/gen_mem_cdna5.py writes it; tab-separated, one class per C line followed
// by its operand O lines):
//   C id class mnemonic encoding opcode family state atomic is_load(1|0|-1) fp(1|0)
//   O name dir type size format implicit(0|1)
#include "memrec.h"

#include <fstream>

namespace memrec {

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
    if (f[0] == "C" && f.size() == 11) {
      PlanClass c;
      c.id = static_cast<unsigned>(std::stoul(f[1]));
      c.cls = f[2];
      c.mnemonic = f[3];
      c.encoding = f[4];
      c.opcode = std::stoi(f[5]);
      c.family = f[6];
      c.state = f[7];
      c.atomic = f[8];
      c.is_load = std::stoi(f[9]);
      c.fp = f[10] == "1";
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

} // namespace memrec
