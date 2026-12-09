// SPDX-License-Identifier: MIT
//
// Direct atomic oracle (docs/atomic.md): evaluates the pinned rocjitsu atomic evaluators
// (apply_int_atomic, fp_mode::atomic_scalar, fp_mode::atomic_add_packed_16,
// lds_barrier_cell_update_arrive) per lane, with the arguments each completion path of the
// memory pipeline passes, over the cases of a plan written by tools/atomic/gen.py.
//
// The pipeline's own dispatch helpers are file-local to memory_pipeline.cpp, so the per-path
// argument mapping below is a transcription of them (cited by line); the O1 memory corpus
// cross-check (tools/atomic/memcheck.py) checks the Lean semantics against the real pipeline.
//
// Usage: atomic_oracle --plan FILE --corpus ID --jobs a-b --out FILE
//
// Plan lines (tab separated):
//   V <set> <hex value> ...            a value set (operand words, unprefixed hex)
//   J <id> <route> <op> <esz> <denorm> <lds_denorm> <packed_denorm> <legacy> <snan_wins> <snf>
//     <kind> <set> <seed> <count>     a job: kind `product` (old x src, x cmp when the operation
//                                     uses two sources; cmp 0 otherwise) or `random`
// Output: one JSON line per job; `cases` concatenates old, src, cmp and the stored value of each
// case as fixed-width hex (2 * esz digits each). A job the pipeline refuses has admitted=false
// and only its first few cases, with a zero result.

#include "rocjitsu/isa/arch/amdgpu/shared/fp_mode.h"
#include "rocjitsu/vm/amdgpu/atomic_op.h"
#include "rocjitsu/vm/amdgpu/lds_barrier_cell.h"

#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <optional>
#include <sstream>
#include <string>
#include <vector>

using rocjitsu::amdgpu::AtomicOp;
namespace fp_mode = rocjitsu::amdgpu::fp_mode;

namespace {

enum class Route { Scalar, Global, FlatLds, Lds };

struct Cfg {
  uint32_t denorm = 3;        // atomic_denorm_mode
  uint32_t lds_denorm = 3;    // atomic_lds_denorm_mode
  uint32_t packed_denorm = 3; // packed_denorm_mode
  bool legacy = true;         // atomic_legacy_minmax
  bool snan_wins = false;     // atomic_minmax_snan_wins
  bool snf = false;           // atomic_source_nan_first
};

const char *const kOpNames[] = {
    "NONE",       "SWAP",       "CONDXCHG32",  "CMPSWAP",  "MSKOR",          "ADD",
    "SUB",        "SUB_CLAMP",  "COND_SUB",    "WRAP",     "RSUB",           "SMIN",
    "UMIN",       "SMAX",       "UMAX",        "AND",      "OR",             "XOR",
    "INC",        "DEC",        "FCMPSWAP",    "FADD",     "PK_ADD_F16",     "PK_ADD_BF16",
    "FMIN",       "FMAX",       "APPEND",      "CONSUME",  "BARRIER_ARRIVE", "ORDERED_ADD"};
constexpr int kNumOps = sizeof(kOpNames) / sizeof(kOpNames[0]);
static_assert(static_cast<int>(AtomicOp::ORDERED_ADD) == kNumOps - 1);

std::optional<AtomicOp> op_of(const std::string &s) {
  for (int i = 0; i < kNumOps; ++i) {
    if (s == kOpNames[i]) {
      return static_cast<AtomicOp>(i);
    }
  }
  return std::nullopt;
}

std::optional<Route> route_of(const std::string &s) {
  if (s == "scalar") return Route::Scalar;
  if (s == "global") return Route::Global;
  if (s == "flat_lds") return Route::FlatLds;
  if (s == "lds") return Route::Lds;
  return std::nullopt;
}

// memory_pipeline.cpp:1303-1319 (scalar_fp_atomic_operation).
std::optional<fp_mode::ScalarAtomicOp> scalar_fp_atomic_operation(AtomicOp op) {
  switch (op) {
  case AtomicOp::FADD:
    return fp_mode::ScalarAtomicOp::FADD;
  case AtomicOp::FMIN:
    return fp_mode::ScalarAtomicOp::FMIN;
  case AtomicOp::FMAX:
    return fp_mode::ScalarAtomicOp::FMAX;
  case AtomicOp::FCMPSWAP:
    return fp_mode::ScalarAtomicOp::FCMPSWAP;
  default:
    return std::nullopt;
  }
}

// memory_pipeline.cpp:1321-1328 (apply_fp_atomic).
template <typename Bits>
Bits apply_fp_atomic(const Cfg &c, fp_mode::ScalarAtomicOp operation, Bits old_bits,
                     Bits source_bits, Bits compare_bits, uint32_t denorm_mode,
                     bool local = false) {
  return fp_mode::atomic_scalar(operation, old_bits, source_bits, compare_bits, denorm_mode,
                                c.legacy, local || c.snf, c.snan_wins);
}

// memory_pipeline.cpp:1330-1332 (is_packed_add).
bool is_packed_add(AtomicOp op) {
  return op == AtomicOp::PK_ADD_F16 || op == AtomicOp::PK_ADD_BF16;
}

// memory_pipeline.cpp:953-958 (scalar admission), 2161-2180 (rejects_atomic_operation; `local`
// for the LDS pipeline, 2808, and not for the global pipeline, 2239, which admits FLAT lanes later
// routed to LDS).
bool rejects(Route r, AtomicOp op, uint32_t esz) {
  if (op == AtomicOp::NONE) {
    return false;
  }
  if (r == Route::Scalar) {
    return rocjitsu::amdgpu::apply_int_atomic<uint32_t>(op, 0, 0).failed();
  }
  const bool local = r == Route::Lds;
  const bool supported_width = esz == 4 || esz == 8;
  if ((supported_width &&
       (scalar_fp_atomic_operation(op).has_value() ||
        (esz == 8 ? rocjitsu::amdgpu::apply_int_atomic<uint64_t>(op, 0, 0).succeeded()
                  : rocjitsu::amdgpu::apply_int_atomic<uint32_t>(op, 0, 0).succeeded()))) ||
      (esz == 4 && is_packed_add(op)) ||
      (local && ((esz == 4 && (op == AtomicOp::APPEND || op == AtomicOp::CONSUME)) ||
                 (esz == 8 && op == AtomicOp::BARRIER_ARRIVE)))) {
    return false;
  }
  return true;
}

// The value one admitted lane stores.
uint64_t eval(Route r, const Cfg &c, AtomicOp op, uint32_t esz, uint64_t old, uint64_t src,
              uint64_t cmp) {
  const std::optional<fp_mode::ScalarAtomicOp> fp_operation = scalar_fp_atomic_operation(op);
  switch (r) {
  case Route::Scalar:
    // memory_pipeline.cpp:897-901 (scalar_atomic_result).
    return esz == 4 ? rocjitsu::amdgpu::apply_int_atomic<uint32_t>(
                          op, static_cast<uint32_t>(old), static_cast<uint32_t>(src),
                          static_cast<uint32_t>(cmp))
                          .value()
                    : rocjitsu::amdgpu::apply_int_atomic<uint64_t>(op, old, src, cmp).value();
  case Route::Global:
    // memory_pipeline.cpp:1767-1798 (execute_atomic_rmw's mutation; the translated path,
    // 1620-1654, passes the same arguments).
    if (esz == 4) {
      const uint32_t current = static_cast<uint32_t>(old);
      const uint32_t src_val = static_cast<uint32_t>(src);
      const uint32_t cmp_val = static_cast<uint32_t>(cmp);
      if (is_packed_add(op)) {
        return fp_mode::atomic_add_packed_16(current, src_val, op == AtomicOp::PK_ADD_BF16,
                                             /*denorm_mode=*/3, c.snf);
      }
      if (fp_operation) {
        return apply_fp_atomic(c, *fp_operation, current, src_val, cmp_val, c.denorm);
      }
      return rocjitsu::amdgpu::apply_int_atomic(op, current, src_val, cmp_val).value();
    }
    return fp_operation ? apply_fp_atomic(c, *fp_operation, old, src, cmp, c.denorm)
                        : rocjitsu::amdgpu::apply_int_atomic(op, old, src, cmp).value();
  case Route::FlatLds:
  case Route::Lds:
    // memory_pipeline.cpp:1828-1856 (APPEND/CONSUME: `src` is the active lane count).
    if (op == AtomicOp::APPEND || op == AtomicOp::CONSUME) {
      const uint32_t old_val = static_cast<uint32_t>(old);
      const uint32_t active_count = static_cast<uint32_t>(src);
      return op == AtomicOp::APPEND ? old_val + active_count : old_val - active_count;
    }
    if (esz == 4) {
      // memory_pipeline.cpp:1881-1906.
      const uint32_t old_val = static_cast<uint32_t>(old);
      if (is_packed_add(op)) {
        const uint32_t src_val = static_cast<uint32_t>(src);
        return fp_mode::atomic_add_packed_16(old_val, src_val, op == AtomicOp::PK_ADD_BF16,
                                             c.packed_denorm, /*source_first=*/true);
      }
      if (fp_operation) {
        return apply_fp_atomic(c, *fp_operation, old_val, static_cast<uint32_t>(src),
                               static_cast<uint32_t>(cmp), c.lds_denorm, /*local=*/true);
      }
      return rocjitsu::amdgpu::apply_int_atomic(op, old_val, static_cast<uint32_t>(src),
                                                static_cast<uint32_t>(cmp))
          .value();
    }
    // memory_pipeline.cpp:1909-1938.
    if (op == AtomicOp::BARRIER_ARRIVE) {
      return rocjitsu::amdgpu::lds_barrier_cell_update_arrive(old, static_cast<uint32_t>(src));
    }
    if (fp_operation) {
      return apply_fp_atomic(c, *fp_operation, old, src, cmp, c.lds_denorm, /*local=*/true);
    }
    return rocjitsu::amdgpu::apply_int_atomic(op, old, src, cmp).value();
  }
  std::abort();
}

// ---- case generation ----

uint64_t splitmix64(uint64_t &state) {
  uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

enum class Shape { Int, Float, Packed };

Shape shape_of(AtomicOp op) {
  if (is_packed_add(op)) return Shape::Packed;
  if (scalar_fp_atomic_operation(op)) return Shape::Float;
  return Shape::Int;
}

uint64_t width_mask(uint32_t esz) { return esz == 8 ? ~uint64_t{0} : 0xffffffffULL; }

// A random floating operand: the class is chosen first (zero, denormal, normal, infinity, quiet
// or signaling NaN), then the sign and the payload.
uint64_t random_float(uint64_t &rng, uint32_t esz) {
  const uint32_t man_bits = esz == 8 ? 52 : 23;
  const uint32_t exp_bits = esz == 8 ? 11 : 8;
  const uint64_t man_mask = (uint64_t{1} << man_bits) - 1;
  const uint64_t exp_all = (uint64_t{1} << exp_bits) - 1;
  const uint64_t quiet = uint64_t{1} << (man_bits - 1);
  const uint64_t r = splitmix64(rng);
  const uint64_t sign = (splitmix64(rng) & 1) << (man_bits + exp_bits);
  uint64_t man = splitmix64(rng) & man_mask;
  uint64_t e;
  switch (r % 16) {
  case 0: return sign;                                      // zero
  case 1: case 2: e = 0; man = man ? man : 1; break;        // denormal
  case 3: e = exp_all; man = 0; break;                      // infinity
  case 4: e = exp_all; man |= quiet; break;                 // quiet NaN
  case 5: e = exp_all; man &= ~quiet; man = man ? man : 1; break; // signaling NaN
  case 6: e = 1; break;                                     // smallest normals
  case 7: e = exp_all - 1; break;                           // largest normals
  default: e = (splitmix64(rng) % (exp_all - 1)) + 1; break; // normal
  }
  return sign | (e << man_bits) | man;
}

uint16_t random_half(uint64_t &rng, bool bf16) {
  const uint32_t man_bits = bf16 ? 7 : 10;
  const uint32_t exp_bits = bf16 ? 8 : 5;
  const uint16_t man_mask = static_cast<uint16_t>((1u << man_bits) - 1);
  const uint16_t exp_all = static_cast<uint16_t>((1u << exp_bits) - 1);
  const uint16_t quiet = static_cast<uint16_t>(1u << (man_bits - 1));
  const uint64_t r = splitmix64(rng);
  const uint16_t sign = static_cast<uint16_t>((splitmix64(rng) & 1) << 15);
  uint16_t man = static_cast<uint16_t>(splitmix64(rng) & man_mask);
  uint16_t e;
  switch (r % 16) {
  case 0: return sign;
  case 1: case 2: e = 0; man = man ? man : 1; break;
  case 3: e = exp_all; man = 0; break;
  case 4: e = exp_all; man |= quiet; break;
  case 5: e = exp_all; man &= static_cast<uint16_t>(~quiet); man = man ? man : 1; break;
  case 6: e = 1; break;
  case 7: e = static_cast<uint16_t>(exp_all - 1); break;
  default: e = static_cast<uint16_t>((splitmix64(rng) % (exp_all - 1)) + 1); break;
  }
  return static_cast<uint16_t>(sign | (e << man_bits) | man);
}

uint64_t random_operand(uint64_t &rng, Shape shape, AtomicOp op, uint32_t esz) {
  switch (shape) {
  case Shape::Float:
    return random_float(rng, esz);
  case Shape::Packed: {
    const bool bf16 = op == AtomicOp::PK_ADD_BF16;
    return (uint64_t{random_half(rng, bf16)} << 16) | random_half(rng, bf16);
  }
  case Shape::Int:
    break;
  }
  const uint64_t r = splitmix64(rng);
  const uint64_t v = splitmix64(rng);
  switch (r % 8) {
  case 0: return v % 4;
  case 1: return (v % 4) - 2; // near -1 (masked by the caller)
  case 2: return v ^ (uint64_t{1} << 31) ^ (uint64_t{1} << 63);
  default: return v;
  }
}

// Random (old, src, cmp) with relations that exercise equality and cancellation paths.
void random_case(uint64_t &rng, AtomicOp op, uint32_t esz, uint64_t &old, uint64_t &src,
                 uint64_t &cmp) {
  const Shape shape = shape_of(op);
  const uint64_t mask = width_mask(esz);
  const uint64_t sign = esz == 8 ? uint64_t{1} << 63 : uint64_t{1} << 31;
  old = random_operand(rng, shape, op, esz) & mask;
  src = random_operand(rng, shape, op, esz) & mask;
  cmp = random_operand(rng, shape, op, esz) & mask;
  const uint64_t rel = splitmix64(rng) % 16;
  switch (rel) {
  case 0: src = old; break;
  case 1: src = old ^ sign; break; // FADD cancellation, opposite infinities
  case 2: cmp = old; break;        // CMPSWAP / FCMPSWAP equal
  case 3: cmp = old ^ sign; break; // signed zeros
  case 4: cmp = old; src = old; break;
  case 5: src = (old & ~uint64_t{0xffffffff}) | (src & 0xffffffff); break;
  case 6: src = (src & ~uint64_t{0xffffffff}) | (old & 0xffffffff); break; // ORDERED_ADD ids
  case 7: src = (old + 1) & mask; break;
  case 8: src = (old - 1) & mask; break;
  default: break;
  }
  if (shape == Shape::Packed) {
    // Pair the halves: the high half of one operand against the low half of the other.
    if (rel == 9) src = ((old & 0xffff) << 16) | (old >> 16);
    if (rel == 10) src = old ^ 0x80008000u;
  }
}

std::string hex(uint64_t v, uint32_t esz) {
  char buf[17];
  if (esz == 8) {
    std::snprintf(buf, sizeof(buf), "%016" PRIx64, v);
  } else {
    std::snprintf(buf, sizeof(buf), "%08" PRIx32, static_cast<uint32_t>(v));
  }
  return buf;
}

struct Job {
  long id = 0;
  std::string route_name, op_name, kind, set;
  Route route = Route::Global;
  AtomicOp op = AtomicOp::NONE;
  uint32_t esz = 4;
  Cfg cfg;
  uint64_t seed = 0;
  uint64_t count = 0;
};

[[noreturn]] void die(const std::string &msg) {
  std::fprintf(stderr, "atomic_oracle: %s\n", msg.c_str());
  std::exit(2);
}

void run_job(const Job &j, const std::map<std::string, std::vector<uint64_t>> &sets,
             const std::string &corpus, std::FILE *out) {
  const bool admitted = !rejects(j.route, j.op, j.esz) && j.op != AtomicOp::NONE;
  const bool two = rocjitsu::amdgpu::atomic_uses_two_sources(j.op);
  const uint64_t mask = width_mask(j.esz);
  std::string cases;
  uint64_t n = 0;
  const uint64_t limit = admitted ? ~uint64_t{0} : 4;
  auto emit = [&](uint64_t old, uint64_t src, uint64_t cmp) {
    if (n >= limit) return;
    old &= mask;
    src &= mask;
    cmp = two ? cmp & mask : 0;
    const uint64_t result = admitted ? eval(j.route, j.cfg, j.op, j.esz, old, src, cmp) & mask : 0;
    cases += hex(old, j.esz);
    cases += hex(src, j.esz);
    cases += hex(cmp, j.esz);
    cases += hex(result, j.esz);
    ++n;
  };
  if (j.kind == "product") {
    auto it = sets.find(j.set);
    if (it == sets.end()) die("unknown value set " + j.set);
    const std::vector<uint64_t> &v = it->second;
    for (uint64_t a : v) {
      for (uint64_t b : v) {
        if (two) {
          for (uint64_t c : v) emit(a, b, c);
        } else {
          emit(a, b, 0);
        }
      }
    }
  } else if (j.kind == "random") {
    uint64_t rng = j.seed;
    for (uint64_t k = 0; k < j.count; ++k) {
      uint64_t a, b, c;
      random_case(rng, j.op, j.esz, a, b, c);
      emit(a, b, c);
    }
  } else {
    die("unknown job kind " + j.kind);
  }
  std::fprintf(out,
               "{\"v\":1,\"corpus\":\"%s\",\"job\":%ld,\"route\":\"%s\",\"op\":\"%s\","
               "\"width\":%u,\"cfg\":{\"denorm\":%u,\"lds_denorm\":%u,\"packed_denorm\":%u,"
               "\"legacy_minmax\":%s,\"snan_wins\":%s,\"source_nan_first\":%s},"
               "\"kind\":\"%s\",\"set\":\"%s\",\"admitted\":%s,\"n\":%" PRIu64
               ",\"cases\":\"%s\"}\n",
               corpus.c_str(), j.id, j.route_name.c_str(), j.op_name.c_str(), j.esz,
               j.cfg.denorm, j.cfg.lds_denorm, j.cfg.packed_denorm, j.cfg.legacy ? "true" : "false",
               j.cfg.snan_wins ? "true" : "false", j.cfg.snf ? "true" : "false", j.kind.c_str(),
               j.set.c_str(), admitted ? "true" : "false", n, cases.c_str());
}

std::vector<std::string> split_tabs(const std::string &line) {
  std::vector<std::string> out;
  std::string cur;
  std::istringstream is(line);
  while (std::getline(is, cur, '\t')) out.push_back(cur);
  return out;
}

} // namespace

int main(int argc, char **argv) {
  std::string plan, corpus, out_path;
  long first = 0, last = -1;
  for (int i = 1; i < argc; ++i) {
    const std::string a = argv[i];
    if (i + 1 >= argc) die("missing value for " + a);
    const std::string v = argv[++i];
    if (a == "--plan") {
      plan = v;
    } else if (a == "--corpus") {
      corpus = v;
    } else if (a == "--out") {
      out_path = v;
    } else if (a == "--jobs") {
      const size_t dash = v.find('-');
      if (dash == std::string::npos) die("--jobs wants a-b");
      first = std::stol(v.substr(0, dash));
      last = std::stol(v.substr(dash + 1));
    } else {
      die("unknown option " + a);
    }
  }
  if (plan.empty() || corpus.empty() || out_path.empty()) {
    die("usage: atomic_oracle --plan FILE --corpus ID --jobs a-b --out FILE");
  }
  std::ifstream in(plan);
  if (!in) die("cannot read " + plan);
  std::map<std::string, std::vector<uint64_t>> sets;
  std::vector<Job> jobs;
  std::string line;
  while (std::getline(in, line)) {
    if (line.empty()) continue;
    const std::vector<std::string> f = split_tabs(line);
    if (f[0] == "V") {
      if (f.size() < 2) die("bad value set line");
      std::vector<uint64_t> &v = sets[f[1]];
      for (size_t k = 2; k < f.size(); ++k) v.push_back(std::stoull(f[k], nullptr, 16));
    } else if (f[0] == "J") {
      if (f.size() != 15) die("bad job line: " + line);
      Job j;
      j.id = std::stol(f[1]);
      if (j.id < first || j.id > last) continue;
      j.route_name = f[2];
      j.op_name = f[3];
      const auto r = route_of(f[2]);
      const auto op = op_of(f[3]);
      if (!r || !op) die("bad route or operation: " + line);
      j.route = *r;
      j.op = *op;
      j.esz = static_cast<uint32_t>(std::stoul(f[4]));
      if (j.esz != 4 && j.esz != 8) die("bad width: " + line);
      j.cfg.denorm = static_cast<uint32_t>(std::stoul(f[5]));
      j.cfg.lds_denorm = static_cast<uint32_t>(std::stoul(f[6]));
      j.cfg.packed_denorm = static_cast<uint32_t>(std::stoul(f[7]));
      j.cfg.legacy = f[8] == "1";
      j.cfg.snan_wins = f[9] == "1";
      j.cfg.snf = f[10] == "1";
      j.kind = f[11];
      j.set = f[12];
      j.seed = std::stoull(f[13], nullptr, 16);
      j.count = std::stoull(f[14]);
      jobs.push_back(j);
    } else {
      die("bad plan line: " + line);
    }
  }
  std::FILE *out = std::fopen(out_path.c_str(), "w");
  if (!out) die("cannot write " + out_path);
  for (const Job &j : jobs) run_job(j, sets, corpus, out);
  if (std::fclose(out) != 0) die("write failed");
  return 0;
}
