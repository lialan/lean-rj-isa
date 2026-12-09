// SPDX-License-Identifier: MIT
// isarec5: O1 per-instruction recorder for gfx1250 (lean-rj-isa plan §3 O1, cdna5).
//
//   isarec5 record --plan FILE --seed N --corpus ID --classes ID[,ID...] [--out FILE]
//                  [--summary FILE] [--isolate]
//       Record every scheduled case of the listed classes as JSON lines. --isolate runs each
//       case in a forked child so a crash costs only that case (reported in the summary).
//   isarec5 schedule --plan FILE --classes ID[,ID...] [--seed N]   cases and words per class
//   isarec5 decode WORD...                               class id, size and disassembly
//   isarec5 probe                                        host probe and effective flags (JSON)
#include "gen.h"
#include "harness.h"
#include "isarec.h"
#include "record.h"

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <sys/wait.h>
#include <unistd.h>
#include <vector>

using namespace isarec5;

namespace {

std::vector<unsigned> parse_ids(const std::string &s) {
  std::vector<unsigned> out;
  size_t p = 0;
  while (p < s.size()) {
    size_t e = s.find(',', p);
    if (e == std::string::npos)
      e = s.size();
    out.push_back(static_cast<unsigned>(std::stoul(s.substr(p, e - p))));
    p = e + 1;
  }
  return out;
}

uint64_t record_seed(uint64_t seed, unsigned cls, unsigned index) {
  return splitmix64(seed ^ splitmix64((uint64_t{cls} << 20) | index));
}

/// The case is kept only if rocjitsu decodes its words to the intended class and consumes all of
/// them (a sequence: every instruction decodes and together they cover the words).
bool check_decode(const PlanClass &pc, const Case &c, const RunResult &r, std::string &why) {
  if (!r.dec.ok) {
    why = "decode failed: " + r.dec.error.substr(0, 120);
    return false;
  }
  if (r.dec.id != static_cast<int>(pc.id)) {
    why = "decoded as class " + std::to_string(r.dec.id);
    return false;
  }
  const size_t bytes = 4 * c.words.size();
  if (c.boundary != "sequence") {
    if (r.dec.size != bytes) {
      why = "decoded size differs from the words";
      return false;
    }
    return true;
  }
  size_t total = 0;
  for (const Decoded &d : r.seq_decode) {
    if (!d.ok) {
      why = "sequence decode failed";
      return false;
    }
    total += d.size;
  }
  if (total != bytes || r.seq_decode.size() != c.steps) {
    why = "sequence decode does not cover the words";
    return false;
  }
  return true;
}

/// Run one case, in a forked child when @p isolate. Returns the JSON line or an error.
bool run_one(const Harness &h, const PlanClass &pc, const Case &c, unsigned index, bool isolate,
             const std::string &corpus, std::string &line, std::string &why) {
  RecordId id{pc.id, pc.mnemonic, pc.family, index, corpus};
  if (!isolate) {
    RunResult r = h.run(c);
    if (!check_decode(pc, c, r, why))
      return false;
    line = record_json(id, c, r);
    return true;
  }
  int fds[2];
  if (pipe(fds) != 0) {
    why = "pipe failed";
    return false;
  }
  std::fflush(stdout);
  const pid_t pid = fork();
  if (pid == 0) {
    close(fds[0]);
    std::string l, w;
    const bool ok = run_one(h, pc, c, index, false, corpus, l, w);
    std::string msg = (ok ? "R" : "S") + (ok ? l : w);
    size_t off = 0;
    while (off < msg.size()) {
      ssize_t n = write(fds[1], msg.data() + off, msg.size() - off);
      if (n <= 0)
        _exit(3);
      off += static_cast<size_t>(n);
    }
    close(fds[1]);
    _exit(0);
  }
  close(fds[1]);
  std::string msg;
  char buf[65536];
  ssize_t n;
  while ((n = read(fds[0], buf, sizeof buf)) > 0)
    msg.append(buf, static_cast<size_t>(n));
  close(fds[0]);
  int status = 0;
  waitpid(pid, &status, 0);
  if (!WIFEXITED(status) || WEXITSTATUS(status) != 0 || msg.empty()) {
    why = WIFSIGNALED(status) ? "crash signal " + std::to_string(WTERMSIG(status))
                              : "child exit " + std::to_string(WEXITSTATUS(status));
    return false;
  }
  if (msg[0] == 'S') {
    why = msg.substr(1);
    return false;
  }
  line = msg.substr(1);
  return true;
}

int cmd_record(int argc, char **argv) {
  std::string plan_path, out_path, summary_path, classes, corpus;
  uint64_t seed = 0;
  bool isolate = false;
  for (int i = 2; i < argc; ++i) {
    std::string k = argv[i];
    auto next = [&]() -> std::string { return i + 1 < argc ? argv[++i] : ""; };
    if (k == "--plan")
      plan_path = next();
    else if (k == "--out")
      out_path = next();
    else if (k == "--summary")
      summary_path = next();
    else if (k == "--classes")
      classes = next();
    else if (k == "--seed")
      seed = std::stoull(next(), nullptr, 0);
    else if (k == "--corpus")
      corpus = next();
    else if (k == "--isolate")
      isolate = true;
    else {
      std::fprintf(stderr, "bad argument %s\n", k.c_str());
      return 2;
    }
  }
  std::string err;
  auto plan = read_plan(plan_path, err);
  if (!err.empty()) {
    std::fprintf(stderr, "%s\n", err.c_str());
    return 2;
  }
  std::map<unsigned, const PlanClass *> by_id;
  for (const auto &c : plan)
    by_id[c.id] = &c;
  FILE *out = out_path.empty() ? stdout : std::fopen(out_path.c_str(), "w");
  FILE *sum = summary_path.empty() ? stderr : std::fopen(summary_path.c_str(), "w");
  if (!out || !sum) {
    std::fprintf(stderr, "cannot open output\n");
    return 2;
  }
  Harness h;
  for (unsigned cid : parse_ids(classes)) {
    auto it = by_id.find(cid);
    if (it == by_id.end()) {
      std::fprintf(stderr, "class %u not in plan\n", cid);
      return 2;
    }
    const PlanClass &pc = *it->second;
    const auto sched = schedule(pc);
    std::map<std::string, unsigned> skipped;
    unsigned recorded = 0;
    std::set<std::string> boundaries;
    std::set<int> modes;
    for (unsigned idx = 0; idx < sched.size(); ++idx) {
      std::string why;
      auto c = build_case(pc, sched[idx], record_seed(seed, pc.id, idx), why);
      if (!c) {
        ++skipped["not applicable: " + why];
        continue;
      }
      std::string line;
      if (!run_one(h, pc, *c, idx, isolate, corpus, line, why)) {
        ++skipped[why];
        continue;
      }
      std::fputs(line.c_str(), out);
      std::fputc('\n', out);
      ++recorded;
      boundaries.insert(c->boundary);
      modes.insert(c->mode);
    }
    std::fprintf(sum, "{\"class\":%u,\"mnemonic\":%s,\"family\":%s,\"scheduled\":%zu,\"recorded\":%u,"
                      "\"modes\":[",
                 pc.id, json_quote(pc.mnemonic).c_str(), json_quote(pc.family).c_str(),
                 sched.size(), recorded);
    bool first = true;
    for (int m : modes) {
      std::fprintf(sum, "%s%d", first ? "" : ",", m);
      first = false;
    }
    std::fprintf(sum, "],\"boundaries\":[");
    first = true;
    for (const auto &b : boundaries) {
      std::fprintf(sum, "%s%s", first ? "" : ",", json_quote(b).c_str());
      first = false;
    }
    std::fprintf(sum, "],\"skipped\":{");
    first = true;
    for (const auto &[k, v] : skipped) {
      std::fprintf(sum, "%s%s:%u", first ? "" : ",", json_quote(k).c_str(), v);
      first = false;
    }
    std::fprintf(sum, "}}\n");
    std::fflush(out);
    std::fflush(sum);
  }
  if (out != stdout)
    std::fclose(out);
  if (sum != stderr)
    std::fclose(sum);
  return 0;
}

int cmd_schedule(int argc, char **argv) {
  std::string plan_path, classes;
  uint64_t seed = 0;
  for (int i = 2; i + 1 < argc; i += 2) {
    std::string k = argv[i];
    if (k == "--plan")
      plan_path = argv[i + 1];
    else if (k == "--classes")
      classes = argv[i + 1];
    else if (k == "--seed")
      seed = std::stoull(argv[i + 1], nullptr, 0);
  }
  std::string err;
  auto plan = read_plan(plan_path, err);
  if (!err.empty()) {
    std::fprintf(stderr, "%s\n", err.c_str());
    return 2;
  }
  std::set<unsigned> want;
  for (unsigned c : parse_ids(classes))
    want.insert(c);
  for (const auto &pc : plan) {
    if (!want.count(pc.id))
      continue;
    const auto s = schedule(pc);
    std::printf("%u %s %zu\n", pc.id, pc.mnemonic.c_str(), s.size());
    for (size_t i = 0; i < s.size(); ++i) {
      std::string why;
      auto c = build_case(pc, s[i], record_seed(seed, pc.id, static_cast<unsigned>(i)), why);
      std::string words;
      if (c)
        for (uint32_t w : c->words)
          words += " " + hex32(w);
      std::printf("  %zu %s %s m%d %s%s\n", i, s[i].label.c_str(), s[i].boundary.c_str(),
                  s[i].mode, c ? "" : why.c_str(), words.c_str());
    }
  }
  return 0;
}

int cmd_decode(int argc, char **argv) {
  std::vector<uint32_t> w;
  for (int i = 2; i < argc; ++i)
    w.push_back(static_cast<uint32_t>(std::stoul(argv[i], nullptr, 16)));
  Harness h;
  auto d = h.decode(w);
  std::printf("%s id=%d size=%u %s\n", d.ok ? "ok" : "fail", d.id, d.size,
              d.ok ? d.dis.c_str() : d.error.c_str());
  return d.ok ? 0 : 1;
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 2) {
    std::fprintf(stderr, "usage: isarec5 record|schedule|decode|probe ...\n");
    return 2;
  }
  const std::string cmd = argv[1];
  if (cmd == "record")
    return cmd_record(argc, argv);
  if (cmd == "schedule")
    return cmd_schedule(argc, argv);
  if (cmd == "decode")
    return cmd_decode(argc, argv);
  if (cmd == "probe") {
    std::printf("%s\n", host_probe_json().c_str());
    return 0;
  }
  std::fprintf(stderr, "unknown command %s\n", cmd.c_str());
  return 2;
}
