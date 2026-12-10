// SPDX-License-Identifier: MIT
/// @file main.cpp
/// @brief gfx1250 O2 region recorder CLI: `isarec CASES.jsonl --corpus ID [-o OUT.jsonl]`.
///
/// Reads one case per line (`tools/region/gen.py --arch cdna5` writes them; README.md),
/// runs each on a fresh CU (harness.h) and writes one record per line:
/// the case, then the recorded run. The record is the gfx950 region record with `"arch":"cdna5"`
/// after `"v":1`, the register shapes of the cdna5 O1 memory record (32-lane VGPRs v0..v1023, the
/// frame and misc extensions), the setreg hazard latch and MODE in every step record, and a
/// `cluster` section for a case with a cluster. Exit status 0 when every case ran, 1 on bad input
/// or a harness failure.
#include "harness.h"
#include "json.h"
#include "rec.h"

#include <cstdio>
#include <fstream>
#include <iostream>
#include <set>
#include <span>
#include <sstream>
#include <string>

using namespace regionrec5;

namespace {

// ---- JSON text helpers (hex numbers 0x-prefixed lower case) ----

std::string q(const std::string &s) {
  std::string o = "\"";
  for (unsigned char ch : s) {
    if (ch == '"' || ch == '\\') {
      o += '\\';
      o += static_cast<char>(ch);
    } else if (ch < 0x20 || ch >= 0x7f) {
      char b[8];
      std::snprintf(b, sizeof b, "\\u%04x", ch);
      o += b;
    } else {
      o += static_cast<char>(ch);
    }
  }
  return o + "\"";
}
std::string h32(uint32_t v) {
  char b[16];
  std::snprintf(b, sizeof b, "0x%08x", v);
  return b;
}
std::string h64(uint64_t v) {
  char b[24];
  std::snprintf(b, sizeof b, "0x%016llx", static_cast<unsigned long long>(v));
  return b;
}
std::string qh32(uint32_t v) { return q(h32(v)); }
std::string qh64(uint64_t v) { return q(h64(v)); }
std::string jb(bool b) { return b ? "true" : "false"; }
std::string jn(uint64_t v) { return std::to_string(v); }
std::string qbytes(std::span<const uint8_t> b) {
  static const char *d = "0123456789abcdef";
  std::string o = "\"";
  for (uint8_t x : b) {
    o += d[x >> 4];
    o += d[x & 15];
  }
  return o + "\"";
}
std::string vreg_hex(const FullState &s, unsigned r) {
  std::string o;
  char b[16];
  for (unsigned l = 0; l < kLanes; ++l) {
    std::snprintf(b, sizeof b, "%08x", s.v(r, l));
    o += b;
  }
  return o;
}

std::string object(const Fields &kv) {
  std::string o = "{";
  bool first = true;
  for (const auto &[k, v] : kv) {
    o += (first ? "\"" : ",\"") + k + "\":" + v;
    first = false;
  }
  return o + "}";
}

std::string arr10(const std::array<uint8_t, 10> &a) {
  std::string o = "[";
  for (size_t i = 0; i < a.size(); ++i)
    o += (i ? "," : "") + std::to_string(a[i]);
  return o + "]";
}

Fields frame_fields(const Frame &f) {
  return {{"pc", qh64(f.pc)},           {"exec", qh64(f.exec)},
          {"vcc", qh64(f.vcc)},         {"m0", qh32(f.m0)},
          {"status", qh32(f.status)},   {"mode", qh32(f.mode)},
          {"trapsts", qh32(f.trapsts)}, {"flat_scratch", qh64(f.flat_scratch)},
          {"vgpr_write_mask", qh64(f.vgpr_write_mask)},
          {"trap_ctrl", qh32(f.trap_ctrl)},
          {"excp_flag_user_extra", qh32(f.excp_flag_user_extra)},
          {"xnack_state_priv", qh32(f.xnack_state_priv)},
          {"xnack_mask", qh32(f.xnack_mask)},
          {"sched_mode", qh32(f.sched_mode)}};
}

Fields misc_fields(const WaveMisc &w) {
  return {{"run", q(run_state_name(w.run))},
          {"sleep_cycles", jn(w.sleep_cycles)},
          {"wait", arr10(w.wait)},
          {"wait_target", arr10(w.wait_target)},
          {"in_trap_handler", jb(w.in_trap_handler)},
          {"trap_id", qh32(w.trap_id)},
          {"trap_saved_status", qh32(w.trap_saved_status)},
          {"trap_saved_exec", qh64(w.trap_saved_exec)},
          {"pending_alu", qh32(w.pending_alu)},
          {"end_reason", q(end_reason_name(w.end_reason))},
          {"self_halted", jb(w.self_halted)},
          {"debug_halted", jb(w.debug_halted)},
          {"trap_interrupt_sent", jb(w.trap_interrupt_sent)},
          {"debug_single_step", jb(w.debug_single_step)},
          {"setreg_msb_hazard", jb(w.setreg_msb_hazard)}};
}

std::string changed(const Fields &a, const Fields &b) {
  Fields d;
  for (size_t i = 0; i < a.size(); ++i)
    if (a[i].second != b[i].second)
      d.push_back(b[i]);
  return object(d);
}

struct Locs {
  std::set<unsigned> s, t, v;
};

std::string state_json(const FullState &st, const Locs &L) {
  std::string o = "{\"frame\":" + object(frame_fields(st.f)) +
                  ",\"misc\":" + object(misc_fields(st.w)) + ",\"s\":{";
  bool first = true;
  for (unsigned i : L.s) {
    o += (first ? "\"" : ",\"") + std::to_string(i) + "\":" + qh32(st.sgpr[i]);
    first = false;
  }
  o += "},\"t\":{";
  first = true;
  for (unsigned i : L.t) {
    o += (first ? "\"" : ",\"") + std::to_string(i) + "\":" + qh32(st.ttmp[i]);
    first = false;
  }
  o += "},\"v\":{";
  first = true;
  for (unsigned r : L.v) {
    o += (first ? "\"" : ",\"") + std::to_string(r) + "\":\"" + vreg_hex(st, r) + "\"";
    first = false;
  }
  return o + "}}";
}

std::string diff_json(const FullState &pre, const FullState &post) {
  std::string o = "{\"frame\":" + changed(frame_fields(pre.f), frame_fields(post.f)) +
                  ",\"misc\":" + changed(misc_fields(pre.w), misc_fields(post.w)) + ",\"s\":{";
  bool first = true;
  for (unsigned i = 0; i < kSgprBlock; ++i)
    if (pre.sgpr[i] != post.sgpr[i]) {
      o += (first ? "\"" : ",\"") + std::to_string(i) + "\":" + qh32(post.sgpr[i]);
      first = false;
    }
  o += "},\"t\":{";
  first = true;
  for (unsigned i = 0; i < 16; ++i)
    if (pre.ttmp[i] != post.ttmp[i]) {
      o += (first ? "\"" : ",\"") + std::to_string(i) + "\":" + qh32(post.ttmp[i]);
      first = false;
    }
  o += "},\"v\":{";
  first = true;
  for (unsigned reg = 0; reg < kVgprBlock; ++reg) {
    bool d = false;
    for (unsigned l = 0; l < kLanes && !d; ++l)
      d = pre.v(reg, l) != post.v(reg, l);
    if (d) {
      o += (first ? "\"" : ",\"") + std::to_string(reg) + "\":\"" + vreg_hex(post, reg) + "\"";
      first = false;
    }
  }
  return o + "}}";
}

template <typename Was>
std::string runs_json(uint64_t base, std::span<const uint8_t> now, Was was, const char *key) {
  std::string o = "[";
  bool first = true;
  size_t i = 0;
  while (i < now.size()) {
    if (now[i] == was(base + i)) {
      ++i;
      continue;
    }
    size_t j = i;
    while (j < now.size() && now[j] != was(base + j))
      ++j;
    o += std::string(first ? "{\"" : ",{\"") + key + "\":" +
         (key[0] == 'a' ? qh64(base + i) : qh32(static_cast<uint32_t>(base + i))) +
         ",\"bytes\":" + qbytes(now.subspan(i, j - i)) + "}";
    first = false;
    i = j;
  }
  return o + "]";
}

std::string access_json(const BackingAccess &a) {
  return object({{"op", q(a.op)},
                 {"kind", q(a.kind)},
                 {"addr", qh64(a.addr)},
                 {"size", jn(a.size)},
                 {"outcome", q(a.outcome)},
                 {"injected", jb(a.injected)},
                 {"data", qbytes(a.data)},
                 {"data2", qbytes(a.data2)},
                 {"expected", qh64(a.expected)},
                 {"exchanged", jb(a.exchanged)},
                 {"vmcnt", jn(a.counters[0])},
                 {"lgkmcnt", jn(a.counters[1])}});
}

std::string layout_json() {
  std::string o = "{\"pages\":[";
  const auto runs = page_runs();
  for (size_t i = 0; i < runs.size(); ++i)
    o += std::string(i ? "," : "") + "{\"base\":" + qh64(runs[i].base) +
         ",\"pages\":" + jn(runs[i].pages) + ",\"perm\":" + q(runs[i].perm) + "}";
  o += "],\"page_bytes\":" + jn(kPage) + ",\"vmid\":" + jn(kVmid) + ",\"shared_aperture\":[" +
       qh64(kSharedApertureBase) + "," + qh64(kSharedApertureLimit) +
       "],\"private_aperture\":[" + qh64(kPrivateApertureBase) + "," +
       qh64(kPrivateApertureLimit) + "],\"lds_bytes\":" + jn(kLdsBytes) + "}";
  return o;
}

std::string mem_json(const Case &c) {
  std::string o = "{\"layout\":" + layout_json() + ",\"lds_window\":{\"base\":" +
                  qh32(c.mem.lds_base) + ",\"size\":" + qh32(c.mem.lds_size) +
                  "},\"scratch_lane_size\":" + jn(c.mem.scratch_lane_size) +
                  ",\"max_steps\":" + jn(c.budget) + ",\"init\":[";
  bool first = true;
  for (const auto &[a, bytes] : c.mem.init) {
    o += std::string(first ? "" : ",") + "{\"addr\":" + qh64(a) + ",\"bytes\":" + qbytes(bytes) +
         "}";
    first = false;
  }
  o += "],\"lds_init\":[";
  first = true;
  for (const auto &[a, bytes] : c.mem.lds_init) {
    o += std::string(first ? "" : ",") + "{\"off\":" + qh32(a) + ",\"bytes\":" + qbytes(bytes) +
         "}";
    first = false;
  }
  o += "],\"script\":[";
  first = true;
  for (const auto &[i, what] : c.mem.script) {
    o += std::string(first ? "" : ",") + "{\"index\":" + jn(i) + ",\"outcome\":" + q(what) + "}";
    first = false;
  }
  return o + "]}";
}

std::string words_json(const std::vector<uint32_t> &w) {
  std::string o = "[";
  for (size_t i = 0; i < w.size(); ++i)
    o += (i ? "," : "") + qh32(w[i]);
  return o + "]";
}

std::string record_json(const std::string &corpus, unsigned index, const Case &c,
                        const RunResult &r) {
  Locs L;
  std::string locs = "[";
  for (size_t i = 0; i < c.locs.size(); ++i) {
    const std::string &l = c.locs[i];
    const unsigned n = static_cast<unsigned>(std::stoul(l.substr(1)));
    if (l[0] == 's')
      L.s.insert(n);
    else if (l[0] == 't')
      L.t.insert(n);
    else
      L.v.insert(n);
    locs += (i ? "," : "") + q(l);
  }
  locs += "]";
  const Effects &fx = r.fx;
  std::string o;
  o.reserve(1 << 16);
  o += "{\"v\":1,\"arch\":\"cdna5\",\"corpus\":" + q(corpus) +
       ",\"class\":0,\"mnemonic\":\"region\"" +
       ",\"region\":" + q(c.region) + ",\"index\":" + jn(index) + ",\"seed\":" + qh64(c.seed) +
       ",\"control\":" + q(c.id) + ",\"boundary\":\"region\",\"mode\":" + std::to_string(c.mode) +
       ",\"trap_handler\":" + jb(c.trap_handler) + ",\"cfg\":{\"sgprs\":" + jn(c.sgprs) +
       ",\"vgprs\":" + jn(c.vgprs) + ",\"accum\":" + jn(c.accum) +
       "},\"flags\":" + qh64(r.arith_flags) + ",\"words\":" + words_json(c.words) +
       ",\"handler\":" + words_json(c.handler) + ",\"budget\":" + jn(c.budget) +
       ",\"releases\":[";
  for (size_t i = 0; i < c.releases.size(); ++i)
    o += std::string(i ? "," : "") + "{\"step\":" + jn(c.releases[i].step) +
         ",\"counter\":" + q(c.releases[i].counter) + "}";
  o += "]";
  if (c.cluster.on) {
    o += ",\"cluster\":{\"rank\":" + jn(c.cluster.rank) + ",\"size\":" + jn(c.cluster.size) +
         ",\"deliver\":[";
    for (size_t i = 0; i < c.cluster.deliver.size(); ++i)
      o += (i ? "," : "") + jn(c.cluster.deliver[i]);
    o += "]}";
  }
  o += ",\"decode\":{\"id\":-1,\"size\":0,\"dis\":\"\"},\"decl\":[{\"name\":\"pre\",\"dir\":"
       "\"in\",\"kind\":\"slice\",\"locs\":" +
       locs + ",\"value\":\"\"}]";
  o += ",\"pre\":" + state_json(r.pre, L) + ",\"post\":" + state_json(r.post, L) +
       ",\"diff\":" + diff_json(r.pre, r.post);
  o += ",\"effects\":{\"result\":\"ok\",\"exec_error\":" + q(fx.exec_error) +
       ",\"detail\":" + q(fx.detail) + ",\"halted\":" + jb(fx.halted) +
       ",\"cancelled\":" + jb(fx.cancelled) + ",\"slot_released\":" + jb(fx.slot_released) +
       ",\"trap_entries\":" + jn(fx.trap_entries) + ",\"sendmsg\":[";
  for (size_t i = 0; i < fx.sendmsg.size(); ++i)
    o += (i ? ",[" : "[") + qh32(fx.sendmsg[i].first) + "," + qh32(fx.sendmsg[i].second) + "]";
  o += "],\"alu_exceptions\":[";
  for (size_t i = 0; i < fx.alu_exceptions.size(); ++i)
    o += (i ? "," : "") + qh32(fx.alu_exceptions[i]);
  o += "],\"isa_diagnostics\":" + jn(fx.isa_diagnostics) + ",\"step\":" + jb(fx.step) +
       ",\"load_mismatch\":" + q(r.load_mismatch) + "}";
  o += ",\"mem\":" + mem_json(c);
  o += ",\"outcome\":" + q(r.outcome) + ",\"steps\":[";
  for (size_t i = 0; i < r.steps.size(); ++i)
    o += std::string(i ? "," : "") + "{\"ret\":" + jb(r.steps[i].ret) +
         ",\"run\":" + q(r.steps[i].run) + ",\"pc\":" + qh64(r.steps[i].pc) +
         ",\"wait\":" + arr10(r.steps[i].wait) + ",\"sleep\":" + jn(r.steps[i].sleep) +
         ",\"hazard\":" + jb(r.steps[i].hazard) + ",\"mode\":" + qh32(r.steps[i].mode) + "}";
  o += "],\"executed\":[";
  for (size_t i = 0; i < r.executed.size(); ++i)
    o += std::string(i ? "," : "") + "[" + jn(r.executed[i].step) + "," +
         qh64(r.executed[i].pc) + "," + q(r.executed[i].mnemonic) + "]";
  // No gfx1250 instruction reads the CU cycle counter or the realtime clock through the
  // wave (S_GET_SHADER_CYCLES_U64 reads the engine's global time, 0 on a standalone CU).
  o += "],\"env\":{\"shader_cycles\":[],\"realtime\":[]},\"accesses\":[";
  for (size_t i = 0; i < r.accesses.size(); ++i)
    o += (i ? "," : "") + access_json(r.accesses[i]);
  o += "],\"faults\":[";
  for (size_t i = 0; i < r.faults.size(); ++i)
    o += std::string(i ? "," : "") + "{\"addr\":" + qh64(r.faults[i].addr) +
         ",\"kind\":" + q(r.faults[i].kind) + "}";
  o += "],\"memviol\":[";
  for (size_t i = 0; i < r.memviol.size(); ++i)
    o += std::string(i ? "," : "") + "{\"addr\":" + qh64(r.memviol[i].addr) +
         ",\"is_write\":" + jb(r.memviol[i].is_write) +
         ",\"issue_pc\":" + qh64(r.memviol[i].issue_pc) + "}";
  o += "],\"fetches\":" + jn(r.fetches) + ",\"translation_faults\":" + jn(r.translation_faults) +
       ",\"execution_failures\":" + jn(r.execution_failures) +
       ",\"aperture_violations\":" + jn(r.aperture_violations) + ",\"pages_touched\":[";
  bool first = true;
  for (const auto &[pg, bytes] : r.pages) {
    o += (first ? "" : ",") + qh64(pg);
    first = false;
  }
  o += "],\"pages\":[";
  std::string runs;
  for (const auto &[pg, bytes] : r.pages) {
    std::string rj = runs_json(
        pg, std::span<const uint8_t>(bytes.data(), bytes.size()),
        [&c](uint64_t a) {
          auto it = c.mem.init.upper_bound(a);
          if (it != c.mem.init.begin()) {
            --it;
            if (a - it->first < it->second.size())
              return it->second[a - it->first];
          }
          return mem_background(c.seed, a);
        },
        "addr");
    if (rj.size() > 2)
      runs += (runs.empty() ? "" : ",") + rj.substr(1, rj.size() - 2);
  }
  o += runs + "],\"lds\":" +
       runs_json(0, std::span<const uint8_t>(r.lds.data(), r.lds.size()),
                 [&r](uint64_t a) { return r.lds_pre[a]; }, "off");
  if (c.cluster.on) {
    const Multicast &m = r.multicast;
    o += ",\"multicast\":{\"targets_calls\":[";
    for (size_t i = 0; i < m.targets_calls.size(); ++i)
      o += std::string(i ? "," : "") + "{\"dispatch_id\":" + jn(m.targets_calls[i].dispatch_id) +
           ",\"wg_id\":" + jn(m.targets_calls[i].wg_id) + ",\"mask\":" +
           qh32(m.targets_calls[i].mask) + ",\"returned\":" + jn(m.targets_calls[i].returned) +
           "}";
    o += "],\"submits\":[";
    for (size_t i = 0; i < m.submits.size(); ++i)
      o += (i ? "," : "") + object(m.submits[i]);
    o += "],\"deliveries\":[";
    for (size_t i = 0; i < m.deliveries.size(); ++i)
      o += std::string(i ? "," : "") + "{\"step\":" + jn(m.deliveries[i].step) +
           ",\"delivered\":" + jn(m.deliveries[i].delivered) +
           ",\"bytes_written\":" + jn(m.deliveries[i].bytes_written) + "}";
    o += "],\"held_at_end\":" + jn(m.held_at_end) + "}";
  }
  return o + "}";
}

// ---- case input ----

bool hexbytes(const std::string &s, std::vector<uint8_t> &out) {
  if (s.size() % 2)
    return false;
  out.clear();
  for (size_t i = 0; i < s.size(); i += 2)
    out.push_back(static_cast<uint8_t>(std::stoul(s.substr(i, 2), nullptr, 16)));
  return true;
}

uint64_t u64(const Json &j, uint64_t fallback = 0) {
  auto v = json_u64(j);
  return v ? *v : fallback;
}

std::vector<uint32_t> words_of(const Json &j) {
  std::vector<uint32_t> w;
  for (const Json &x : j.items())
    w.push_back(static_cast<uint32_t>(u64(x)));
  return w;
}

unsigned run_code(const std::string &n) {
  for (unsigned i = 0; i < 10; ++i)
    if (n == run_state_name(i))
      return i;
  return 1;
}

bool parse_case(const Json &j, Case &c, std::string &err) {
  c.id = j["id"].as_string();
  c.region = j["region"].as_string();
  c.seed = u64(j["seed"]);
  c.mode = static_cast<int>(j["mode"].as_int(7));
  c.sgprs = static_cast<unsigned>(u64(j["cfg"]["sgprs"], kSgprCount));
  c.vgprs = static_cast<unsigned>(u64(j["cfg"]["vgprs"], kVgprBlock));
  c.accum = static_cast<unsigned>(u64(j["cfg"]["accum"], 0));
  c.words = words_of(j["words"]);
  c.handler = words_of(j["handler"]);
  c.trap_handler = j["trap_handler"].as_bool(true);
  c.budget = static_cast<unsigned>(u64(j["budget"], 256));
  for (const Json &r : j["releases"].items()) {
    c.releases.push_back({static_cast<unsigned>(u64(r["step"])), r["counter"].as_string()});
    if (!is_counter_name(c.releases.back().counter)) {
      err = "unknown release counter " + c.releases.back().counter;
      return false;
    }
  }
  if (j.has("cluster")) {
    const Json &cl = j["cluster"];
    c.cluster.on = true;
    c.cluster.rank = static_cast<uint32_t>(u64(cl["rank"]));
    c.cluster.size = static_cast<uint32_t>(u64(cl["size"], 1));
    for (const Json &d : cl["deliver"].items())
      c.cluster.deliver.push_back(static_cast<unsigned>(u64(d)));
  }
  FullState &s = c.pre;
  fill_background(s, c.seed);
  const Json &pre = j["pre"];
  const Json &f = pre["frame"];
  if (f.has("pc"))
    s.f.pc = u64(f["pc"]);
  if (f.has("exec"))
    s.f.exec = u64(f["exec"]);
  s.f.vcc = u64(f["vcc"]);
  s.f.m0 = static_cast<uint32_t>(u64(f["m0"]));
  s.f.status = static_cast<uint32_t>(u64(f["status"]));
  s.f.mode = static_cast<uint32_t>(u64(f["mode"]));
  s.f.trapsts = static_cast<uint32_t>(u64(f["trapsts"]));
  s.f.flat_scratch = u64(f["flat_scratch"]);
  if (f.has("vgpr_write_mask"))
    s.f.vgpr_write_mask = u64(f["vgpr_write_mask"]);
  s.f.trap_ctrl = static_cast<uint32_t>(u64(f["trap_ctrl"]));
  s.f.excp_flag_user_extra = static_cast<uint32_t>(u64(f["excp_flag_user_extra"]));
  s.f.xnack_state_priv = static_cast<uint32_t>(u64(f["xnack_state_priv"]));
  s.f.xnack_mask = static_cast<uint32_t>(u64(f["xnack_mask"]));
  s.f.sched_mode = static_cast<uint32_t>(u64(f["sched_mode"]));
  const Json &m = pre["misc"];
  s.w.run = static_cast<uint8_t>(run_code(m.has("run") ? m["run"].as_string() : "running"));
  s.w.sleep_cycles = static_cast<uint32_t>(u64(m["sleep_cycles"]));
  if (m.has("wait")) {
    const auto &a = m["wait"].items();
    for (size_t i = 0; i < a.size() && i < 10; ++i)
      s.w.wait[i] = static_cast<uint8_t>(u64(a[i]));
  }
  s.w.in_trap_handler = m["in_trap_handler"].as_bool(false);
  s.w.setreg_msb_hazard = m["setreg_msb_hazard"].as_bool(false);
  for (const auto &[k, v] : pre["s"].members()) {
    const unsigned i = static_cast<unsigned>(std::stoul(k));
    if (i >= kSgprCount)
      return err = "sgpr " + k, false;
    s.sgpr[i] = static_cast<uint32_t>(u64(v));
    c.locs.push_back("s" + k);
  }
  for (const auto &[k, v] : pre["t"].members()) {
    const unsigned i = static_cast<unsigned>(std::stoul(k));
    if (i >= 16)
      return err = "ttmp " + k, false;
    s.ttmp[i] = static_cast<uint32_t>(u64(v));
    c.locs.push_back("t" + k);
  }
  for (const auto &[k, v] : pre["v"].members()) {
    const unsigned r = static_cast<unsigned>(std::stoul(k));
    if (r >= kVgprBlock)
      return err = "vgpr " + k, false;
    const auto &lanes = v.items();
    if (lanes.size() != kLanes)
      return err = "vgpr " + k + " needs 32 lanes", false;
    for (unsigned l = 0; l < kLanes; ++l)
      s.v(r, l) = static_cast<uint32_t>(u64(lanes[l]));
    c.locs.push_back("v" + k);
  }
  const Json &mem = j["mem"];
  if (mem.has("lds_base"))
    c.mem.lds_base = static_cast<uint32_t>(u64(mem["lds_base"]));
  if (mem.has("lds_size"))
    c.mem.lds_size = static_cast<uint32_t>(u64(mem["lds_size"]));
  if (mem.has("scratch_lane_size"))
    c.mem.scratch_lane_size = static_cast<uint32_t>(u64(mem["scratch_lane_size"]));
  for (const Json &e : mem["init"].items()) {
    std::vector<uint8_t> b;
    if (!hexbytes(e["bytes"].as_string(), b))
      return err = "init bytes", false;
    c.mem.init[u64(e["addr"])] = b;
  }
  for (const Json &e : mem["lds_init"].items()) {
    std::vector<uint8_t> b;
    if (!hexbytes(e["bytes"].as_string(), b))
      return err = "lds_init bytes", false;
    c.mem.lds_init[static_cast<uint32_t>(u64(e["off"]))] = b;
  }
  for (const Json &e : mem["script"].items())
    c.mem.script[static_cast<unsigned>(u64(e["index"]))] = e["outcome"].as_string();
  return true;
}

} // namespace

int main(int argc, char **argv) {
  std::string in, out, corpus = "dev";
  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    if (a == "-o" && i + 1 < argc)
      out = argv[++i];
    else if (a == "--corpus" && i + 1 < argc)
      corpus = argv[++i];
    else
      in = a;
  }
  if (in.empty()) {
    std::cerr << "usage: isarec CASES.jsonl --corpus ID [-o OUT.jsonl]\n";
    return 1;
  }
  std::ifstream is(in);
  if (!is) {
    std::cerr << "cannot read " << in << "\n";
    return 1;
  }
  std::ofstream os;
  if (!out.empty()) {
    os.open(out);
    if (!os) {
      std::cerr << "cannot write " << out << "\n";
      return 1;
    }
  }
  std::ostream &o = out.empty() ? std::cout : os;
  std::string line;
  unsigned index = 0, bad = 0;
  while (std::getline(is, line)) {
    if (line.empty())
      continue;
    std::string err;
    auto j = Json::parse(line, &err);
    Case c;
    if (!j || !parse_case(*j, c, err)) {
      std::cerr << "case " << index << ": " << err << "\n";
      return 1;
    }
    RunResult r = run_case(c);
    if (!r.error.empty()) {
      std::cerr << c.id << ": " << r.error << "\n";
      ++bad;
    } else {
      o << record_json(corpus, index, c, r) << "\n";
    }
    ++index;
  }
  return bad ? 1 : 0;
}
