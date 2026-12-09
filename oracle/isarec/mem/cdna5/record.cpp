// SPDX-License-Identifier: MIT
#include "record.h"

#include "json.h"

#include <cstdio>
#include <set>
#include <string>

namespace memrec {

namespace {

std::string q(const std::string &s) { return json_quote(s); }

std::string vreg_hex(const FullState &s, unsigned r) {
  return hex_elems(std::span<const uint32_t>(&s.vgpr[size_t{r} * kLanes], kLanes), 8);
}

Fields frame_fields(const Frame &f) {
  return {{"pc", qh64(f.pc)},
          {"exec", qh64(f.exec)},
          {"vcc", qh64(f.vcc)},
          {"m0", qh32(f.m0)},
          {"status", qh32(f.status)},
          {"mode", qh32(f.mode)},
          {"trapsts", qh32(f.trapsts)},
          {"flat_scratch", qh64(f.flat_scratch)},
          {"vgpr_write_mask", qh64(f.vgpr_write_mask)},
          {"trap_ctrl", qh32(f.trap_ctrl)},
          {"excp_flag_user_extra", qh32(f.excp_flag_user_extra)},
          {"xnack_state_priv", qh32(f.xnack_state_priv)},
          {"xnack_mask", qh32(f.xnack_mask)},
          {"sched_mode", qh32(f.sched_mode)}};
}

std::string arr10(const std::array<uint8_t, 10> &a) {
  std::string o = "[";
  for (size_t i = 0; i < a.size(); ++i)
    o += (i ? "," : "") + std::to_string(a[i]);
  return o + "]";
}

Fields misc_fields(const WaveMisc &w) {
  return {{"run", q(run_state_name(w.run))},
          {"sleep_cycles", jnum(w.sleep_cycles)},
          {"wait", arr10(w.wait)},
          {"wait_target", arr10(w.wait_target)},
          {"in_trap_handler", jbool(w.in_trap_handler)},
          {"trap_id", qh32(w.trap_id)},
          {"trap_saved_status", qh32(w.trap_saved_status)},
          {"trap_saved_exec", qh64(w.trap_saved_exec)},
          {"pending_alu", qh32(w.pending_alu)},
          {"end_reason", q(end_reason_name(w.end_reason))},
          {"self_halted", jbool(w.self_halted)},
          {"setreg_msb_hazard", jbool(w.setreg_msb_hazard)}};
}

/// Changed fields only (post values).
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

std::string slices(const FullState &st, const Locs &L) {
  std::string o = "\"s\":{";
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
  return o + "}";
}

std::string state_json(const FullState &st, const Locs &L) {
  return "{\"frame\":" + object(frame_fields(st.f)) + ",\"misc\":" + object(misc_fields(st.w)) +
         "," + slices(st, L) + "}";
}

/// Every cell whose post value differs from the pre value.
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

std::string effects_json(const Effects &fx, const std::string &load_mismatch) {
  std::string o = "{\"result\":" + q(fx.result_ok ? "ok" : "failed") +
                  ",\"exec_error\":" + q(fx.exec_error) + ",\"detail\":" + q(fx.detail) +
                  ",\"halted\":" + jbool(fx.halted) + ",\"cancelled\":" + jbool(fx.cancelled) +
                  ",\"slot_released\":" + jbool(fx.slot_released) +
                  ",\"trap_entries\":" + jnum(fx.trap_entries) + ",\"sendmsg\":[";
  for (size_t i = 0; i < fx.sendmsg.size(); ++i)
    o += (i ? ",[" : "[") + qh32(fx.sendmsg[i].first) + "," + qh32(fx.sendmsg[i].second) + "]";
  o += "],\"alu_exceptions\":[";
  for (size_t i = 0; i < fx.alu_exceptions.size(); ++i)
    o += (i ? "," : "") + qh32(fx.alu_exceptions[i]);
  o += "],\"isa_diagnostics\":" + jnum(fx.isa_diagnostics) + ",\"step\":" + jbool(fx.step) +
       ",\"load_mismatch\":" + q(load_mismatch) + "}";
  return o;
}

std::string loc_name(const SliceLoc &l) {
  if (l.cls == 'f')
    return "f:" + l.frame;
  return std::string(1, l.cls) + std::to_string(l.index);
}

/// Maximal runs of bytes where @p now differs from @p was: [{"addr": base + offset, "bytes"}].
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

std::string fields_list(const std::vector<Fields> &v) {
  std::string o = "[";
  for (size_t i = 0; i < v.size(); ++i)
    o += (i ? "," : "") + object(v[i]);
  return o + "]";
}

std::string steps_json(const std::vector<StepInfo> &steps) {
  std::string o = "[";
  for (size_t i = 0; i < steps.size(); ++i)
    o += std::string(i ? "," : "") + "{\"ret\":" + jbool(steps[i].ret) +
         ",\"run\":" + q(steps[i].run) + ",\"pc\":" + qh64(steps[i].pc) +
         ",\"wait\":" + arr10(steps[i].wait) + "}";
  return o + "]";
}

std::string access_json(const BackingAccess &a) {
  Fields f{{"op", q(a.op)},
           {"kind", q(a.kind)},
           {"addr", qh64(a.addr)},
           {"size", jnum(a.size)},
           {"outcome", q(a.outcome)},
           {"injected", jbool(a.injected)},
           {"data", qbytes(a.data)},
           {"data2", qbytes(a.data2)},
           {"expected", qh64(a.expected)},
           {"exchanged", jbool(a.exchanged)},
           {"vmcnt", jnum(a.counters[0])},
           {"lgkmcnt", jnum(a.counters[1])}};
  return object(f);
}

/// The memory part of a boundary: request (or its delta against @p base), routed observations,
/// backing accesses, faults, memory-violation offers, steps, counters and final-image runs.
std::string boundary_mem_json(const Case &c, const Boundary &b, const RunResult &r,
                              const Boundary *base) {
  std::string o = "\"request_tag\":" + q(b.request_tag);
  if (!base) {
    o += ",\"request\":" + object(b.request);
  } else {
    Fields d;
    if (b.request_tag != base->request_tag || b.request.size() != base->request.size()) {
      d = b.request;
    } else {
      for (size_t i = 0; i < b.request.size(); ++i)
        if (b.request[i] != base->request[i])
          d.push_back(b.request[i]);
    }
    o += ",\"request_delta\":" + object(d);
  }
  o += ",\"routed\":" + fields_list(b.routed) + ",\"accesses\":[";
  for (size_t i = 0; i < b.accesses.size(); ++i)
    o += (i ? "," : "") + access_json(b.accesses[i]);
  o += "],\"faults\":[";
  for (size_t i = 0; i < b.faults.size(); ++i)
    o += std::string(i ? "," : "") + "{\"addr\":" + qh64(b.faults[i].addr) +
         ",\"kind\":" + q(b.faults[i].kind) + "}";
  o += "],\"memviol\":[";
  for (size_t i = 0; i < b.memviol.size(); ++i)
    o += std::string(i ? "," : "") + "{\"addr\":" + qh64(b.memviol[i].addr) +
         ",\"is_write\":" + jbool(b.memviol[i].is_write) +
         ",\"issue_pc\":" + qh64(b.memviol[i].issue_pc) + "}";
  o += "],\"steps\":" + steps_json(b.steps);
  o += ",\"fetches\":" + jnum(b.fetches) + ",\"translation_faults\":" +
       jnum(b.translation_faults) + ",\"execution_failures\":" + jnum(b.execution_failures) +
       ",\"aperture_violations\":" + jnum(b.aperture_violations) + ",\"pages_touched\":[";
  bool first = true;
  for (const auto &[pg, bytes] : b.pages) {
    o += (first ? "" : ",") + qh64(pg);
    first = false;
  }
  o += "],\"pages\":[";
  // Final bytes of every touched page, as runs differing from the pre-image.
  std::string runs;
  for (const auto &[pg, bytes] : b.pages) {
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
  o += runs + "],\"lds\":";
  const std::vector<uint8_t> &lds0 = r.lds_pre;
  if (b.lds.size() == kLdsBytes && lds0.size() == kLdsBytes)
    o += runs_json(0, std::span<const uint8_t>(b.lds.data(), b.lds.size()),
                   [&lds0](uint64_t a) { return lds0[a]; }, "off");
  else
    o += "[]";
  return o;
}

std::string layout_json() {
  std::string o = "{\"pages\":[";
  const auto runs = page_runs();
  for (size_t i = 0; i < runs.size(); ++i)
    o += std::string(i ? "," : "") + "{\"base\":" + qh64(runs[i].base) +
         ",\"pages\":" + jnum(runs[i].pages) + ",\"perm\":" + q(runs[i].perm) + "}";
  o += "],\"page_bytes\":" + jnum(kPage) + ",\"vmid\":" + jnum(kVmid) +
       ",\"shared_aperture\":[" + qh64(kSharedApertureBase) + "," + qh64(kSharedApertureLimit) +
       "],\"private_aperture\":[" + qh64(kPrivateApertureBase) + "," +
       qh64(kPrivateApertureLimit) + "],\"lds_bytes\":" + jnum(kLdsBytes) + "}";
  return o;
}

std::string mem_json(const Case &c) {
  std::string o = "{\"layout\":" + layout_json() + ",\"lds_window\":{\"base\":" +
                  qh32(c.mem.lds_base) + ",\"size\":" + qh32(c.mem.lds_size) +
                  "},\"scratch_lane_size\":" + jnum(c.mem.scratch_lane_size) +
                  ",\"max_steps\":" + jnum(c.max_steps) + ",\"init\":[";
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
    o += std::string(first ? "" : ",") + "{\"index\":" + jnum(i) + ",\"outcome\":" + q(what) + "}";
    first = false;
  }
  return o + "]}";
}

/// The deferred cluster-multicast witness of a gate case (docs/memory_oracle.md, cdna5).
std::string deferred_json(const Case &c, const RunResult &r, const Locs &L) {
  const GateRun &g = r.gate;
  std::string o = "{\"cluster\":{\"rank\":" + jnum(c.gate.rank) + ",\"size\":" +
                  jnum(c.gate.size) + "},\"tail\":[";
  for (size_t i = 0; i < c.tail.size(); ++i)
    o += (i ? "," : "") + qh32(c.tail[i]);
  o += "],\"targets_calls\":[";
  for (size_t i = 0; i < g.targets_calls.size(); ++i)
    o += std::string(i ? "," : "") + "{\"dispatch_id\":" + jnum(g.targets_calls[i].dispatch_id) +
         ",\"wg_id\":" + jnum(g.targets_calls[i].wg_id) + ",\"mask\":" +
         qh32(g.targets_calls[i].mask) + ",\"returned\":" + jnum(g.targets_calls[i].returned) +
         "}";
  o += "],\"submits\":" + fields_list(g.submits);
  const bool ran = g.at_wait.vgpr.size() == size_t{kVgprBlock} * kLanes && !g.wait_steps.empty();
  auto lds_runs = [](const std::vector<uint8_t> &now, const std::vector<uint8_t> &was) {
    if (now.size() != kLdsBytes || was.size() != kLdsBytes)
      return std::string("[]");
    return runs_json(0, std::span<const uint8_t>(now.data(), now.size()),
                     [&was](uint64_t a) { return was[a]; }, "off");
  };
  o += ",\"wait_steps\":" + steps_json(g.wait_steps);
  if (ran) {
    o += ",\"at_wait\":" + state_json(g.at_wait, L) +
         ",\"at_wait_diff\":" + diff_json(r.issue.post, g.at_wait) +
         ",\"lds_at_wait\":" + lds_runs(g.lds_at_wait, r.lds_pre);
  } else {
    o += ",\"at_wait\":null,\"at_wait_diff\":null,\"lds_at_wait\":[]";
  }
  o += ",\"delivered\":" + jnum(g.delivered) + ",\"bytes_written\":" + jnum(g.bytes_written) +
       ",\"after_steps\":" + steps_json(g.after_steps);
  if (ran) {
    o += ",\"after\":" + state_json(g.after, L) +
         ",\"after_diff\":" + diff_json(g.at_wait, g.after) +
         ",\"lds_after\":" + lds_runs(g.lds_after, g.lds_at_wait);
  } else {
    o += ",\"after\":null,\"after_diff\":null,\"lds_after\":[]";
  }
  return o + "}";
}

} // namespace

std::string record_json(const RecordId &id, const Case &c, const RunResult &r) {
  Locs L;
  for (const DeclOperand &d : c.decl)
    for (const SliceLoc &l : d.locs) {
      if (l.cls == 's' && l.index < kSgprBlock)
        L.s.insert(l.index);
      else if (l.cls == 't' && l.index < 16)
        L.t.insert(l.index);
      else if (l.cls == 'v' && l.index < kVgprBlock)
        L.v.insert(l.index);
    }
  std::string o;
  o.reserve(1 << 16);
  o += "{\"v\":1,\"arch\":\"cdna5\",\"corpus\":" + q(id.corpus) + ",\"class\":" + jnum(id.cls) +
       ",\"mnemonic\":" + q(id.mnemonic) + ",\"family\":" + q(id.family) +
       ",\"index\":" + jnum(id.index) + ",\"seed\":" + qh64(c.seed) +
       ",\"control\":" + q(c.control) + ",\"boundary\":" + q(c.boundary) +
       ",\"mode\":" + jint(c.mode) + ",\"trap_handler\":" + jbool(c.trap_handler) +
       ",\"cfg\":{\"sgprs\":" + jnum(c.cfg.sgprs) + ",\"vgprs\":" + jnum(c.cfg.vgprs) +
       ",\"accum\":" + jnum(c.cfg.accum) + "},\"flags\":" + qh64(r.arith_flags) + ",\"words\":[";
  for (size_t i = 0; i < c.words.size(); ++i)
    o += (i ? "," : "") + qh32(c.words[i]);
  o += "],\"decode\":{\"id\":" + jint(r.dec.id) + ",\"size\":" + jnum(r.dec.size) +
       ",\"dis\":" + q(r.dec.dis) + "},\"decl\":[";
  for (size_t i = 0; i < c.decl.size(); ++i) {
    const DeclOperand &d = c.decl[i];
    o += (i ? ",{" : "{") + std::string("\"name\":") + q(d.name) + ",\"dir\":" + q(d.dir) +
         ",\"kind\":" + q(d.kind) + ",\"locs\":[";
    for (size_t k = 0; k < d.locs.size(); ++k)
      o += (k ? "," : "") + q(loc_name(d.locs[k]));
    o += "],\"value\":" + q(d.value) + "}";
  }
  // The register part is the ALU record of the issue boundary.
  o += "],\"implicit\":[],\"pre\":" + state_json(r.pre, L) +
       ",\"post\":" + state_json(r.issue.post, L) + ",\"diff\":" + diff_json(r.pre, r.issue.post) +
       ",\"effects\":" + effects_json(r.issue.fx, r.issue.load_mismatch);
  o += ",\"mem\":" + mem_json(c);
  o += ",\"callback\":{\"post\":" + state_json(r.cb.post, L) +
       ",\"diff\":" + diff_json(r.pre, r.cb.post) +
       ",\"effects\":" + effects_json(r.cb.fx, r.cb.load_mismatch) + "," +
       boundary_mem_json(c, r.cb, r, nullptr) + "}";
  o += ",\"issue\":{" + boundary_mem_json(c, r.issue, r, &r.cb) + "}";
  if (c.gate.on)
    o += ",\"deferred\":" + deferred_json(c, r, L);
  return o + "}";
}

} // namespace memrec
