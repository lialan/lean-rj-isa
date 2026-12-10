// SPDX-License-Identifier: MIT
#include "record.h"

#include <cstdio>
#include <set>
#include <string>
#include <vector>

namespace isarec5 {

std::string json_quote(const std::string &s) {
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
std::string hex32(uint32_t v) {
  char b[16];
  std::snprintf(b, sizeof b, "0x%08x", v);
  return b;
}
std::string hex64(uint64_t v) {
  char b[24];
  std::snprintf(b, sizeof b, "0x%016llx", static_cast<unsigned long long>(v));
  return b;
}

namespace {

using KV = std::vector<std::pair<const char *, std::string>>;

std::string q(const std::string &s) { return json_quote(s); }
std::string qh32(uint32_t v) { return q(hex32(v)); }
std::string qh64(uint64_t v) { return q(hex64(v)); }
const char *tf(bool b) { return b ? "true" : "false"; }

/// One VGPR as 32 lanes of 8 hex digits, lane 0 first.
std::string vreg_hex(const FullState &s, unsigned r) {
  std::string o;
  o.reserve(kLanes * 8);
  char b[12];
  for (unsigned l = 0; l < kLanes; ++l) {
    std::snprintf(b, sizeof b, "%08x", s.v(r, l));
    o += b;
  }
  return o;
}

/// Frame fields in record order: the cdna4 keys, then the gfx12/gfx1250 wave registers.
KV frame_fields(const Frame &f) {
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

KV misc_fields(const WaveMisc &w) {
  return {{"run", q(run_state_name(w.run))},
          {"sleep_cycles", std::to_string(w.sleep_cycles)},
          {"wait", arr10(w.wait)},
          {"wait_target", arr10(w.wait_target)},
          {"in_trap_handler", tf(w.in_trap_handler)},
          {"trap_id", qh32(w.trap_id)},
          {"trap_saved_status", qh32(w.trap_saved_status)},
          {"trap_saved_exec", qh64(w.trap_saved_exec)},
          {"pending_alu", qh32(w.pending_alu)},
          {"end_reason", q(end_reason_name(w.end_reason))},
          {"self_halted", tf(w.self_halted)},
          {"debug_halted", tf(w.debug_halted)},
          {"trap_interrupt_sent", tf(w.trap_interrupt_sent)},
          {"debug_single_step", tf(w.debug_single_step)},
          {"setreg_msb_hazard", tf(w.setreg_msb_hazard)}};
}

std::string object(const KV &kv) {
  std::string o = "{";
  bool first = true;
  for (const auto &[k, v] : kv) {
    o += (first ? "\"" : ",\"") + std::string(k) + "\":" + v;
    first = false;
  }
  return o + "}";
}

/// Changed fields only (post values).
std::string changed(const KV &a, const KV &b) {
  KV d;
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

std::string loc_name(const SliceLoc &l) {
  if (l.cls == 'f')
    return "f:" + l.frame;
  return std::string(1, l.cls) + std::to_string(l.index);
}

std::string decode_json(const Decoded &d) {
  return "{\"id\":" + std::to_string(d.id) + ",\"size\":" + std::to_string(d.size) +
         ",\"dis\":" + q(d.ok ? d.dis : "") + "}";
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
  o.reserve(8192);
  o += "{\"v\":1,\"arch\":\"cdna5\",\"corpus\":" + q(id.corpus) +
       ",\"class\":" + std::to_string(id.cls) + ",\"mnemonic\":" + q(id.mnemonic) +
       ",\"family\":" + q(id.family) + ",\"index\":" + std::to_string(id.index) +
       ",\"seed\":" + qh64(c.seed) + ",\"control\":" + q(c.control) +
       ",\"boundary\":" + q(c.boundary) + ",\"mode\":" + std::to_string(c.mode) +
       ",\"trap_handler\":" + tf(c.trap_handler) + ",\"cfg\":{\"sgprs\":" +
       std::to_string(c.cfg.sgprs) + ",\"vgprs\":" + std::to_string(c.cfg.vgprs) +
       ",\"accum\":" + std::to_string(c.cfg.accum) + "},\"flags\":" + qh64(r.arith_flags) +
       ",\"words\":[";
  for (size_t i = 0; i < c.words.size(); ++i)
    o += (i ? "," : "") + qh32(c.words[i]);
  o += "],\"decode\":" + decode_json(r.dec) + ",\"decl\":[";
  for (size_t i = 0; i < c.decl.size(); ++i) {
    const DeclOperand &d = c.decl[i];
    o += (i ? ",{" : "{") + std::string("\"name\":") + q(d.name) + ",\"dir\":" + q(d.dir) +
         ",\"kind\":" + q(d.kind) + ",\"locs\":[";
    for (size_t k = 0; k < d.locs.size(); ++k)
      o += (k ? "," : "") + q(loc_name(d.locs[k]));
    o += "],\"value\":" + q(d.value) + "}";
  }
  o += "],\"implicit\":[";
  for (size_t i = 0; i < c.implicit.size(); ++i)
    o += (i ? "," : "") + q(c.implicit[i]);
  o += "],\"pre\":" + state_json(r.pre, L) + ",\"post\":" + state_json(r.post, L);
  // Independent full-state diff: every cell whose post value differs from the pre value.
  o += ",\"diff\":{\"frame\":" + changed(frame_fields(r.pre.f), frame_fields(r.post.f)) +
       ",\"misc\":" + changed(misc_fields(r.pre.w), misc_fields(r.post.w)) + ",\"s\":{";
  bool first = true;
  for (unsigned i = 0; i < kSgprBlock; ++i)
    if (r.pre.sgpr[i] != r.post.sgpr[i]) {
      o += (first ? "\"" : ",\"") + std::to_string(i) + "\":" + qh32(r.post.sgpr[i]);
      first = false;
    }
  o += "},\"t\":{";
  first = true;
  for (unsigned i = 0; i < 16; ++i)
    if (r.pre.ttmp[i] != r.post.ttmp[i]) {
      o += (first ? "\"" : ",\"") + std::to_string(i) + "\":" + qh32(r.post.ttmp[i]);
      first = false;
    }
  o += "},\"v\":{";
  first = true;
  for (unsigned reg = 0; reg < kVgprBlock; ++reg) {
    bool d = false;
    for (unsigned l = 0; l < kLanes && !d; ++l)
      d = r.pre.v(reg, l) != r.post.v(reg, l);
    if (d) {
      o += (first ? "\"" : ",\"") + std::to_string(reg) + "\":\"" + vreg_hex(r.post, reg) + "\"";
      first = false;
    }
  }
  const Effects &fx = r.fx;
  o += "}},\"effects\":{\"result\":" + q(fx.result_ok ? "ok" : "failed") +
       ",\"exec_error\":" + q(fx.exec_error) + ",\"detail\":" + q(fx.detail) +
       ",\"halted\":" + tf(fx.halted) + ",\"cancelled\":" + tf(fx.cancelled) +
       ",\"slot_released\":" + tf(fx.slot_released) +
       ",\"trap_entries\":" + std::to_string(fx.trap_entries) + ",\"sendmsg\":[";
  for (size_t i = 0; i < fx.sendmsg.size(); ++i)
    o += (i ? ",[" : "[") + qh32(fx.sendmsg[i].first) + "," + qh32(fx.sendmsg[i].second) + "]";
  o += "],\"alu_exceptions\":[";
  for (size_t i = 0; i < fx.alu_exceptions.size(); ++i)
    o += (i ? "," : "") + qh32(fx.alu_exceptions[i]);
  o += "],\"isa_diagnostics\":" + std::to_string(fx.isa_diagnostics) +
       ",\"step\":" + tf(fx.step) + ",\"load_mismatch\":" + q(r.load_mismatch) +
       "},\"env\":{\"shader_cycles\":" + qh64(r.shader_cycles) +
       ",\"realtime\":" + qh64(r.realtime) + "}";
  if (c.boundary == "sequence") {
    o += ",\"sequence\":{\"decode\":[";
    for (size_t i = 0; i < r.seq_decode.size(); ++i)
      o += (i ? "," : "") + decode_json(r.seq_decode[i]);
    o += "],\"steps\":[";
    for (size_t i = 0; i < r.steps.size(); ++i) {
      const StepSummary &s = r.steps[i];
      o += (i ? ",{" : "{") + std::string("\"step\":") + tf(s.ret) + ",\"run\":" + q(s.run) +
           ",\"pc\":" + qh64(s.pc) + ",\"exec\":" + qh64(s.exec) + ",\"vcc\":" + qh64(s.vcc) +
           ",\"mode\":" + qh32(s.mode) + ",\"setreg_msb_hazard\":" + tf(s.setreg_msb_hazard);
      // The step's UB reports, only when there are some (a step without keeps its old form).
      if (s.isa_diagnostics)
        o += ",\"isa_diagnostics\":" + std::to_string(s.isa_diagnostics);
      o += "}";
    }
    o += "]}";
  }
  return o + "}";
}

} // namespace isarec5
