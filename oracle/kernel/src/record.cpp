// SPDX-License-Identifier: MIT
/// @file record.cpp
/// @brief Canonical JSON of one O3 recording (docs/o3.md, "Recording format"). Keys are written
/// in a fixed order, words as `0x`-prefixed lower-case hex, byte strings as lower-case hex in
/// address order, so two runs of the same launch produce identical files.
#include "kernelrec.h"

#include <algorithm>
#include <sstream>

namespace kernelrec {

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

std::string hex_bytes(const void *data, size_t n) {
  static const char *digits = "0123456789abcdef";
  const auto *p = static_cast<const uint8_t *>(data);
  std::string s;
  s.reserve(n * 2);
  for (size_t i = 0; i < n; ++i) {
    s.push_back(digits[p[i] >> 4]);
    s.push_back(digits[p[i] & 15]);
  }
  return s;
}

std::string quote(const std::string &s) {
  std::string out = "\"";
  for (char c : s) {
    switch (c) {
    case '"':
      out += "\\\"";
      break;
    case '\\':
      out += "\\\\";
      break;
    case '\n':
      out += "\\n";
      break;
    case '\t':
      out += "\\t";
      break;
    default:
      if (static_cast<unsigned char>(c) < 0x20) {
        char buf[8];
        std::snprintf(buf, sizeof buf, "\\u%04x", c);
        out += buf;
      } else {
        out.push_back(c);
      }
    }
  }
  return out + "\"";
}

namespace {

std::string bytes_json(const std::vector<uint8_t> &v) { return quote(hex_bytes(v.data(), v.size())); }

void wave_json(std::ostringstream &o, const WaveRec &w) {
  o << "{\"key\":{\"dispatch\":" << w.dispatch << ",\"wg\":" << w.wg_id
    << ",\"wave\":" << w.wave_in_group << "}"
    << ",\"wg_coord\":[" << w.wg_coord[0] << "," << w.wg_coord[1] << "," << w.wg_coord[2] << "]"
    << ",\"placement\":{\"xcd\":" << w.xcd << ",\"se\":" << w.se << ",\"cu\":" << w.cu
    << ",\"slot\":" << w.slot << ",\"generation\":" << w.generation
    << ",\"sgpr_base\":" << w.sgpr_base << ",\"vgpr_base\":" << w.vgpr_base
    << ",\"lds_base\":" << w.lds_base << ",\"lds_size\":" << w.lds_size
    << ",\"raw_dispatch_id\":" << w.raw_dispatch_id << "}"
    << ",\"seq\":{\"dispatch\":" << w.dispatch_seq << ",\"end\":" << w.end_seq << "}"
    << ",\"end\":" << quote(w.end) << ",\"exec_error\":" << quote(w.exec_error)
    << ",\"traps\":" << w.traps << ",\"insts\":" << w.insts
    << ",\"wf_size\":" << w.wf_size << ",\"num_sgprs\":" << w.num_sgprs
    << ",\"num_vgprs\":" << w.num_vgprs << ",\"accum_base\":" << w.accum_base
    << ",\"pc\":" << quote(hex64(w.pc)) << ",\"exec\":" << quote(hex64(w.exec))
    << ",\"vcc\":" << quote(hex64(w.vcc)) << ",\"flat_scratch\":" << quote(hex64(w.flat_scratch))
    << ",\"m0\":" << quote(hex32(w.m0)) << ",\"status\":" << quote(hex32(w.status))
    << ",\"mode\":" << quote(hex32(w.mode)) << ",\"trapsts\":" << quote(hex32(w.trapsts))
    << ",\"ttmp\":[";
  for (unsigned i = 0; i < 16; ++i)
    o << (i ? "," : "") << quote(hex32(w.ttmp[i]));
  o << "],\"sgpr\":[";
  for (size_t i = 0; i < w.sgpr.size(); ++i)
    o << (i ? "," : "") << quote(hex32(w.sgpr[i]));
  o << "],\"vgpr\":[";
  for (size_t r = 0; r < w.vgpr.size(); ++r)
    o << (r ? "," : "") << quote(hex_bytes(w.vgpr[r].data(), w.vgpr[r].size() * 4));
  o << "]}";
}

} // namespace

std::string recording_json(const Launch &l, const Outcome &out, Observed &obs, bool trace) {
  std::lock_guard<std::mutex> lk(obs.mu);
  std::ostringstream o;
  o << "{\"v\":1,\"schema\":\"lean-rj-isa/o3-recording/v1\",\"fixture\":" << quote(l.fixture)
    << ",\"corpus\":" << quote(l.corpus)
    << ",\n\"launch\":{\"target\":\"gfx950\",\"driver\":" << quote(l.driver)
    << ",\"config\":{\"path\":" << quote(l.config) << ",\"engine_threads\":" << l.engine_threads
    << ",\"partition_by_xcd\":" << (l.partition_by_xcd ? "true" : "false")
    << ",\"dispatch_threads\":" << l.dispatch_threads
    << ",\"load_config_host_threads\":" << quote(l.load_config_host_threads)
    << ",\"cpu_limit\":" << quote(l.cpu_limit) << ",\"cu_arithmetic_flags\":{";
  {
    bool f = true;
    for (const auto &[flags, n] : l.cu_flags) {
      o << (f ? "" : ",") << quote(hex64(flags)) << ":" << n;
      f = false;
    }
  }
  o << "}}"
    << ",\n\"code\":{\"artifact\":" << quote(l.artifact) << ",\"kernel\":" << quote(l.kernel)
    << ",\"load\":" << quote(l.load) << ",\"load_base\":" << quote(hex64(l.load_base))
    << ",\"kernel_object\":" << quote(hex64(l.kernel_object))
    << ",\"kernel_descriptor\":" << bytes_json(l.kernel_descriptor)
    << ",\"device_elf\":" << bytes_json(l.device_elf) << "}"
    << ",\n\"memory\":[";
  for (size_t i = 0; i < l.regions.size(); ++i) {
    const Region &r = l.regions[i];
    o << (i ? ",\n" : "\n") << "{\"name\":" << quote(r.name) << ",\"role\":" << quote(r.role)
      << ",\"addr\":" << quote(hex64(r.addr)) << ",\"bytes\":" << bytes_json(r.init) << "}";
  }
  o << "],\n\"dispatches\":[";
  for (size_t i = 0; i < l.dispatches.size(); ++i) {
    const DispatchRec &d = l.dispatches[i];
    o << (i ? ",\n" : "\n") << "{\"ordinal\":" << d.ordinal << ",\"queue\":" << quote(d.queue)
      << ",\"xcd\":" << d.xcd << ",\"wg_id_offset\":" << d.wg_id_offset
      << ",\"packet\":" << bytes_json(d.packet) << "}";
  }
  o << "],\n\"signal\":";
  if (l.signal_initial >= 0)
    o << "{\"addr\":" << quote(hex64(l.signal_addr)) << ",\"initial\":" << l.signal_initial
      << ",\"kind\":" << l.signal_kind << "}";
  else
    o << "null";
  o << ",\"scratch\":";
  if (l.scratch_size)
    o << "{\"backing\":" << quote(hex64(l.scratch_backing)) << ",\"size\":" << l.scratch_size
      << ",\"compute_tmpring_size\":" << quote(hex32(l.compute_tmpring_size)) << "}";
  else
    o << "null";
  o << ",\"prime\":" << quote(l.prime) << "}";

  uint64_t exec_errors = 0;
  for (const auto &w : obs.waves)
    exec_errors += w.exec_error != "none";
  o << ",\n\"outcome\":{\"engine\":" << quote(out.engine) << ",\"exit_code\":" << out.exit_code
    << ",\"exit_message\":" << quote(out.exit_message)
    << ",\"any_cu_active_after\":" << (out.any_cu_active_after ? "true" : "false")
    << ",\"signal_after\":" << out.signal_after << ",\"waves_dispatched\":" << obs.dispatched
    << ",\"waves_halted\":" << obs.halted << ",\"waves_cancelled\":" << obs.cancelled
    << ",\"waves_resident\":" << obs.resident.size() << ",\"traps\":" << obs.traps
    << ",\"exec_errors\":" << exec_errors << ",\"wgs_per_xcd\":[";
  for (size_t i = 0; i < out.wgs_per_xcd.size(); ++i)
    o << (i ? "," : "") << out.wgs_per_xcd[i];
  o << "]}";

  std::vector<const WaveRec *> waves;
  for (const auto &w : obs.waves)
    waves.push_back(&w);
  std::sort(waves.begin(), waves.end(), [](const WaveRec *a, const WaveRec *b) {
    return std::tie(a->dispatch, a->wg_id, a->wave_in_group, a->end_seq) <
           std::tie(b->dispatch, b->wg_id, b->wave_in_group, b->end_seq);
  });
  o << ",\n\"waves\":[";
  for (size_t i = 0; i < waves.size(); ++i) {
    o << (i ? ",\n" : "\n");
    wave_json(o, *waves[i]);
  }
  o << "],\n\"memory\":[";
  bool first = true;
  for (const Region &r : l.regions) {
    if (!r.observed)
      continue;
    o << (first ? "\n" : ",\n") << "{\"name\":" << quote(r.name)
      << ",\"addr\":" << quote(hex64(r.addr));
    if (r.final == r.init)
      o << ",\"unchanged\":true}";
    else
      o << ",\"bytes\":" << bytes_json(r.final) << "}";
    first = false;
  }
  o << "],\n\"trace\":";
  if (trace) {
    o << "{\"instructions\":" << obs.instructions << ",\"mnemonics\":{";
    bool f = true;
    for (const auto &[m, n] : obs.mnemonics) {
      o << (f ? "" : ",") << quote(m) << ":" << n;
      f = false;
    }
    o << "}}";
  } else {
    o << "null";
  }
  o << "}\n";
  return o.str();
}

} // namespace kernelrec
