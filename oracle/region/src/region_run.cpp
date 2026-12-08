// Copyright (c) 2026 Advanced Micro Devices, Inc.
// SPDX-License-Identifier: MIT

/// @file region_run.cpp
/// @brief rj_region_run: run one region case on the RegionExecutor and write the outcome and
/// the resulting MachineState as JSON.
///
/// @details lean-rj-isa oracle O2 driver. It uses only the RegionExecutor API of fork commit
/// 9734ccdef79, so the same source builds against that commit and against the e74d2436 port.
///
///   rj_region_run CASE.json [-o OUT.json] [--trace]
///
/// CASE.json:
///   target        parse_target() syntax ("gfx950", "gfx1100:w64"); default "gfx950"
///   vgpr_count    VGPRs (then AGPRs from 256) the wave allocates, loads and captures
///   budget        instruction budget of run(); default 64
///   loop_scale, nan_choice, nan_seed, memory_dead_at_exit: the executor's setters (optional)
///   region        [{"pc", "words", "text"}...]; "text" defaults to the decoder's disassembly
///   pc, words     instead of "region": consecutive instructions from pc, split by the decoder
///   state         MachineState JSON (MachineState::from_json); absent locations are 0 and
///                 absent frame fields take the executor's post-dispatch (baseline) values
/// Exit status: 0 when the case ran (whatever its RunStatus), 1 on bad input or an executor
/// that cannot be created, 2 on usage errors.
#include "json.h"
#include "location.h"
#include "machine_state.h"
#include "region.h"
#include "region_executor.h"
#include "target.h"

#include "rocjitsu/isa/decoder.h"
#include "rocjitsu/isa/instruction.h"
#include "util/diagnostic.h"

#include <cstdio>
#include <iostream>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace {

using namespace rocjitsu;
using namespace rocjitsu::kernel_equiv;

int error(const std::string &message) {
  std::cerr << "rj_region_run: " << message << "\n";
  return 1;
}

std::optional<std::vector<uint32_t>> words_of(const Json &j) {
  std::vector<uint32_t> out;
  for (const Json &w : j.items()) {
    auto v = json_u64(w);
    if (!v || *v > 0xffffffffu)
      return std::nullopt;
    out.push_back(static_cast<uint32_t>(*v));
  }
  return out;
}

/// The region of @p c: its "region" list, or "pc" and "words" split by the decoder.
std::optional<std::vector<RegionInst>> region_of(const Json &c, Decoder &decoder,
                                                 std::string &why) {
  std::vector<RegionInst> region;
  if (c["region"].kind() == Json::Kind::Array) {
    for (const Json &i : c["region"].items()) {
      RegionInst inst;
      auto pc = json_u64(i["pc"]);
      auto words = words_of(i["words"]);
      if (!pc || !words || words->empty()) {
        why = "region entries need a pc and a non-empty words list";
        return std::nullopt;
      }
      inst.pc = *pc;
      inst.words = *words;
      if (i["text"].is_string()) {
        inst.text = i["text"].as_string();
      } else {
        util::StringDiagnostic diag;
        auto decoded = decoder.decode_window(inst.words, inst.pc, diag.emitter());
        inst.text = decoded.failed() ? std::string() : decoded.value()->disassemble();
      }
      region.push_back(std::move(inst));
    }
    return region;
  }
  auto pc = json_u64(c["pc"]);
  auto words = words_of(c["words"]);
  if (!pc || !words) {
    why = "the case needs \"region\", or \"pc\" and \"words\"";
    return std::nullopt;
  }
  for (size_t offset = 0; offset < words->size();) {
    util::StringDiagnostic diag;
    auto decoded = decoder.decode_window(std::span<const uint32_t>(*words).subspan(offset),
                                         *pc + offset * 4, diag.emitter());
    if (decoded.failed()) {
      why = "decode failed at word " + std::to_string(offset) + ": " + diag.message();
      return std::nullopt;
    }
    const size_t count = static_cast<size_t>(decoded.value()->size()) / 4;
    RegionInst inst;
    inst.pc = *pc + offset * 4;
    inst.words.assign(words->begin() + static_cast<std::ptrdiff_t>(offset),
                      words->begin() + static_cast<std::ptrdiff_t>(offset + count));
    inst.text = decoded.value()->disassemble();
    region.push_back(std::move(inst));
    offset += count;
  }
  return region;
}

/// @p state with every location (absent ones 0) and every frame field (absent ones from
/// @p baseline) present; nullopt on an unknown name.
std::optional<Json> complete_state(const Json &state, const Frame &baseline, std::string &why) {
  Json out = state;
  Json locs = Json::object();
  for (const auto &[name, value] : state["locations"].members())
    if (!parse_loc(name)) {
      why = "unknown location " + name;
      return std::nullopt;
    }
  for (unsigned l = 0; l < kNumLocs; ++l) {
    const std::string name = loc_name(l);
    locs.set(name, state["locations"].has(name) ? state["locations"][name] : Json("0x0"));
  }
  out.set("locations", std::move(locs));
  MachineState base;
  base.frame = baseline;
  const Json base_json = base.to_json();
  Json frame = base_json["frame"];
  for (const auto &[name, value] : state["frame"].members()) {
    if (!frame.has(name)) {
      why = "unknown frame field " + name;
      return std::nullopt;
    }
    frame.set(name, value);
  }
  out.set("frame", std::move(frame));
  return out;
}

} // namespace

int main(int argc, char **argv) {
  std::string case_path, out_path;
  bool trace = false;
  for (int i = 1; i < argc; ++i) {
    const std::string_view a = argv[i];
    if (a == "-o" && i + 1 < argc)
      out_path = argv[++i];
    else if (a == "--trace")
      trace = true;
    else if (!a.starts_with("-") && case_path.empty())
      case_path = a;
    else {
      std::cerr << "usage: rj_region_run CASE.json [-o OUT.json] [--trace]\n";
      return 2;
    }
  }
  if (case_path.empty()) {
    std::cerr << "usage: rj_region_run CASE.json [-o OUT.json] [--trace]\n";
    return 2;
  }
  auto text = read_text_file(case_path);
  if (!text)
    return error("cannot read " + case_path);
  std::string why;
  auto c = Json::parse(*text, &why);
  if (!c)
    return error(case_path + ": " + why);

  const std::string target_name =
      (*c)["target"].is_string() ? (*c)["target"].as_string() : std::string("gfx950");
  auto target = parse_target(target_name);
  if (!target)
    return error("unsupported target " + target_name + " (supported: " + supported_targets() +
                 ")");
  auto decoder = make_decoder(*target);
  if (!decoder)
    return error("no decoder for " + target->name);
  auto region = region_of(*c, *decoder, why);
  if (!region)
    return error(why);
  const auto vgpr_count = static_cast<unsigned>((*c)["vgpr_count"].as_uint());
  const size_t budget = static_cast<size_t>((*c)["budget"].as_uint(64));

  util::StringDiagnostic diag;
  auto created = RegionExecutor::create(*region, "rj_region_run", *target, vgpr_count,
                                        diag.emitter());
  if (created.failed())
    return error("cannot create the executor: " + diag.message());
  RegionExecutor &executor = *created.value();
  if ((*c).has("loop_scale"))
    executor.set_loop_scale(static_cast<size_t>((*c)["loop_scale"].as_uint()));
  if ((*c).has("nan_choice"))
    executor.set_nan_choice(static_cast<unsigned>((*c)["nan_choice"].as_uint()),
                            json_u64((*c)["nan_seed"]).value_or(0));
  if ((*c)["memory_dead_at_exit"].is_string())
    executor.set_memory_dead_at_exit((*c)["memory_dead_at_exit"].as_string());

  auto state_json = complete_state((*c)["state"], executor.baseline_frame(), why);
  if (!state_json)
    return error(why);
  auto state = MachineState::from_json(*state_json, why);
  if (!state)
    return error("bad state: " + why);

  executor.load(*state);
  std::vector<TraceStep> steps;
  const RunOutcome outcome = executor.run(budget, trace ? &steps : nullptr);
  const MachineState after = executor.capture();

  Json out = Json::object();
  out.set("target", target->label());
  Json disasm = Json::array();
  for (const RegionInst &inst : *region) {
    Json d = Json::array();
    d.push(hex64(inst.pc));
    d.push(inst.text);
    disasm.push(std::move(d));
  }
  out.set("region", std::move(disasm));
  Json o = Json::object();
  o.set("status", run_status_name(outcome.status));
  o.set("executed", static_cast<uint64_t>(outcome.executed));
  o.set("exit_pc", hex64(outcome.exit_pc));
  o.set("failed_index", static_cast<uint64_t>(outcome.failed_index));
  o.set("detail", outcome.detail);
  out.set("outcome", std::move(o));
  if (trace) {
    Json t = Json::array();
    for (const TraceStep &s : steps) {
      Json e = Json::object();
      e.set("index", static_cast<uint64_t>(s.index));
      e.set("pc", hex64(s.pc));
      e.set("text", s.text);
      e.set("changed", format_locs(s.changed));
      e.set("vchanged", format_vgprs(s.vchanged));
      Json f = Json::array();
      for (const std::string &name : s.frame_changed)
        f.push(name);
      e.set("frame_changed", std::move(f));
      t.push(std::move(e));
    }
    out.set("trace", std::move(t));
  }
  out.set("state", after.to_json());
  const std::string dumped = out.dump() + "\n";
  if (out_path.empty()) {
    std::cout << dumped;
    return 0;
  }
  if (!write_text_file(out_path, dumped))
    return error("cannot write " + out_path);
  return 0;
}
