// SPDX-License-Identifier: MIT
/// @file main.cpp
/// @brief kernelrec: record one O3 kernel launch (docs/o3.md).
///
/// Usage: kernelrec --fixture ID [--corpus IDENTITY] --driver per-xcd|fanout|fanout-primed|single|kfd-scratch
///   --artifact PATH [--artifact-label TEXT] --kernel NAME --config PATH [--config-label TEXT]
///   --out FILE [--load segments|sections] [--inputs vector_add|matmul|matmul-guard]
///   [--n N] [--grid G] [--block B] [--total-wgs W] [--engine-threads T] [--partition-by-xcd]
///   [--dispatch-threads D] [--host-threads auto|N] [--acquire none|agent|system]
///   [--release none|agent|system] [--signal V] [--signal-kind K] [--cpu-limit none|baseline]
///   [--trace]
/// Exit status: 0 recorded, 2 the launch could not be set up, 64 bad arguments.
#include "harness.h"

#include <cstdio>
#include <fstream>
#include <string>

using namespace kernelrec;

namespace {

bool parse(int argc, char **argv, Args &a) {
  for (int i = 1; i < argc; ++i) {
    const std::string k = argv[i];
    std::string v;
    const auto next = [&](std::string &dst) {
      if (i + 1 >= argc)
        return false;
      dst = argv[++i];
      return true;
    };
    const auto num = [&](uint32_t &x) {
      if (!next(v))
        return false;
      x = static_cast<uint32_t>(std::stoul(v));
      return true;
    };
    bool ok = true;
    if (k == "--fixture")
      ok = next(a.fixture);
    else if (k == "--corpus")
      ok = next(a.corpus);
    else if (k == "--driver")
      ok = next(a.driver);
    else if (k == "--artifact")
      ok = next(a.artifact);
    else if (k == "--artifact-label")
      ok = next(a.artifact_label);
    else if (k == "--kernel")
      ok = next(a.kernel);
    else if (k == "--config")
      ok = next(a.config);
    else if (k == "--config-label")
      ok = next(a.config_label);
    else if (k == "--out")
      ok = next(a.out);
    else if (k == "--load")
      ok = next(a.load);
    else if (k == "--inputs")
      ok = next(a.inputs);
    else if (k == "--host-threads")
      ok = next(a.host_threads);
    else if (k == "--acquire")
      ok = next(a.acquire);
    else if (k == "--release")
      ok = next(a.release);
    else if (k == "--cpu-limit")
      ok = next(a.cpu_limit);
    else if (k == "--n")
      ok = num(a.n);
    else if (k == "--grid")
      ok = num(a.grid);
    else if (k == "--block")
      ok = num(a.block);
    else if (k == "--total-wgs")
      ok = num(a.total_wgs);
    else if (k == "--engine-threads")
      ok = num(a.engine_threads);
    else if (k == "--dispatch-threads")
      ok = num(a.dispatch_threads);
    else if (k == "--partition-by-xcd")
      a.partition_by_xcd = true;
    else if (k == "--trace")
      a.trace = true;
    else if (k == "--signal-kind") {
      ok = next(v);
      if (ok)
        a.signal_kind = std::stoll(v);
    } else if (k == "--signal") {
      ok = next(v);
      if (ok)
        a.signal = std::stoll(v);
    } else
      ok = false;
    if (!ok) {
      std::fprintf(stderr, "kernelrec: bad argument %s\n", k.c_str());
      return false;
    }
  }
  return !a.fixture.empty() && !a.driver.empty() && !a.artifact.empty() && !a.kernel.empty() &&
         !a.config.empty() && !a.out.empty();
}

} // namespace

int main(int argc, char **argv) {
  Args a;
  if (!parse(argc, argv, a)) {
    std::fprintf(stderr, "usage: kernelrec --fixture ID --driver D --artifact PATH --kernel NAME "
                         "--config PATH --out FILE [options] (see main.cpp)\n");
    return 64;
  }
  Launch l;
  Outcome out;
  Observed obs;
  if (int rc = run_launch(a, l, out, obs))
    return rc;
  const std::string text = recording_json(l, out, obs, a.trace);
  std::ofstream f(a.out, std::ios::binary);
  f << text;
  return f.good() ? 0 : 2;
}
