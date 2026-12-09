#!/bin/bash
# SPDX-License-Identifier: MIT
# Performance report check, run by scripts/ci.sh: reports/perf.md is the rendering of
# inventory/isa/cdna4/perf.json (tools/perf/perf.py check). No measurement; the measurement is
# scripts/perf_run.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I tools/perf/perf.py check
