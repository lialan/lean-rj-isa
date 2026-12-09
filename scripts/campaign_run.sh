#!/bin/bash
# SPDX-License-Identifier: MIT
# Run rocjitsu's suites in the native, shadow and lean execution backends and regenerate the
# campaign report (plan §4 Phase 5, docs/campaign.md "Running").
#
#   scripts/campaign_run.sh [SUITE...]     default: simd kernels fuzz isadiff hip cts
#
# Needs the builds of scripts/campaign_build.sh. Each suite is planned, run in shadow mode
# (which also selects the gfx950 units of simd, hip and cts), native mode and lean mode, and
# judged; then every unserved path and mismatch gets a reproducer (triage.py all), and
# inventory/isa/cdna4/campaign.json and reports/campaign.md are rebuilt. The exit status is
# report.py gate's: 0 when every "done when" item holds.
#
# Environment: RJISA_CAMPAIGN_OUT (run outputs, default ~/rjisa-builds/campaign-p5),
# RJISA_CAMPAIGN_BUILD, RJISA_CAMPAIGN_CTS (builds), RJISA_CAMPAIGN_JOBS (parallel runs, 16;
# the CLI suites use half: the CLI runs several host threads per process).
set -euo pipefail
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
export RJ=${RJ:-$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}
export RJB=${RJB:-$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}
cd "$ROOT"
J=${RJISA_CAMPAIGN_JOBS:-16}
T=tools/campaign
suites=("$@")
[ ${#suites[@]} -gt 0 ] || suites=(simd kernels fuzz isadiff hip cts)

python3 -I $T/campaign.py identity > /dev/null
for s in "${suites[@]}"; do
  j=$J
  case $s in hip|cts) j=$(( (J + 1) / 2 )) ;; esac
  python3 -I $T/campaign.py --jobs "$j" prepare "$s"
  for m in shadow native lean; do
    start=$(date +%s)
    python3 -I $T/campaign.py --jobs "$j" run "$s" --mode "$m"
    echo "campaign_run: $s $m $(( $(date +%s) - start )) s"
  done
  python3 -I $T/campaign.py verdicts "$s"
done
python3 -I $T/triage.py all
python3 -I $T/report.py build
python3 -I $T/report.py render
python3 -I $T/report.py verify
python3 -I $T/report.py gate
