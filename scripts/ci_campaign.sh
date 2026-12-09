#!/bin/bash
# SPDX-License-Identifier: MIT
# Campaign checks, run by scripts/ci.sh (on nod); minutes. scripts/campaign_run.sh is the full
# campaign (docs/campaign.md).
#   1. inventory/isa/cdna4/campaign.json keeps its invariants (callbacks partition per suite,
#      mode and class; the "done when" items follow from the counts), reports/campaign.md is its
#      rendering, and the rj_isa_diff fixture snapshot matches its worktree when that exists;
#   2. with the campaign build (scripts/campaign_build.sh; RJISA_CAMPAIGN_BUILD, default
#      ~/rjisa-builds/ffi-p5-campaign), a subset in a scratch directory in the three modes:
#      eight gfx950 simd_correctness cases, one fuzz seed corpus (128 inputs), every rj_isa_diff
#      fixture case and two HIP tests under the rocjitsu CLI. Every run must pass, shadow mode must
#      compare without a mismatch, and every unserved path must be one campaign.json lists with
#      the same classification (report.py ci). Without the build the subset is skipped with a
#      notice (RJISA_CAMPAIGN_CI=require makes that a failure).
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
export RJ=${RJ:-$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}
export RJB=${RJB:-$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}
T=tools/campaign
step() { echo "-- $*"; }

step "campaign.json invariants and reports/campaign.md"
python3 -I $T/report.py verify
python3 -I $T/report.py render --check

wt=$HOME/workspace/rj-incremental-isa-diff-20261115
if [ -d "$wt" ]; then
  step "rj_isa_diff fixture snapshot"
  python3 -I $T/isadiff_fixtures.py --check --worktree "$wt"
fi

B=${RJISA_CAMPAIGN_BUILD:-$HOME/rjisa-builds/ffi-p5-campaign}
if [ ! -x "$B/tests/rocjitsu_tests" ] || [ ! -x "$B/tools/rocjitsu/rocjitsu" ]; then
  echo "SKIP the dynamic subset: no campaign build at $B (scripts/campaign_build.sh)"
  [ "${RJISA_CAMPAIGN_CI:-}" != require ] || exit 1
  exit 0
fi
step "lake build RjIsaFfi:shared"
lake build RjIsaFfi:shared
out=$(mktemp -d "${TMPDIR:-/tmp}/ci_campaign.XXXXXX")
trap 'rm -rf "$out"' EXIT
C=(python3 -I $T/campaign.py --out "$out" --build "$B" --jobs 8)
simd=(Cdna4CvtScaleTest.PackingWithUnitScaleMatchesRegisterScale
      Cdna4MatrixControlTest.DenseF32AndBf16ClampFiniteOverflowOnly
      Cdna4MatrixControlTest.SparseMetadataSelectsUpperHalfOnlyWithZeroCbsz
      Vop3pFmaMixSimdCorrectness.HalfResultsHonorEveryRoundingMode
      SimdCoverage.DecodedTargetPathsMatchScalar
      SmfmacSimdExact.Cdna4NaNSourcePriority
      Vop1SimdCorrectness.FullExecMask
      VopcCmpClassSimdCorrectness.FullExecMask)
hip=(HipVectorAddTest.CorrectResult BfeRegressionTest.ThreadIdxY)
only() { local a=(); for u in "$@"; do a+=(--only "$u"); done; echo "${a[@]}"; }

step "subset: simd ${#simd[@]} cases, fuzz base 0, isadiff, hip ${#hip[@]} tests"
"${C[@]}" identity > /dev/null
RJISA_CAMPAIGN_FUZZ_BASES=0 "${C[@]}" prepare simd fuzz isadiff hip > /dev/null
for m in shadow native lean; do
  # simd and hip select their native and lean units from the shadow runs.
  "${C[@]}" run simd --mode $m $(only "${simd[@]}") | grep -v '/'
  "${C[@]}" run hip --mode $m $(only "${hip[@]}") | grep -v '/'
  "${C[@]}" run fuzz --mode $m | grep -v '/'
  "${C[@]}" run isadiff --mode $m | grep -v '/'
done
"${C[@]}" verdicts simd fuzz isadiff hip > /dev/null
python3 -I $T/report.py build --out "$out" --json "$out/campaign.json" > /dev/null
python3 -I $T/report.py ci "$out/campaign.json"
