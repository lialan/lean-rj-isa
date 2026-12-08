#!/bin/bash
# SPDX-License-Identifier: MIT
# Oracle O2 port validation (plan Phase 0 item 6): run every case in
# oracle/region/validation/cases on the original RegionExecutor (fork commit 9734ccdef79, in its
# existing build) and on the e74d2436 port, and require identical outputs that also equal the
# recorded results. Exit status 1 on any difference.
#
#   scripts/check_region_port.sh [--update]
#
#   RJISA_REGION_BUILD        port build dir (default ~/rjisa-builds/region)
#   RJISA_REGION_ORIG_DRIVER  dir of the driver linked against the original build
#                             (default ~/rjisa-builds/region-orig-driver)
#   RJISA_REGION_ORIG         original worktree (default ~/workspace/rj-region-executor-20261117)
set -euo pipefail
cd "$(dirname "$0")/.."
V=oracle/region/validation
PORT_BUILD=${RJISA_REGION_BUILD:-$HOME/rjisa-builds/region}
ORIG_DRIVER_DIR=${RJISA_REGION_ORIG_DRIVER:-$HOME/rjisa-builds/region-orig-driver}
ORIG=${RJISA_REGION_ORIG:-$HOME/workspace/rj-region-executor-20261117}

echo "== port driver ($PORT_BUILD)"
oracle/region/build.sh "$PORT_BUILD" rj_region_run | tail -1
echo "== original driver ($ORIG_DRIVER_DIR)"
python3 -I "$V/build_orig_driver.py" "$ORIG_DRIVER_DIR" --orig "$ORIG"
echo "== cases"
python3 -I "$V/check.py" --orig "$ORIG_DRIVER_DIR/rj_region_run_orig" \
  --port "$PORT_BUILD/tools/kernel_equiv/rj_region_run" "$@"
