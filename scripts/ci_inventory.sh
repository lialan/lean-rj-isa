#!/bin/bash
# SPDX-License-Identifier: MIT
# Inventory checks, run by scripts/ci.sh (on nod). Every generator regenerates into a temporary
# directory and must reproduce the committed files byte for byte.
#
#   RJ             emulation/rocjitsu of the pinned rocm-systems checkout
#   AMDISA_PYTHON  python of the amdisa virtual environment (imports amdisa read-only from $RJ)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${AMDISA_PYTHON:=$HOME/venv-amdisa-gen/bin/python3}"
export RJ AMDISA_PYTHON

echo "-- forms.jsonl, arith_join.jsonl, census (tools/inventory/forms.py)"
python3 -I tools/inventory/forms.py --check

echo "-- isa_status.json, status.md (tools/isa_status.py)"
python3 -I tools/isa_status.py --check
