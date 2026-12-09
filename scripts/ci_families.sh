#!/bin/bash
# SPDX-License-Identifier: MIT
# The class-to-unit assignment (tools/inventory/families.py) matches forms.jsonl. The Lean guards in
# RjIsa/Exec/Table.lean check that each family table covers only its assigned classes.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I tools/inventory/families.py --check
