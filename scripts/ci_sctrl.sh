#!/bin/bash
# SPDX-License-Identifier: MIT
# U-SCTRL checks, run by scripts/ci.sh (on nod). Fast: no recorder, no rocjitsu launch.
#   1. the generated SCTRL forms (RjIsa/Exec/Gen/Cdna4/Sctrl.lean) equal a fresh
#      tools/exec_gen/sctrl.py run;
#   2. isatest_o1 replays the committed SOP*, SMEM and DS fixture shards: every SCTRL record
#      passes (no failure, gap or not-started record; the family has no decided gap), and every
#      class with a U-SCTRL budget (tools/isarec/budgets/sctrl.json) passes at the callback
#      boundary in each semantics mode 0, 1, 2, 3, 7 and at the issue boundary.
# The full-corpus run (not here) replays every shard of oracle/isarec/records with the manifest
# inventory/isa/cdna4/o1_manifest.json; the same per-class check applies to its --results.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
fix=oracle/isarec/fixtures

step "generated SCTRL forms: regenerate and compare"
python3 -I tools/exec_gen/sctrl.py --check

step "O1 replay of the SCTRL fixture shards (isatest_o1)"
lake build isatest_o1
for f in "$fix"/SOP*-*.jsonl.gz "$fix"/SMEM-*.jsonl.gz "$fix"/DS-*.jsonl.gz; do
  [ -e "$f" ] || continue
  gzip -dc "$f" > "$tmp/$(basename "$f" .gz)"
done
.lake/build/bin/isatest_o1 --partial --manifest $fix/manifest.json \
  --comparator oracle/isarec/comparator.json --results "$tmp/results.json" "$tmp"/*.jsonl \
  > "$tmp/o1.log" || { cat "$tmp/o1.log"; exit 1; }
grep -E '^isatest_o1:' "$tmp/o1.log"

step "per-class SCTRL verdicts"
python3 -I - "$tmp/results.json" <<'EOF'
import collections
import json
import sys

fam = json.load(open('inventory/isa/cdna4/families.json'))['classes']
sctrl = {int(k) for k, v in fam.items() if v == 'SCTRL'}
budgets = {int(k) for k in json.load(open('tools/isarec/budgets/sctrl.json'))}
forms = json.load(open(sys.argv[1]))['forms']
seen = collections.defaultdict(collections.Counter)
errors = []
for key, verdicts in forms.items():
    cls, boundary, mode = key.split()
    cls = int(cls)
    if cls not in sctrl:
        continue
    for verdict, n in verdicts.items():
        if verdict != 'pass':
            errors.append(f'class {cls} {boundary} {mode}: {n} {verdict}')
    seen[cls][f'{boundary} {mode}'] += verdicts.get('pass', 0)
for cls in sorted(budgets):
    want = [f'callback m{m}' for m in (0, 1, 2, 3, 7)]
    for w in want:
        if not seen[cls][w]:
            errors.append(f'class {cls}: no passing {w} record')
    if not any(n for k, n in seen[cls].items() if k.startswith('issue')):
        errors.append(f'class {cls}: no passing issue record')
for e in errors:
    print(f'error: {e}')
if errors:
    sys.exit(1)
records = sum(sum(c.values()) for c in seen.values())
print(f'SCTRL: {records} records pass over {len(seen)} classes; '
      f'{len(budgets)} budgeted classes pass at both boundaries')
EOF

echo "PASSED: sctrl"
