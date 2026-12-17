#!/bin/bash
# SPDX-License-Identifier: MIT
# Program-logic checks (run on nod, fast): every theorem docs/logic.md names in its rule and
# example tables is declared under RjIsa/Logic, and RjIsa.lean imports every RjIsa/Logic module
# (so isalint covers them).
set -euo pipefail
cd "$(dirname "$0")/.."

python3 -I - docs/logic.md <<'EOF'
import glob
import re
import sys

doc_path = sys.argv[1]
doc = open(doc_path).read()
errors = []

files = sorted(glob.glob('RjIsa/Logic/**/*.lean', recursive=True))
src = '\n'.join(open(p).read() for p in files)
declared = set(re.findall(r'^(?:@\[[^\]]*\]\s*)?(?:private )?(?:theorem|def) (\S+)', src, re.M))

names = 0
for tag in ('rules', 'examples'):
    m = re.search(rf'<!-- {tag}:begin -->\n(.*?)<!-- {tag}:end -->', doc, re.S)
    if not m:
        errors.append(f'{doc_path}: no {tag} table')
        continue
    rows = [ln for ln in m.group(1).splitlines() if ln.startswith('|')][2:]
    for row in rows:
        cells = [c.strip() for c in row.strip('|').split('|')]
        for name in re.findall(r'`([^`]+)`', cells[1]):
            names += 1
            if name not in declared and name.split('.')[-1] not in declared:
                errors.append(f'{tag} table: {name} is not a theorem under RjIsa/Logic')

imports = set(re.findall(r'^import (RjIsa\.Logic\S*)', open('RjIsa.lean').read(), re.M))
for p in files:
    mod = p[:-len('.lean')].replace('/', '.')
    if mod not in imports:
        errors.append(f'RjIsa.lean does not import {mod}')

for e in errors:
    print(f'error: {e}')
if errors:
    sys.exit(1)
print(f'logic docs: {names} theorem names resolved; {len(files)} modules imported')
EOF

lake env lean RjIsaTest/AsyncMode.lean
lake env lean RjIsaTest/Dependencies.lean
