#!/bin/bash
# SPDX-License-Identifier: MIT
# Operand-layer checks (run on nod, fast): docs/operands.md's selector table covers 0-511 exactly
# once, its accessor table lists every wavefront/RegisterAccess accessor the cdna4 ExecSpec
# records use, and every Lean name the two tables cite is defined.
set -euo pipefail
cd "$(dirname "$0")/.."

python3 -I - docs/operands.md inventory/isa/cdna4/execspec.jsonl <<'EOF'
import glob
import json
import re
import sys

doc_path, spec_path = sys.argv[1], sys.argv[2]
doc = open(doc_path).read()
errors = []


def section(tag):
    m = re.search(rf'<!-- {tag}:begin -->\n(.*?)<!-- {tag}:end -->', doc, re.S)
    if not m:
        sys.exit(f'{doc_path}: no {tag} table')
    rows = [ln for ln in m.group(1).splitlines() if ln.startswith('|')]
    return [[c.strip() for c in ln.strip('|').split('|')] for ln in rows[2:]]


# Selector table: the first column partitions 0-511.
covered = []
sel_rows = section('selectors')
for row in sel_rows:
    m = re.fullmatch(r'(\d+)(?:-(\d+))?', row[0])
    if not m:
        errors.append(f'selector row {row[0]!r} is not a range')
        continue
    a = int(m.group(1))
    b = int(m.group(2) or a)
    covered.extend(range(a, b + 1))
missing = sorted(set(range(512)) - set(covered))
dups = sorted({x for x in covered if covered.count(x) > 1})
if missing:
    errors.append(f'selectors not covered: {missing}')
if dups:
    errors.append(f'selectors covered twice: {dups}')
if covered != sorted(covered):
    errors.append('selector rows are not in order')

# Accessor table: every accessor of the records has a row.
acc_rows = section('accessors')
listed = {row[0].strip('`') for row in acc_rows}
pats = [(re.compile(r'\bwf\.cu\(\)\.(\w+)'), 'wf.cu().'),
        (re.compile(r'\bwf\.(\w+)'), 'wf.'),
        (re.compile(r'\bregisters\.(\w+)'), 'registers.')]


def strings(x):
    if isinstance(x, dict):
        for v in x.values():
            yield from strings(v)
    elif isinstance(x, list):
        for v in x:
            yield from strings(v)
    elif isinstance(x, str):
        yield x


used = set()
for line in open(spec_path):
    rec = json.loads(line)
    for s in strings([rec.get('parts', []), rec.get('helpers', [])]):
        for pat, pre in pats:
            used.update(pre + a for a in pat.findall(s))
for a in sorted(used - listed):
    errors.append(f'accessor {a} has no row in the accessor table')
for a in sorted(listed - used):
    errors.append(f'accessor row {a} is not used by any record')

# Lean names (camelCase, no underscore) in the Lean column of the selector table and the model
# column of the accessor table are declarations, constructors or structure fields.
src = '\n'.join(open(p).read() for p in glob.glob('RjIsa/**/*.lean', recursive=True))
defined = set(re.findall(r'^(?:private )?(?:def|abbrev|theorem|structure|inductive) (?:\S+\.)?(\w+)',
                         src, re.M))
for ln in re.findall(r'^\s*\|.*$', src, re.M):
    defined |= set(re.findall(r'\|\s*(\w+)', ln))
defined |= set(re.findall(r'^\s+(\w+) : ', src, re.M))
cells = [row[-1] for row in sel_rows] + [row[-1] for row in acc_rows]
for cell in cells:
    for tok in re.findall(r'`([^`]+)`', cell):
        for word in tok.split():
            if not re.fullmatch(r'\.?[A-Za-z][A-Za-z0-9]*(\.[A-Za-z][A-Za-z0-9]*)*', word):
                continue
            name = word.split('.')[-1]
            if re.search(r'[a-z][A-Z]', name) and name not in defined:
                errors.append(f'Lean name {word} is not defined')

for e in errors:
    print(f'error: {e}')
if errors:
    sys.exit(1)
print(f'operand docs: selectors 0-511 covered; {len(used)} accessors listed')
EOF
