#!/bin/bash
# SPDX-License-Identifier: MIT
# gfx1250 barrier witnesses (tools/barrier5/gen.py), run by scripts/ci.sh (on nod); no recording
# (gen.py record re-records with the oracle/barrier5 recorder):
#   1. the committed records (oracle/barrier5/records) match their manifest (sha256, the
#      generator's cases), the manifest the generator and recorder sources;
#   2. the Lean machine replays every record (isatest_barrier5): every wave's end, execution error
#      and end state, and the memory the record observed;
#   3. the replay refuses a record whose end state was changed, and one whose observed memory
#      was changed.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
rec=oracle/barrier5/records

step "barrier5 records vs manifest"
python3 -I tools/barrier5/gen.py check $rec
python3 -I - "$rec/manifest.json" tools/barrier5/gen.py oracle/barrier5/src/barrier5rec.cpp <<'EOF'
import hashlib, json, sys
man = json.load(open(sys.argv[1]))
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
assert man['generator'] == sha(sys.argv[2]), 'manifest generator differs from tools/barrier5/gen.py'
assert man['recorder_source'] == sha(sys.argv[3]), 'manifest recorder_source differs'
EOF

step "barrier5 Lean replay"
lake exe isatest_barrier5 $rec

step "barrier5 replay refuses a changed end state"
cp -r $rec "$tmp/bad"
python3 -I - "$tmp/bad/wg_isfirst.json" <<'EOF'
import json, sys
r = json.load(open(sys.argv[1]))
w = r['waves'][1]['final']
w['sgpr'][10] = '0x%08x' % (int(w['sgpr'][10], 16) ^ 1)
json.dump(r, open(sys.argv[1], 'w'))
EOF
if lake exe isatest_barrier5 "$tmp/bad" > "$tmp/bad.log" 2>&1; then
  echo "isatest_barrier5 accepted a changed end state"
  exit 1
fi
grep -q "FAIL wg_isfirst" "$tmp/bad.log"

step "barrier5 replay refuses changed observed memory"
cp -r $rec "$tmp/badmem"
python3 -I - "$tmp/badmem/cluster_mcast_peer.json" <<'EOF'
import json, sys
r = json.load(open(sys.argv[1]))
o = r['observed'][0]
o['bytes'] = '%02x' % (int(o['bytes'][:2], 16) ^ 1) + o['bytes'][2:]
json.dump(r, open(sys.argv[1], 'w'))
EOF
if lake exe isatest_barrier5 "$tmp/badmem" > "$tmp/badmem.log" 2>&1; then
  echo "isatest_barrier5 accepted changed observed memory"
  exit 1
fi
grep -q "FAIL cluster_mcast_peer" "$tmp/badmem.log"

echo "PASSED: barrier5"
