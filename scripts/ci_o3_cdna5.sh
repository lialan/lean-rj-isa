#!/bin/bash
# SPDX-License-Identifier: MIT
# gfx1250 O3 kernel oracle checks (docs/o3.md, "gfx1250"), run by scripts/ci.sh (on nod); no
# recording (tools/o3/o3_cdna5.py record re-records, docs/o3.md):
#   1. the committed recordings (oracle/kernel/recordings5) match their manifest
#      (inventory/isa/cdna5/o3_manifest.json) and fixture list (o3_fixtures.json); the corpus
#      identity is the digest of the manifest's identity, whose tool, recorder-source, config and
#      target fields match the tree; every recording carries the corpus identity, its fixture id
#      and its summary;
#   2. the check refuses a replaced recording;
#   3. isatest_o3 --cdna5 (RjIsaTest/O3/Cdna5.lean) parses every recording (round trip), takes
#      every wave through WaveState and back (its gfx1250 members included), checks the comparator
#      on every recording (self-comparison, injected differences), and runs the Lean machine on
#      every fixture: seeds from admitGfx1250/initWaveGfx1250At at the recorded placement (register
#      bases, cluster rank and size as recorded), Isa.cdna5.runDispatch, the result compared with
#      the recording. Every fixture must pass or be pending on a memory class the machine does
#      not issue yet, the workgroup barrier, the cluster (barrier, multicast) or the tensor DMA
#      (docs/o3.md, "The Lean machine"); no failure, no other gap. The replay machine passes
#      every fixture;
#   4. a recording whose wave has another cluster rank fails (the seed check);
#   5. isatest_o3 --cdna5 refuses a recording of another corpus identity.
# The kernelrec5 recorder is a separate program (oracle/kernel/cdna5): the cdna4 recorder, its
# sources and recordings are untouched (scripts/ci_o3.sh checks them).
#
#   RJ  the pinned rocjitsu source (its gfx1250 config)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
export RJ PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
step() { echo "-- $*"; }
rec=oracle/kernel/recordings5
o3() { python3 -I tools/o3/o3_cdna5.py "$@"; }

step "gfx1250 O3 recordings vs manifest and fixture list"
o3 check

step "gfx1250 O3 check refuses a replaced recording"
mkdir "$tmp/swap"
cp $rec/*.json.gz "$tmp/swap/"
recs=("$rec"/*.json.gz)
first=${recs[0]}
second=${recs[1]}
cp "$second" "$tmp/swap/$(basename "$first")"
if o3 check --records "$tmp/swap" > "$tmp/swap.log" 2>&1; then
  echo "o3_cdna5.py check accepted a replaced recording"
  exit 1
fi
grep -q "sha256 differs" "$tmp/swap.log"

isatest5() {
  .lake/build/bin/isatest_o3 --cdna5 --manifest inventory/isa/cdna5/o3_manifest.json \
    --fixtures inventory/isa/cdna5/o3_fixtures.json --comparator oracle/kernel/comparator.json "$@"
}

step "gfx1250 O3 test driver (isatest_o3 --cdna5) with the Lean machine"
lake build isatest_o3
mkdir "$tmp/r"
for f in $rec/*.json.gz; do
  gzip -dc "$f" > "$tmp/r/$(basename "$f" .gz)"
done
n=${#recs[@]}
isatest5 --results "$tmp/results.json" --require-runnable "$tmp/r"/*.json > "$tmp/machine.log" \
  || { cat "$tmp/machine.log"; exit 1; }
head -1 "$tmp/machine.log"
python3 -I - "$tmp/results.json" "$n" <<'EOF'
import json, sys
r = json.load(open(sys.argv[1]))
v = r["verdicts"]
assert set(v) <= {"pass", "pending-memory", "pending-barrier", "pending-cluster", "pending-tensor"}, v
assert r["failures"] == 0 and r["recordings"] == int(sys.argv[2]) == sum(v.values()), r
print("gfx1250 O3 machine:", ", ".join(f"{k} {v[k]}" for k in sorted(v)))
EOF
isatest5 --replay "$tmp/r"/*.json > "$tmp/replay.log"
grep -q "machine replay: \[(pass, $n)\]; failures 0" "$tmp/replay.log"

step "gfx1250 O3 machine fails a recording with another cluster rank"
mkdir "$tmp/rank"
cp "$tmp/r"/*.json "$tmp/rank/"
python3 -I - "$tmp/rank/cluster_load_test#3.json" <<'EOF'
import json, sys
j = json.load(open(sys.argv[1]))
j["waves"][1]["placement"]["cluster_rank"] ^= 1
open(sys.argv[1], "w").write(json.dumps(j, separators=(",", ":")))
EOF
if isatest5 "$tmp/rank"/*.json > "$tmp/rank.log"; then
  echo "isatest_o3 --cdna5 accepted a wave with another cluster rank"
  exit 1
fi
grep -q "^  fail cluster_load_test#3: launch: wave (0,1,0): cluster rank/size 1/2, recorded 0/2" \
  "$tmp/rank.log"

step "gfx1250 O3 test driver refuses a recording of another corpus identity"
mkdir "$tmp/bad"
cp "$tmp/r"/*.json "$tmp/bad/"
bad=("$tmp/bad"/*.json)
python3 -I - "${bad[0]}" <<'EOF'
import json, sys
j = json.load(open(sys.argv[1]))
j["corpus"] = "0" * 32
open(sys.argv[1], "w").write(json.dumps(j, separators=(",", ":")))
EOF
if isatest5 --replay "$tmp/bad"/*.json > "$tmp/bad.log"; then
  echo "isatest_o3 --cdna5 accepted a recording of another corpus identity"
  exit 1
fi
grep -q "corpus identity" "$tmp/bad.log"

echo "PASSED: o3_cdna5"
