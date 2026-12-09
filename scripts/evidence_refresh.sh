#!/bin/bash
# SPDX-License-Identifier: MIT
# Refresh every family's O1 evidence rows (inventory/isa/cdna4/evidence/*.jsonl) on the current
# corpus, then the status (on nod; not part of scripts/ci.sh). Run it after a merge that
# regenerates the O1 corpus: tools/isa_status.py counts a row whose corpus identity is not the
# committed o1_manifest.json's as stale (not passing) and prints this command.
#   0. every evidence file must be one this script refreshes (a new family's file fails here
#      until it is added below);
#   1. the full O1 corpus in $ISAREC_RECORDS must match inventory/isa/cdna4/o1_manifest.json
#      (tools/isarec/gen.py check); when it does not, the recorder is rebuilt, the corpus is
#      re-recorded there (the committed manifest is not rewritten) and checked again;
#   2. the shards of the pilot, U-SALU, U-SCTRL and U-VINT classes are replayed once with
#      isatest_o1 --partial, one process per shard;
#   3. their full-corpus checkers write the evidence: tools/pilot/evidence_pilot.py,
#      tools/exec_gen/check_salu_o1.py --full, check_sctrl_o1.py --full and
#      check_o1_vint.py --require-modes, each on the shards its full check names;
#   4. scripts/vfp_full.sh, scripts/mfma_full.sh and scripts/dppsdwa_full.sh with their evidence
#      switches;
#   5. python3 -I tools/isa_status.py; fails unless no evidence row is stale.
# The O1 memory corpus (o1_mem_manifest.json) has no evidence rows yet: its classes report through
# o1_mem_verdicts.json (scripts/isarec_mem_full.sh).
#
#   RJ, RJB          pinned rocjitsu source and Release build (read-only; step 1's re-record)
#   ISAREC_BUILD     recorder build directory (default ~/rjisa-builds/isarec)
#   ISAREC_RECORDS   record directory; must be oracle/isarec/records, the one
#                    scripts/mfma_full.sh reads (gitignored)
#   JOBS             parallel recorder jobs and replays (default 16)
#   EVIDENCE_OUT     work directory (default: a temporary one, removed on exit)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJ:=$HOME/rj-arith-upstream/rocm-systems/emulation/rocjitsu}"
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${ISAREC_RECORDS:=oracle/isarec/records}"
: "${JOBS:=16}"
export RJ RJB ISAREC_RECORDS JOBS PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
man=inventory/isa/cdna4/o1_manifest.json
ev=inventory/isa/cdna4/evidence
if [ -n "${EVIDENCE_OUT:-}" ]; then out=$EVIDENCE_OUT; rm -rf "$out"; mkdir -p "$out"; else
  out=$(mktemp -d); trap 'rm -rf "$out"' EXIT; fi
step() { echo "-- $*"; }

step "evidence files with a refresher"
families="pilot salu sctrl vint vfp mfma dppsdwa"
for f in "$ev"/*.jsonl; do
  n=$(basename "$f" .jsonl)
  case " $families " in
    *" $n "*) ;;
    *) echo "no refresher for $f: add its family to scripts/evidence_refresh.sh"; exit 1 ;;
  esac
done
if [ "$(realpath -m "$ISAREC_RECORDS")" != "$(realpath -m oracle/isarec/records)" ]; then
  echo "ISAREC_RECORDS must be oracle/isarec/records (scripts/mfma_full.sh reads that directory)"
  exit 1
fi

step "O1 corpus in $ISAREC_RECORDS against $man"
if ! python3 -I tools/isarec/gen.py check --records "$ISAREC_RECORDS"; then
  step "re-record the corpus (the committed manifest is kept)"
  oracle/isarec/build.sh
  python3 -I tools/isarec/gen.py run --jobs "$JOBS" --records "$ISAREC_RECORDS" \
    --manifest "$out/manifest.json"
  python3 -I tools/isarec/gen.py check --records "$ISAREC_RECORDS"
fi

step "replay the pilot, SALU, SCTRL and VINT shards (isatest_o1)"
lake build isatest_o1
mkdir -p "$out/o1"
shards=$(python3 -I -c '
import json, sys
fams = {"SOP1", "SOP2", "SOPC", "SOPK", "SOPP", "SMEM", "DS", "MUBUF", "VOP1", "VOP2", "VOP3", "VOPC"}
for s in json.load(open(sys.argv[1]))["shards"]:
    if s["family"] in fams:
        print(s["path"][:-len(".jsonl.gz")])
' "$man")
for s in $shards; do gzip -dc "$ISAREC_RECORDS/$s.jsonl.gz" > "$out/o1/$s.jsonl"; done
printf '%s\n' $shards | xargs -P "$JOBS" -I{} sh -c \
  '.lake/build/bin/isatest_o1 --partial --manifest "$1" --comparator oracle/isarec/comparator.json \
     --results "$2/$3.json" "$2/$3.jsonl" > "$2/$3.log" 2>&1 || echo "$3" >> "$2/FAILED"' \
  _ "$man" "$out/o1" {}
if [ -e "$out/o1/FAILED" ]; then
  for s in $(cat "$out/o1/FAILED"); do echo "isatest_o1 failed on $s:"; tail -5 "$out/o1/$s.log"; done
  exit 1
fi
res() { for f in "$@"; do ls "$out/o1/$f"-*.json; done; }

step "pilot evidence (tools/pilot/evidence_pilot.py)"
python3 -I tools/pilot/evidence_pilot.py --records "$ISAREC_RECORDS" --out "$ev/pilot.jsonl" \
  $(res SOP2 VOP1 VOP2 VOP3)

step "U-SALU evidence (tools/exec_gen/check_salu_o1.py --full)"
python3 -I tools/exec_gen/check_salu_o1.py --full --records "$ISAREC_RECORDS" \
  --evidence "$ev/salu.jsonl" $(res SOP1 SOP2 SOPC SOPK SOPP) > "$out/salu.log" ||
  { tail -20 "$out/salu.log"; exit 1; }
tail -1 "$out/salu.log"

step "U-SCTRL evidence (tools/exec_gen/check_sctrl_o1.py --full)"
python3 -I tools/exec_gen/check_sctrl_o1.py --full --records "$ISAREC_RECORDS" \
  --evidence "$ev/sctrl.jsonl" $(res SOP1 SOP2 SOPC SOPK SOPP SMEM DS MUBUF) > "$out/sctrl.log" ||
  { tail -20 "$out/sctrl.log"; exit 1; }
tail -1 "$out/sctrl.log"

step "U-VINT evidence (tools/exec_gen/check_o1_vint.py --require-modes)"
python3 -I tools/exec_gen/check_o1_vint.py --require-modes --records "$ISAREC_RECORDS" \
  --evidence "$ev/vint.jsonl" $(res VOP1 VOP2 VOP3 VOPC DS) > "$out/vint.log" ||
  { tail -20 "$out/vint.log"; exit 1; }
tail -1 "$out/vint.log"

step "U-VFP evidence (scripts/vfp_full.sh)"
VFP_EVIDENCE=1 VFP_OUT="$out/vfp" scripts/vfp_full.sh > "$out/vfp.log" 2>&1 ||
  { tail -20 "$out/vfp.log"; exit 1; }
tail -1 "$out/vfp.log"

step "U-MFMA evidence (scripts/mfma_full.sh)"
MFMA_EVIDENCE="$ev/mfma.jsonl" MFMA_FULL_OUT="$out/mfma" scripts/mfma_full.sh > "$out/mfma.log" 2>&1 ||
  { tail -20 "$out/mfma.log"; exit 1; }
tail -1 "$out/mfma.log"

step "U-DPPSDWA evidence (scripts/dppsdwa_full.sh)"
DPPSDWA_EVIDENCE=1 DPPSDWA_OUT="$out/dppsdwa" scripts/dppsdwa_full.sh > "$out/dppsdwa.log" 2>&1 ||
  { tail -20 "$out/dppsdwa.log"; exit 1; }
tail -1 "$out/dppsdwa.log"

step "status (tools/isa_status.py)"
python3 -I tools/isa_status.py
stale=$(python3 -I -c 'import json; print(json.load(open("inventory/isa/cdna4/isa_status.json"))["evidence_identity"]["stale"])')
if [ "$stale" != 0 ]; then
  echo "FAILED: $stale evidence rows are still stale"
  exit 1
fi
git status --short -- "$ev" inventory/isa reports/isa
echo "PASSED: evidence refresh (commit $ev/, inventory/isa/*/isa_status.json, reports/isa/status.md)"
