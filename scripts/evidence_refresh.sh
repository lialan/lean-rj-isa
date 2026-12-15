#!/bin/bash
# SPDX-License-Identifier: MIT
# Refresh every family's O1 evidence rows (inventory/isa/{cdna4,cdna5}/evidence/*.jsonl) on the
# current corpus, then the status (on nod; not part of scripts/ci.sh). Run it after a merge that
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
#   5. cdna5: every inventory/isa/cdna5/evidence/<family>.jsonl (with --family, those families'
#      only) is rewritten by `tools/o1_cdna5/o1.py family <FAMILY> --evidence` (the family's
#      full-corpus Lean O1 replay) on the corpora in $ISAREC_CDNA5_RECORDS /
#      $ISAREC_MEM_CDNA5_RECORDS (passed as absolute --records / --mem-records), which o1.py
#      checks against the committed manifests; a missing or mismatching corpus is an error (o1.py
#      never re-records implicitly: record one with scripts/isarec_{,mem_}cdna5_full.sh and a
#      private ISAREC_{,MEM_}CDNA5_BUILD first);
#   6. python3 -I tools/isa_status.py; fails unless no evidence row of either arch is stale
#      (with --family: no row of a refreshed family; the other stale rows are listed).
# The cdna4 O1 memory corpus (o1_mem_manifest.json) has no evidence rows yet: its classes report
# through o1_mem_verdicts.json (scripts/isarec_mem_full.sh).
#
#   evidence_refresh.sh [--arch cdna4|cdna5] [--family F]...
#     --arch     default: both; the status step always runs
#     --family   cdna5 only (implies --arch cdna5): refresh these families (families.json names)
#
#   RJ, RJB          pinned rocjitsu source and Release build (read-only; step 1's re-record)
#   ISAREC_BUILD     recorder build directory (default ~/rjisa-builds/isarec)
#   ISAREC_RECORDS   record directory; must be oracle/isarec/records, the one
#                    scripts/mfma_full.sh reads (gitignored)
#   ISAREC_CDNA5_RECORDS, ISAREC_MEM_CDNA5_RECORDS   the cdna5 corpora (tools/o1_cdna5/o1.py;
#                    default: oracle/isarec/records{,_mem}_cdna5 of this or the main checkout)
#   JOBS             parallel recorder jobs and replays (default 16; the cdna5 part JOBS5, 8)
#   EVIDENCE_OUT     work directory (default: a temporary one, removed on exit)
set -euo pipefail
cd "$(dirname "$0")/.."
arch=all
only=()
while [ $# -gt 0 ]; do
  case $1 in
    --arch) arch=${2:?--arch cdna4|cdna5}; shift 2 ;;
    --family) only+=("$(echo "${2:?--family FAMILY}" | tr a-z A-Z)"); arch=cdna5; shift 2 ;;
    *) echo "unknown argument $1"; exit 2 ;;
  esac
done
case $arch in all|cdna4|cdna5) ;; *) echo "unknown --arch $arch"; exit 2 ;; esac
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

# cdna5: one o1.py run per evidence file (a family of inventory/isa/cdna5/families.json), or per
# --family.
refresh_cdna5() {
  local ev5=inventory/isa/cdna5/evidence f fam recs=() fams=()
  if [ -n "${ISAREC_CDNA5_RECORDS:-}" ]; then
    recs+=(--records "$(realpath -m "$ISAREC_CDNA5_RECORDS")")
  fi
  if [ -n "${ISAREC_MEM_CDNA5_RECORDS:-}" ]; then
    recs+=(--mem-records "$(realpath -m "$ISAREC_MEM_CDNA5_RECORDS")")
  fi
  if [ ${#only[@]} -gt 0 ]; then
    fams=("${only[@]}")
  else
    for f in "$ev5"/*.jsonl; do
      [ -e "$f" ] && fams+=("$(basename "$f" .jsonl | tr a-z A-Z)")
    done
  fi
  for fam in "${fams[@]}"; do
    step "cdna5 $fam evidence (tools/o1_cdna5/o1.py family $fam --evidence ${recs[*]})"
    python3 -I tools/o1_cdna5/o1.py family "$fam" --evidence --jobs "${JOBS5:-8}" "${recs[@]}" \
      --out "$out/cdna5/$fam" > "$out/cdna5-$fam.log" 2>&1 ||
      { tail -30 "$out/cdna5-$fam.log"; exit 1; }
    grep "^wrote\|^no evidence rows" "$out/cdna5-$fam.log"
  done
}

# Regenerate the status; no evidence row of either arch may be stale (with --family: no row of a
# refreshed cdna5 family; the other stale rows are listed).
status_check() {
  step "status (tools/isa_status.py)"
  python3 -I tools/isa_status.py
  local a stale
  if [ ${#only[@]} -gt 0 ]; then
    stale=$(python3 -I -c '
import json, sys
files = json.load(open(sys.argv[1]))["evidence_identity"]["files"]
mine = {f.lower() for f in sys.argv[2:]}
def show(keep):
    return ", ".join("%s %d" % (k, v["stale"]) for k, v in files.items()
                     if keep(k) and v["stale"])
if show(lambda k: k not in mine):
    print("still stale (not refreshed here): " + show(lambda k: k not in mine), file=sys.stderr)
print(show(lambda k: k in mine))' inventory/isa/cdna5/isa_status.json "${only[@]}")
    if [ -n "$stale" ]; then
      echo "FAILED: refreshed cdna5 evidence rows are still stale: $stale"
      exit 1
    fi
  else
    for a in cdna4 cdna5; do
      stale=$(python3 -I -c 'import json, sys; print(json.load(open(sys.argv[1]))["evidence_identity"]["stale"])' \
        "inventory/isa/$a/isa_status.json")
      if [ "$stale" != 0 ]; then
        echo "FAILED: $stale $a evidence rows are still stale"
        exit 1
      fi
    done
  fi
  git status --short -- inventory/isa/cdna4/evidence inventory/isa/cdna5/evidence inventory/isa \
    reports/isa
  echo "PASSED: evidence refresh (commit inventory/isa/*/evidence/, inventory/isa/*/isa_status.json, reports/isa/status.md)"
}

if [ "$arch" = cdna5 ]; then
  refresh_cdna5
  status_check
  exit 0
fi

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

python3 -I tools/isa_status.py --record-cdna4-replay alu
if [ "$arch" = all ]; then refresh_cdna5; fi
status_check
