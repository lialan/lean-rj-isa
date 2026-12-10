#!/bin/bash
# SPDX-License-Identifier: MIT
# O2 region oracle checks for gfx1250 (cdna5) and the cdna4 byte-for-byte guarantee, on nod
# (tools/region/gen.py --arch cdna5; tools/region/gen_cdna5.py documents the commands):
#   1. cdna4 unchanged: the cdna4 fixture manifest matches the tree (gen.py check --fixtures) and
#      the cdna4 fixtures and full corpus re-record byte for byte with the cdna4 recorder
#      (gen.py same-cdna4 [--fixtures]: every shard's sha256 is the committed manifest's);
#   2. the cdna5 assembled regions (inventory/isa/cdna5/o2_regions.json) match
#      tools/region/gen_cdna5_regions.py, the fixture manifest
#      (inventory/isa/cdna5/o2_fixtures/manifest.json) matches the tree and the shards match it,
#      and the fixtures re-record byte for byte;
#   3. the cdna5 fixtures cross-check against rj_region_run (RegionExecutor): 0 mismatches,
#      0 policy failures, and the summary (inventory/isa/cdna5/o2_crosscheck_fixtures.json) is
#      the committed one;
#   4. Lean: every cdna5 fixture record parses and round-trips (isatest_o2 --arch cdna5
#      --parse-only: identity, shape, configuration, register round trip, memory setup, steps,
#      releases, cluster, multicast), and altered records are refused with the expected message
#      (tools/region/gen_cdna5_probes.py; a cdna4 manifest is refused too).
# Builds (incremental, oracle/region/build_rec*.sh) the two recorders it re-records with.
#
#   RJB            the pinned rocjitsu Release build (read-only)
#   O2REC_BUILD    cdna4 recorder build directory (default ~/rjisa-builds/o2rec)
#   O2REC5_BUILD   cdna5 recorder build directory (default ~/rjisa-builds/o2rec-cdna5)
#   RJ_REGION_RUN  rj_region_run (default ~/rjisa-builds/region/tools/kernel_equiv/rj_region_run)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
: "${O2REC_BUILD:=$HOME/rjisa-builds/o2rec}"
: "${O2REC5_BUILD:=$HOME/rjisa-builds/o2rec-cdna5}"
export RJB O2REC_BUILD O2REC5_BUILD PATH=$HOME/.elan/bin:$HOME/.local/bin:$PATH
step() { echo "-- $*"; }
gen() { python3 -I tools/region/gen.py "$@"; }

step "build the region recorders (cdna4, cdna5)"
oracle/region/build_rec.sh -j 6 > /dev/null
oracle/region/build_rec_cdna5.sh -j 6 > /dev/null

step "cdna4 O2 unchanged: manifest identity, fixtures and corpus re-record byte for byte"
gen check --fixtures
gen same-cdna4 --fixtures 2> >(grep -v "^\[rj warn\]" >&2 || true)
gen same-cdna4 2> >(grep -v "^\[rj warn\]" >&2 || true)

step "cdna5 O2 fixtures vs the tree and their manifest; re-record byte for byte"
gen --arch cdna5 check --fixtures
gen --arch cdna5 same --fixtures 2> >(grep -v "^\[rj warn\]" >&2 || true)

step "cdna5 O2 fixtures cross-check (rj_region_run)"
gen --arch cdna5 crosscheck --fixtures
git diff --exit-code -- inventory/isa/cdna5/o2_crosscheck_fixtures.json

step "cdna5 O2 Lean record check (isatest_o2 --arch cdna5 --parse-only)"
lake build isatest_o2 > /dev/null
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
man=inventory/isa/cdna5/o2_fixtures/manifest.json
o2() { .lake/build/bin/isatest_o2 --arch cdna5 --parse-only "$@"; }
mkdir "$tmp/fix"
for f in inventory/isa/cdna5/o2_fixtures/*.jsonl.gz; do
  gzip -dc "$f" > "$tmp/fix/$(basename "$f" .gz)"
done
o2 --manifest $man "$tmp/fix"/*.jsonl > "$tmp/fix.log" || { cat "$tmp/fix.log"; exit 1; }
head -1 "$tmp/fix.log"

step "the cdna5 record check refuses altered records"
python3 -I tools/region/gen_cdna5_probes.py "$tmp/fix" "$tmp/probes" > "$tmp/probes.txt"
while IFS=$'\t' read -r name want; do
  if o2 --manifest $man "$tmp/probes/$name"/*.jsonl > "$tmp/probe.log"; then
    echo "probe $name: accepted"
    exit 1
  fi
  if ! grep -qF -- "$want" "$tmp/probe.log" || ! head -1 "$tmp/probe.log" | grep -qF "; fail 1;"; then
    echo "probe $name: want one failure reporting: $want"
    cat "$tmp/probe.log"
    exit 1
  fi
done < "$tmp/probes.txt"
if o2 --manifest oracle/region/fixtures/manifest.json "$tmp/fix"/*.jsonl > "$tmp/probe.log" 2>&1; then
  echo "probe cdna4_manifest: accepted"
  exit 1
fi
grep -qF "manifest target architecture cdna4, not cdna5" "$tmp/probe.log"
echo "$(($(wc -l < "$tmp/probes.txt") + 1)) probes refused"

echo "PASSED: o2_cdna5"
