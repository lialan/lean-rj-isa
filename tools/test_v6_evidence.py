# SPDX-License-Identifier: MIT
"""Regression checks for evidence consumed by v6_report.py."""
import contextlib
import io
import json
import shutil
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import v6_report as v6


class Evidence(unittest.TestCase):
    def test_cdna5_replay_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            inv = root / "inventory/isa/cdna5"
            shutil.copytree(ROOT / "inventory/isa/cdna5/evidence", inv / "evidence")
            for rel in ("tools", "oracle", "inventory/upstream.lock.json",
                        *("inventory/isa/cdna5/" + name for name in
                          ("forms.jsonl", "families.json", "o1_manifest.json", "o1_mem_manifest.json"))):
                (root / rel).symlink_to(ROOT / rel)
            classes, _ = v6.load_o1(root, "cdna5")
            self.assertTrue(v6.o1_status(classes, (753, v6.E))[0])
            path = inv / "evidence/vint.jsonl"
            lines = path.read_text().splitlines(keepends=True)
            group = [i for i, line in enumerate(lines) if json.loads(line)["class_id"] == 753]
            self.assertTrue(group)
            for change in ({"records": 0, "witness": {}}, {"failing_records": 1},
                           {"records": 999}, {"comparison_policy": "other"}, None):
                with self.subTest(change=change):
                    edited = lines.copy()
                    for i in group:
                        edited[i] = (json.dumps(dict(json.loads(lines[i]), **change),
                                                sort_keys=True) + "\n" if change else "")
                    path.write_text("".join(edited))
                    with contextlib.redirect_stdout(io.StringIO()), self.assertRaisesRegex(
                            SystemExit, "invalid CDNA5 O1 evidence"):
                        v6.load_o1(root, "cdna5")

    def test_region_counts(self):
        gen = v6.load_tool(ROOT, "tools/region/gen.py", "o2gen")
        ids = dict(corpus_identity="corpus", results_identity="results")
        manifest = dict(ids, totals={"records": 2})
        records = [dict(region="alu", control=c, outcome="halted") for c in ("a", "b")]
        r = {**ids, "records": 2, "outcomes": {"halted": 2}, "problems": [], "fail": [],
             "regions": {"alu": {"pass": 2}}, "pass": 2}
        self.assertFalse(gen.result_problems("cdna4", manifest, records, r))
        r.update({"pass": 0, "regions": {"alu": {"fail": 2}}})
        del r["fail"]
        self.assertTrue(gen.result_problems("cdna4", manifest, records, r))
        r["fail"] = ["a", "a"]
        self.assertTrue(gen.result_problems("cdna4", manifest, records, r))
        r.update(fail=[], pending_steps=0, decided_gaps=0, pending=1)
        r["pass"] = 1
        r["regions"] = {"alu": {"pass": 1, "pending: step": 1}}
        self.assertFalse(gen.result_problems("cdna5", manifest, records, r))
        r["regions"] = {"alu": {"pass": 1}}
        self.assertTrue(gen.result_problems("cdna5", manifest, records, r))
        r["regions"] = {"alu": {"pass": 2}}
        self.assertTrue(gen.result_problems("cdna5", manifest, records, r))

    def test_mixed_memory_shards(self):
        mem = v6.load_tool(ROOT, "tools/isarec/mem_verdicts.py", "mem_verdicts")
        with tempfile.TemporaryDirectory() as tmp:
            a, b = Path(tmp) / "a", Path(tmp) / "b"
            row = dict(corpus_identity="c", results_identity="r", records=1, failures=0)
            a.write_text(json.dumps(row))
            for other in [dict(row, corpus_identity="old"), dict(row, results_identity="")]:
                b.write_text(json.dumps(other))
                with self.assertRaisesRegex(SystemExit, "memory replay identity"):
                    mem.load([a, b])

    def test_memory_identity(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            inv = root / "inventory/isa/cdna4"
            inv.mkdir(parents=True)
            for rel in ("tools", "inventory/upstream.lock.json", "inventory/isa/cdna4/forms.jsonl",
                        "inventory/isa/cdna4/o1_mem_manifest.json"):
                (root / rel).symlink_to(ROOT / rel)
            path = inv / "o1_mem_verdicts.json"
            current = json.loads((ROOT / path.relative_to(root)).read_text())
            for key in ("corpus_identity", "results_identity"):
                missing = current.copy()
                del missing[key]
                for obj, want in [(current, True), (missing, False), ({**current, key: "old"}, False)]:
                    path.write_text(json.dumps(obj))
                    classes, _ = v6.load_o1(root)
                    for cls in (1448, 1456):
                        self.assertEqual(v6.o1_status(classes, (cls, v6.E))[0], want)

    def test_generated_forms(self):
        pairs = {t["auto"]: t for t in v6.auto_theorems5(ROOT) if "forms" in t}
        add, fold = pairs["Corpus_add_vop3"], pairs["Corpus_add3_fold"]
        self.assertEqual(len(v6.load_axioms(ROOT, [add, fold])), 2)
        add["forms"]["new"][0][1] = 1
        fold["forms"]["old"].pop()
        for case in (add, fold):
            with self.assertRaisesRegex(SystemExit, "Lean form or axiom check failed"):
                v6.load_axioms(ROOT, [case])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "RjIsa").symlink_to(ROOT / "RjIsa")
            manifest = root / v6.AUTO5_MANIFEST
            manifest.parent.mkdir(parents=True)
            manifest.symlink_to(ROOT / v6.AUTO5_MANIFEST)
            status = json.loads((ROOT / v6.AUTO5_STATUS).read_text())
            del status["Corpus_add_vop3"]["forms"]["new"]
            (root / v6.AUTO5_STATUS).write_text(json.dumps(status))
            with self.assertRaisesRegex(SystemExit, "missing or malformed instruction forms"):
                v6.auto_theorems5(root)


if __name__ == "__main__":
    unittest.main()
