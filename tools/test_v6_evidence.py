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

    def cdna4_fixture(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        inv = root / "inventory/isa/cdna4"
        shutil.copytree(ROOT / "inventory/isa/cdna4/evidence", inv / "evidence")
        shutil.copy(ROOT / "inventory/isa/cdna4/o1_mem_verdicts.json", inv)
        for rel in ("tools", "inventory/upstream.lock.json", "inventory/isa/cdna4/forms.jsonl",
                    "inventory/isa/cdna4/o1_manifest.json", "inventory/isa/cdna4/o1_mem_manifest.json"):
            (root / rel).symlink_to(ROOT / rel)
        return root, inv

    def test_cdna4_replay_evidence(self):
        root, inv = self.cdna4_fixture()
        classes, _ = v6.load_o1(root)
        self.assertTrue(v6.o1_status(classes, (60, v6.E))[0])
        path = inv / "evidence/salu.jsonl"
        lines = path.read_text().splitlines(keepends=True)
        group = [i for i, line in enumerate(lines) if json.loads(line)["class_id"] == 60]
        self.assertGreater(len(group), 1)
        for change in ({"records": 0}, {"records": True}, {"failing_records": 1},
                       {"records": 999}, None):
            with self.subTest(change=change):
                edited = lines.copy()
                for i in (group[1:] if change is None else group):
                    edited[i] = json.dumps(dict(json.loads(lines[i]), **change)) + "\n" if change else ""
                path.write_text("".join(edited))
                with self.assertRaisesRegex(SystemExit, "invalid CDNA4 O1 evidence"):
                    v6.load_o1(root)

        # A redistribution between modes preserves every manifest total.
        for i, delta in zip(group, (1, -1)):
            row = json.loads(lines[i])
            row["records"] += delta
            lines[i] = json.dumps(row) + "\n"
        path.write_text("".join(lines))
        with self.assertRaisesRegex(SystemExit, "alu replay differs"):
            v6.load_o1(root)

    def test_cdna4_refresh_reconciles_shards(self):
        root, inv = self.cdna4_fixture()
        st = v6.load_tool(root, "tools/isa_status.py", "isa_status")
        path = inv / "evidence/salu.jsonl"
        rows = list(map(json.loads, path.read_text().splitlines()))
        # Preserve global totals while moving one record between SOP1 and SOPC.
        rows[0]["records"] += 1
        next(r for r in rows if r["class_id"] == 60 and r["records"] > 1)["records"] -= 1
        path.write_text("".join(json.dumps(r) + "\n" for r in rows))
        with self.assertRaisesRegex(SystemExit, "record count for SOP1"):
            st.cdna4_replay(str(inv), "alu", refresh=True)

    def test_memory_identity(self):
        root, inv = self.cdna4_fixture()
        path = inv / "o1_mem_verdicts.json"
        original = path.read_text()
        classes, _ = v6.load_o1(root)
        for cls in (1448, 1456):
            self.assertTrue(v6.o1_status(classes, (cls, v6.E))[0])
        for key in ("corpus_identity", "results_identity"):
            for value in (None, "old"):
                obj = json.loads(original)
                del obj[key]
                if value:
                    obj[key] = value
                path.write_text(json.dumps(obj))
                with self.assertRaisesRegex(SystemExit, "memory replay identity"):
                    v6.load_o1(root)
        for change in ("fail", "zero", "variant"):
            obj = json.loads(original)
            row = obj["classes"]["1448"]
            if change == "fail":
                row["counts"]["callback:fail"] = row["counts"].pop("callback:pass")
            elif change == "zero":
                row["counts"]["callback:pass"] = 0
            else:
                row["outcomes"].popitem()
            path.write_text(json.dumps(obj))
            with self.assertRaisesRegex(SystemExit, "class 1448"):
                v6.load_o1(root)

    def test_shadow_before_aggregation(self):
        classes = {}
        row = {"class_id": 60, "shadow_compared": 84}
        v6.add_shadow_rows("valid", {"per_class": [row]}, classes)
        for change in ({"shadow_compared": -1}, {"served_dpp": 85}, {"served_sdwa": True},
                       {"shadow_mismatched": 85}):
            with self.subTest(change=change), self.assertRaisesRegex(SystemExit, "invalid shadow"):
                v6.add_shadow_rows("invalid", {"per_class": [{**row, **change}]}, classes)
        self.assertEqual(classes["60"]["compared"][v6.E], 84)

    def test_shadow_snapshots(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in (v6.SNAPSHOT, v6.SNAPSHOT5, v6.KSNAPSHOT5):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                original = (ROOT / name).read_text()
                for change in ("negative", "bool", "mismatch", "reports", "digest"):
                    with self.subTest(snapshot=name, change=change):
                        obj = json.loads(original)
                        row = (obj["classes"]["60"] if name == v6.SNAPSHOT
                               else next(iter(obj["classes"].values())))
                        if change == "negative":
                            row["compared"][v6.E] = -1
                        elif change == "bool":
                            row["compared"][v6.E] = True
                        elif change == "mismatch":
                            row["mismatched"] = sum(row["compared"].values()) + 1
                        elif change == "reports":
                            row["reports"] = 0
                        else:
                            key = "sha256_of_report_sha256s" if name == v6.SNAPSHOT5 else "sha256"
                            del obj["reports"][0][key]
                        path.write_text(json.dumps(obj))
                        with self.assertRaisesRegex(SystemExit, "invalid"):
                            v6.load_snapshot(root, name)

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
