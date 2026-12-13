"""Portable controls for the frozen inputs and separate expected outcomes."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from benchmarks.qualification import prepare


class Corpus(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)

    def test_population(self):
        projects = prepare.manifest()["projects"]
        self.assertEqual(len(projects), 12)
        cases = [case for p in projects for case in p["cases"]]
        self.assertEqual(len(cases), 60)
        self.assertEqual(sum(c["expected"] == "Refuted" for c in cases), 15)
        matched = [c for p in projects if p["scope"] == "matched" for c in p["cases"]]
        self.assertEqual(len(matched), 30)
        self.assertTrue(all(c["rule"] and len(c["sample"]) == 2 for c in matched))
        self.assertEqual(sum(c["expected"] == "Refuted" for c in matched), 9)

    def test_same_inputs_no_labels(self):
        base = self.work / "inputs"
        for project in prepare.prepare(base)["projects"]:
            directory = base / project["id"]
            spec = json.loads((directory / "spec.json").read_text())
            self.assertFalse(spec["infer"])
            upstream = directory / "lusterna.json"
            self.assertEqual(upstream.exists(), project["scope"] == "matched")
            other = json.loads(upstream.read_text())["properties"] if upstream.exists() else None
            self.assertEqual(len(spec["properties"]), len(project["cases"]))
            lines = (directory / "requirements.md").read_text().splitlines()
            for idx, case in enumerate(project["cases"]):
                endpoint = case["package"] + "::" + case["endpoint"]
                self.assertEqual(spec["properties"][idx], dict(
                    id=case["id"], entrypoints=[endpoint], description=case["description"], locked=True))
                self.assertEqual(lines[idx], f"{endpoint}: {case['description']}")
                if other:
                    self.assertEqual(other[idx], dict(
                        id=idx + 1, title=case["id"], natspec=case["description"], locked=True,
                        kind={"Rule": {"fns": [project["struct"] + "::" + case["endpoint"]]}}))
            self.assertFalse(any(f.name in ("manifest.json", "platform.rs", "observe.py")
                                 for f in directory.rglob("*")))

    def test_path_independent(self):
        def files(folder):
            prepare.prepare(folder)
            return {f.relative_to(folder): prepare.digest(f) for f in folder.rglob("*") if f.is_file()}

        self.assertEqual(files(self.work / "first"), files(self.work / "nested/repeat"))
        with self.assertRaises(FileExistsError):
            prepare.prepare(self.work / "first")

    def test_changed_source_and_manifest(self):
        copy = self.work / "fixtures"
        shutil.copytree(prepare.FIXTURES, copy)
        with patch.object(prepare, "FIXTURES", copy):
            data = prepare.manifest()
            source = next(iter(data["projects"][0]["packages"].values()))["fixture"]
            (copy / source).write_text("// changed")
            with self.assertRaisesRegex(ValueError, "source changed"):
                prepare.manifest()
            data["projects"].pop()
            prepare.write_json(copy / "manifest.json", data)
            with self.assertRaisesRegex(ValueError, "manifest changed"):
                prepare.manifest()

    def test_multi_crate_edit(self):
        project, = [p for p in prepare.manifest()["projects"] if p.get("change")]
        directory = self.work / "edited"
        prepare.prepare(directory, project["id"])
        self.assertEqual(list(directory.iterdir()), [directory / project["id"]])
        change = project["change"]
        src = directory / project["id"] / project["packages"][change["package"]]["source"]
        self.assertEqual(src.read_text().count(change["before"]), 1)
        self.assertGreater(len(project["packages"]), 1)


if __name__ == "__main__":
    unittest.main()
