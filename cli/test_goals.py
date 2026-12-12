import json
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError
from srbl_core.goals import load_goals, policy

ROOT = Path(__file__).resolve().parents[1]
SAMPLES = ROOT / "examples/verification"


class Goals(unittest.TestCase):
    def test_samples(self):
        for name in ("fee", "storage", "fee-export", "fee-restricted"):
            load_goals(SAMPLES / f"{name}.goals.json")

    def test_bad_goals(self):
        source = SAMPLES / "storage.goals.json"
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "goals"
            for change in (lambda g: g.pop("id"), lambda g: g.update(extra=True),
                           lambda g: g["preserve"].pop("get_limit"),
                           lambda g: g["preserve"].update(other="unrelated"),
                           lambda g: g["endpoints"].append("get_limit"),
                           lambda g: g.update(statement=" "), lambda g: g.update(requires=["unknown"])):
                doc = load_goals(source)
                change(doc["goals"][0])
                path.write_text(json.dumps(doc))
                with self.assertRaises(CheckError):
                    load_goals(path)
            doc = load_goals(source)
            doc["goals"] *= 2
            path.write_text(json.dumps(doc))
            with self.assertRaises(CheckError):
                load_goals(path)
            path.write_text(source.read_text().replace('"initial":', '"initial":"wrong","initial":'))
            with self.assertRaises(CheckError):
                load_goals(path)
            with self.assertRaises(CheckError):
                load_goals(source, endpoints=["set_limit"])

    def test_scope_and_priority(self):
        claim = dict(id="exact-fee", package="fee", endpoints=["split"], missing=[],
                     requested=["extracted_source"], evidence={"extracted_source": "proved_under_assumptions",
                                                                "wasm_test": "passed", "wasm_export": "passed"})
        self.assertEqual(policy([claim]), 0)
        claim["requested"].append("wasm_export")
        self.assertEqual(policy([claim]), 3)
        claim["evidence"]["extracted_source"] = "refuted"
        self.assertEqual(policy([claim]), 1)
        self.assertEqual(policy([claim], changed=True), 4)
        self.assertEqual(policy([claim], changed=True, errors=True), 2)
        with self.assertRaises(CheckError):
            policy([claim, claim])
        with self.assertRaises(CheckError):
            policy([dict(claim, endpoints=[])])
        self.assertEqual(policy([]), 3)
