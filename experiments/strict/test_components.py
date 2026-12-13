"""Mutation checks for the component replay index, using synthetic reports."""
import json
from pathlib import Path
import tempfile
import unittest

from components import FAMILIES, ROOT, collect


class ComponentIndex(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for family, (tag, _) in FAMILIES.items():
            pins = json.loads((ROOT / "experiments" / f"sdk-{family}-extraction/pins.json").read_text())
            row = dict(format=f"srbl-sdk-{tag}-v1", sdk="30.0.0", pins=pins,
                       status="proved_under_extraction_assumptions", assumptions=["conditional"],
                       production_import_equivalence="open", negative_control="rejected")
            if family == "address":
                row["target"] = "wasm32v1-none"
            if family == "map":
                row["targets"] = {k: dict(negative_control="rejected") for k in ("native", "wasm")}
            for path in self.paths(family):
                path.parent.mkdir(parents=True)
                path.write_text(json.dumps(row))

    def paths(self, family):
        return [self.root / stage / family / "report.json" for stage in ("initial", "replay")]

    def test_scope(self):
        result = collect(self.root)
        self.assertEqual(len(result["statements"]), 74)
        self.assertEqual(result["production_import_equivalence"], "open")
        self.assertEqual(result["status"], "conditional")

    def test_changed_replay(self):
        path = self.paths("storage")[1]
        path.write_text(path.read_text() + "\n")
        with self.assertRaisesRegex(ValueError, "replay changed"):
            collect(self.root)

    def test_agreed_changes(self):
        for family, reason, mutate in [
            ("map", "missing map target", lambda r: r["targets"].pop("wasm")),
            ("address", "wrong address target", lambda r: r.update(target="native")),
            ("val", "pin mismatch", lambda r: r["pins"]["statements"].popitem()),
            ("storage", "missing controls", lambda r: r.update(negative_control="skipped")),
            ("val", "evidence level", lambda r: r.update(production_import_equivalence="proved")),
        ]:
            with self.subTest(reason=reason):
                paths = self.paths(family)
                old = paths[0].read_text()
                row = json.loads(old)
                mutate(row)
                for path in paths:
                    path.write_text(json.dumps(row))
                with self.assertRaisesRegex(ValueError, reason):
                    collect(self.root)
                for path in paths:
                    path.write_text(old)


if __name__ == "__main__":
    unittest.main()
