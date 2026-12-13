"""Proof history is descriptive and never gives credit to a missing replay."""
from copy import deepcopy
import unittest

from srbl_core.history import compare


def evidence():
    item = dict(status="proved_under_assumptions", replay="passed", theorem="cap",
                goal={"statement": "bound"}, model={"Funs.lean": "a"}, imported_models={"Env": "b"},
                statement_sha256="b"*64, proof_sha256="c"*64)
    row = dict(status=item["status"], abi={"name": "cap"}, properties=[item, dict(item, theorem="bound")])
    return dict(format="srbl-source-v1", exit_code=0, packages={"p": dict(endpoints={"cap": row})})


class History(unittest.TestCase):
    def test_comparison(self):
        old = evidence()
        new = deepcopy(old)
        row = new["packages"]["p"]["endpoints"]["cap"]
        def state():
            return compare(old, new)["endpoints"]["p::cap"]["state"]
        row["properties"].reverse()
        self.assertEqual(state(), "unchanged")
        row["properties"][0]["model"] = {"Funs.lean": "changed"}
        self.assertEqual(state(), "changed")
        row["properties"][0].pop("replay")
        self.assertEqual(state(), "stale")
        self.assertEqual(compare(new, old)["counts"], {"newly_checked": 1})
        new["packages"].clear()
        self.assertEqual(state(), "removed")
        self.assertEqual(compare(new, old)["counts"], {"added": 1})

    def test_dependencies_and_receipts(self):
        old, new = evidence(), evidence()
        new["dependencies_sha256"] = "changed"
        self.assertEqual(compare(old, new)["counts"], {"changed": 1})
        new["exit_code"] = 4
        self.assertEqual(compare(old, new)["counts"], {"stale": 1})

    def test_storage(self):
        old = evidence()
        p = old["packages"]["p"]
        p.update(automatic={"proof_sha256": "a"*64}, receipt="c"*64, replay="passed")
        p["endpoints"]["cap"] = dict(abi={"name": "cap"}, status="checked_under_adapter")
        new = deepcopy(old)
        new["packages"]["p"]["receipt"] = "d"*64
        self.assertEqual(compare(old, new)["counts"], {"changed": 1})
