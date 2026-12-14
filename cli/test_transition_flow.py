"""Guarded writer tests. Set SRBL_BRANCH_LLBC to run against a saved synthetic capture."""
import os
from pathlib import Path
import unittest

from srbl_core import transition_flow as flow, transition_report as tr
from srbl_core.storage_transition import UnsupportedTransition


class TransitionFlowTests(unittest.TestCase):
    def setUp(self):
        self.switch = dict(data=dict(scrutinee=dict(Value=dict(Move=dict(kind=dict(Local=5), ty=flow.BOOL))),
                                     branches=[[dict(Untagged=[dict(Bool=False), flow.BOOL]), 1]], fallback=0),
                           branches=[dict(statements=[1]), dict(statements=[])])

    def test_select_by_literal(self):
        for flag, branch, expected in [(True, 0, [1]), (False, 1, [])]:
            local = {5: ("bool", 3)}
            body, decision = flow.branch(self.switch, local, {3: flag})
            self.assertEqual((body, decision, local), (expected, dict(input=3, branch=branch), {}))

    def test_reject_uncovered_or_ambiguous(self):
        self.switch["data"]["fallback"] = 1
        with self.assertRaisesRegex(UnsupportedTransition, "uncovered"):
            flow.branch(self.switch, {5: ("bool", 3)}, {3: True})
        self.switch["data"]["branches"] *= 2
        with self.assertRaisesRegex(UnsupportedTransition, "ambiguous"):
            flow.branch(self.switch, {5: ("bool", 3)}, {3: False})
        with self.assertRaisesRegex(UnsupportedTransition, "expansion"):
            flow.alternatives(range(7))

    def test_complete_table(self):
        paths = [dict(flags=list(flags), pairs=[[i, 5]]) for i, flags in enumerate(flow.alternatives([6, 8]))]
        value = dict(guards=[6, 8], paths=paths)
        self.assertEqual(flow.pair_term(value),
                         "(if a6 then (if a8 then [(a3, a5)] else [(a2, a5)]) "
                         "else (if a8 then [(a1, a5)] else [(a0, a5)]))")
        paths.pop()
        with self.assertRaisesRegex(UnsupportedTransition, "incomplete"):
            flow.pair_term(value)

    @unittest.skipUnless(os.getenv("SRBL_BRANCH_LLBC"), "requires synthetic UpdateHelpers with a flag argument")
    def test_guarded_helper(self):
        doc = tr.read(Path(os.environ["SRBL_BRANCH_LLBC"]))
        fixture = Path(__file__).resolve().parents[1] / "experiments/strict/UpdateHelpers.rs"
        text = (fixture.read_text().replace("replace(env: Env,", "replace(env: Env, flag: bool,")
                .replace("state::apply(&mut accounts,", "state::apply(&mut accounts, flag,")
                .replace("apply(map: &mut Map<Address, Position>,", "apply(map: &mut Map<Address, Position>, flag: bool,")
                .replace("put(map, a, x);", "if flag { put(map, a, x); }"))
        source = dict(file="src/lib.rs", source_sha256=tr.sha256(text.encode()).hexdigest(),
                      line=24, end_line=28, status="resolved")
        model = tr.project(doc, source, "replace")
        choices = model["writes"][0]["value"][1]
        self.assertEqual(choices["guards"], [0])
        self.assertEqual([p["pairs"] for p in choices["paths"]], [[[3, 4]], [[1, 2], [3, 4]]])
        self.assertIn("(if a0 then [(a1, a2), (a3, a4)] else [(a3, a4)])", model["source"])
        calls = [c for c in model["calls"] if c["callee"].endswith("Map::set")]
        self.assertEqual([c["flags"] for c in calls], [[False], [True], [True]])
        helper = doc["translated"]["fun_decls"][calls[-1]["callers"][-2]]
        branch = next(st["kind"]["Switch"] for st in helper["body"]["Structured"]["body"]["statements"]
                      if "Switch" in st["kind"])
        branch["branches"][0]["statements"].append(dict(id=0, kind={"Loop": {}}))
        with self.assertRaisesRegex(UnsupportedTransition, "unsupported Loop"):
            tr.project(doc, source, "replace")


if __name__ == "__main__":
    unittest.main()
