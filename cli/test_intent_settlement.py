"""Declared intent (user or provider) is proved or refuted against the extracted effects."""
from pathlib import Path
import shutil
from unittest.mock import patch
import tempfile
import unittest

from srbl_core import intent_drafts, intent_settlement, llbc_effects, source_resolution
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError
from srbl_core.routing import Router
from test_intent_drafts import ABI, ANSWER
from test_map_drafts import BUGGY, FIXED, ROOT, _swap_ir

SIGN_FLIP = FIXED.replace("bal_out - amount_out", "bal_out + amount_out")
DROPPED = FIXED.replace("        reserves.set(token_out, bal_out - amount_out);\n", "")
INTENT = dict(id="swap-moves-value", endpoint="p::swap", map=dict(field="DataKey::Reserves", storage="persistent"),
              deltas=[dict(key="token_in", amount="amount_in", sign=1),
                      dict(key="token_out", amount="amount_out", sign=-1)])
DOC = dict(format=intent_settlement.FORMAT, intents=[INTENT])


def workspace(text):
    root = tempfile.mkdtemp()
    Path(root, "lib.rs").write_text(text)
    package = dict(status="discovered", endpoints=[dict(name="swap", abi=ABI)], project=dict(source="lib.rs"))
    scan = dict(workspace=root, status="completed", packages=dict(p=package))
    return root, scan, dict(resolved=source_resolution.resolve(scan), closures={})


class Declared(unittest.TestCase):
    def test_validation(self):
        _, scan, _ = workspace(FIXED)
        row, = intent_settlement.declared(DOC, scan)
        self.assertEqual((row["intent"], row["source"], row["status"]), ("locked", "map_intent", "open"))
        self.assertEqual(row["predicate"]["observations"][1], dict(key="token_out", amount="amount_out", sign=-1))
        self.assertIn(intent_settlement.HOST, row["assumptions"])
        for bad in (dict(DOC, intents=[]), dict(DOC, extra=1), dict(DOC, intents=[INTENT, INTENT]),
                    dict(DOC, intents=[dict(INTENT, endpoint="p::other")]),
                    dict(DOC, intents=[dict(INTENT, deltas=[dict(key="token_in", amount="amount_in", sign=True)])]),
                    dict(DOC, intents=[dict(INTENT, extra=True)])):
            with self.subTest(bad=bad), self.assertRaises(CheckError):
                intent_settlement.declared(bad, scan)

    def test_unknown_operation_or_map_stays_open(self):
        root, scan, index = workspace(FIXED)
        self.addCleanup(shutil.rmtree, root)
        row, = intent_settlement.declared(DOC, scan)
        with tempfile.TemporaryDirectory() as out, patch.object(llbc_effects, "extract", return_value=_swap_ir(FIXED)):
            settle = intent_settlement.backend(index, ROOT, Path(out), scan)
            other = dict(row, predicate=dict(row["predicate"], operation="record_tracks_custody"))
            (left, code), = intent_drafts.settle([other], settle)
            self.assertEqual((left["status"], code), ("open", 3))
            self.assertIn("intent settlement: no settler for record_tracks_custody", left["diagnostics"])
            missing = dict(row, predicate=dict(row["predicate"], collection=dict(row["predicate"]["collection"],
                                                                                   field="DataKey::Other")))
            (left, code), = intent_drafts.settle([missing], settle)
            self.assertEqual((left["status"], code), ("open", 3))
            self.assertIn("intent settlement: declared map is not accessed by the endpoint", left["diagnostics"])


    def test_unreached_witness_fails_closed(self):
        root, scan, index = workspace(SIGN_FLIP)
        self.addCleanup(shutil.rmtree, root)
        row, = intent_settlement.declared(DOC, scan)
        with tempfile.TemporaryDirectory() as out, \
                patch.object(llbc_effects, "extract", return_value=_swap_ir(SIGN_FLIP)), \
                patch("srbl_core.map_drafts._unchecked_reachability", return_value=["guard `x > 0`"]):
            (left, code), = intent_drafts.settle([row], intent_settlement.backend(index, ROOT, Path(out), scan))
        self.assertEqual((left["status"], code), ("open", 3))
        self.assertIsNotNone(left["unchecked_counterexample"])
        self.assertNotIn("counterexample", left)
        self.assertTrue(any("counterexample not reached by native replay" in d
                            or "reachability unchecked" in d for d in left["diagnostics"]))


@unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
class Settlement(unittest.TestCase):
    def test_declared_and_provider_intent_settle_every_shape(self):
        expected = {"buggy": ("refuted_under_model", 1), "fixed": ("checked_under_model", 0),
                    "sign": ("refuted_under_model", 1), "dropped": ("refuted_under_model", 1)}
        for label, text in (("buggy", BUGGY), ("fixed", FIXED), ("sign", SIGN_FLIP), ("dropped", DROPPED)):
            root, scan, index = workspace(text)
            self.addCleanup(shutil.rmtree, root)
            with self.subTest(label=label), tempfile.TemporaryDirectory() as out, \
                    patch.object(llbc_effects, "extract", return_value=_swap_ir(text)):
                settle = intent_settlement.backend(index, ROOT, Path(out), scan)
                declared = intent_settlement.declared(DOC, scan)
                router = Router(Path(out, "queue"), provider="recorded", responses=[ANSWER], attempts=1)
                provider = intent_drafts.draft(scan, router, intent_drafts.analyses_for(scan, index))
                results = intent_drafts.settle(declared + provider, settle)
                (user, code), (reconcile, provider_code), (frame, frame_code) = results
                self.assertEqual((user["status"], code), expected[label])
                self.assertEqual((reconcile["status"], provider_code), expected[label])
                self.assertEqual((frame["status"], frame_code), ("checked_under_model", 0))
                self.assertEqual(reconcile["intent"], "provider:recorded")
                for row, _ in results:
                    self.assertEqual(row["replay"], "passed")
                    self.assertEqual(row["sha256"], fingerprint({k: v for k, v in row.items() if k != "sha256"}))
                    self.assertIn(intent_settlement.HOST, row["assumptions"])
                    report = Path(out, row["model_report"])
                    self.assertTrue(report.is_file())
                if label != "fixed":
                    args = user["counterexample"]["arguments"]
                    self.assertIn(user["counterexample"]["key"], (args["token_in"], args["token_out"]))
                if label == "buggy":
                    self.assertEqual(user["counterexample"]["aliases"], [["token_in", "token_out"]])


if __name__ == "__main__":
    unittest.main()
