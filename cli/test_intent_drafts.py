"""Provider intent is drafted from the interface alone and stays open until settled."""
from pathlib import Path
import shutil
import tempfile
import unittest

from srbl_core import intent_drafts, source_resolution
from srbl_core.execution import CheckError
from srbl_core.routing import Router
from test_map_drafts import FIXED

ABI = dict(name="swap", doc="Swap amount_in of token_in for amount_out of token_out.", outputs=[],
           inputs=[dict(name="token_in", type="address", doc=""), dict(name="amount_in", type="i128", doc=""),
                   dict(name="token_out", type="address", doc=""), dict(name="amount_out", type="i128", doc="")])
RECONCILE = dict(operation="storage_reconciliation", field="DataKey::Reserves", storage="persistent",
                 observations=[dict(key="token_in", amount="amount_in", sign=1),
                               dict(key="token_out", amount="amount_out", sign=-1)])
FRAME = dict(operation="storage_frame", field="DataKey::Reserves", storage="persistent",
             excluding=["token_in", "token_out"])
ANSWER = dict(intents=[dict(endpoint="swap", relations=[RECONCILE, FRAME])])


class IntentDrafts(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, tmp)
        self.tmp = Path(tmp)
        Path(tmp, "lib.rs").write_text(FIXED)
        package = dict(status="discovered", endpoints=[dict(name="swap", abi=ABI)], project=dict(source="lib.rs"))
        self.scan = dict(workspace=tmp, status="completed", packages=dict(p=package))
        self.index = dict(resolved=source_resolution.resolve(self.scan))
        self.analyses = intent_drafts.analyses_for(self.scan, self.index)

    def router(self, *answers):
        return Router(self.tmp / "queue", provider="recorded", responses=list(answers), attempts=1)

    def test_packet_has_interface_only(self):
        packet = intent_drafts.catalogue(self.scan, "p", self.analyses["p"], design="Reserves track pool balances.")
        self.assertEqual(packet["storage"], [dict(field="DataKey::Reserves", storage="persistent",
                                                  type="Map<Address,i128>")])
        self.assertEqual(packet["endpoints"][0]["doc"], ABI["doc"])
        self.assertEqual(packet["design"], "Reserves track pool balances.")
        text = str(packet)
        for leak in ("reserves.get", "unwrap_or", "bal_in", "store.set", "fn swap", "effects"):
            self.assertNotIn(leak, text)

    def test_validation_stays_inside_the_interface(self):
        packet = intent_drafts.catalogue(self.scan, "p", self.analyses["p"])
        self.assertEqual(len(intent_drafts.validate(ANSWER, packet)), 2)
        self.assertEqual(intent_drafts.validate(dict(intents=[]), packet), [])
        bad_relations = (dict(RECONCILE, field="DataKey::Other"),
                         dict(RECONCILE, observations=[dict(key="amount_in", amount="amount_in", sign=1)]),
                         dict(RECONCILE, observations=[dict(key="token_in", amount="token_out", sign=1)]),
                         dict(RECONCILE, observations=[dict(key="token_in", amount="amount_in", sign=2)]),
                         dict(RECONCILE, observations=[dict(key="token_in", amount="amount_in", sign=True)]),
                         dict(FRAME, excluding=["token_in", "token_in"]), dict(FRAME, operation="balance"),
                         dict(RECONCILE, extra=1))
        for rel in bad_relations:
            with self.subTest(rel=rel), self.assertRaises(CheckError):
                intent_drafts.validate(dict(intents=[dict(endpoint="swap", relations=[rel])]), packet)
        for answer in (dict(intents=[dict(endpoint="other", relations=[RECONCILE])]),
                       dict(intents=[dict(endpoint="swap", relations=[])]), dict(intents=[], note="x"),
                       dict(intents=[dict(endpoint="swap", relations=[FRAME])] * 2)):
            with self.subTest(answer=answer), self.assertRaises(CheckError):
                intent_drafts.validate(answer, packet)

    def test_drafted_rows_are_locked_provider_intent_and_replay(self):
        router = self.router(ANSWER)
        rows = intent_drafts.draft(self.scan, router, self.analyses)
        self.assertEqual([r["id"] for r in rows], ["intent-p-swap-1", "intent-p-swap-2"])
        reconcile, frame = rows
        self.assertEqual((reconcile["intent"], reconcile["source"], reconcile["locked"]),
                         ("provider:recorded", "provider_intent", True))
        self.assertEqual(reconcile["predicate"]["observations"], RECONCILE["observations"])
        self.assertEqual(reconcile["predicate"]["collection"]["value_type"], "i128")
        self.assertEqual(frame["predicate"]["relation"]["excluding"], ["token_in", "token_out"])
        self.assertEqual(reconcile["provenance"]["provider"], "recorded")
        self.assertEqual(reconcile["status"], "open")
        self.assertIn(intent_drafts.PENDING, reconcile["diagnostics"])
        event, = router.summary()["events"]
        self.assertEqual(event["stage"], "intent")
        self.assertEqual(rows, intent_drafts.draft(self.scan, Router(self.tmp / "queue"), self.analyses))
        self.assertEqual([code for _, code in intent_drafts.settle(rows)], [3, 3])

    def test_rejected_answer_is_an_open_row(self):
        row, = intent_drafts.draft(self.scan, self.router(dict(intents=[dict(endpoint="swap", relations=[])])),
                                   self.analyses)
        self.assertEqual((row["status"], row["intent"], row["entrypoints"]), ("open", "open", []))
        self.assertTrue(row["diagnostics"][0].startswith("provider intent:"))

    def test_settlement_hook(self):
        rows = intent_drafts.draft(self.scan, self.router(ANSWER), self.analyses)
        witness = dict(arguments=dict(token_in=1, amount_in=3, token_out=1, amount_out=5), key=1)

        def backend(row):
            if row["predicate"]["operation"] == "storage_frame":
                return dict(status="checked_under_model", replay="passed", receipt="r" * 64,
                            theorem_types={"T.claim": "s" * 64}, model_report="m.json")
            return dict(status="refuted_under_model", replay="passed", counterexample=witness,
                        receipt="q" * 64, theorem_types={"U.claim": "t" * 64}, model_report="n.json")
        (refuted, one), (checked, zero) = intent_drafts.settle(rows, backend)
        self.assertEqual((one, zero), (1, 0))
        self.assertEqual(refuted["counterexample"], witness)
        self.assertEqual((refuted["proof"], checked["status"]), ("refuted_under_model", "checked_under_model"))
        self.assertNotIn(intent_drafts.PENDING, refuted["diagnostics"])
        self.assertEqual(refuted["intent"], "provider:recorded")
        (row, code), _ = intent_drafts.settle(rows, lambda row: (_ for _ in ()).throw(CheckError("unsupported")))
        self.assertEqual((row["status"], code), ("open", 3))
        self.assertIn("provider intent settlement: unsupported", row["diagnostics"])


if __name__ == "__main__":
    unittest.main()
