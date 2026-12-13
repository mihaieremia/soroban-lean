"""Portable controls for Comet model-to-method bridges."""
from hashlib import sha256
import unittest
from unittest.mock import patch

from srbl_core import comet_bridge as bridge, reviewed_claims, reviewed_replay
from srbl_core.execution import CheckError


class CometBridge(unittest.TestCase):
    def test_exact_model_and_method_present(self):
        target = "factory::init"
        model = dict(statement="∀ n : Nat, n = n", proof="by intro n; rfl", scope="model",
                     prelude="def modelTest := 0", bindings={}, assumptions=["typed"], coverage="model")
        old = {"sha256": "a"*64}
        with patch.object(reviewed_claims, "models", return_value=[model]), \
                patch.object(reviewed_claims, "freeze", return_value=old), \
                patch.object(bridge, "_initialization", return_value=("import Aeneas", {}, ["SDK"])):
            item, = bridge.candidates({}, target, {"entrypoints": [target]}, {})
        self.assertEqual(item["scope"], "conditional")
        self.assertEqual(item["bindings"]["frozen_model_sha256"], old["sha256"])
        self.assertEqual(item["bindings"]["prelude_sha256"], sha256(item["prelude"].encode()).hexdigest())
        self.assertIn(model["statement"], item["statement"])
        self.assertIn("Factory.init e v", item["statement"])
        self.assertIn("insertFresh old v", item["statement"])
        self.assertIn("call_logic.factory.execute_init", item["proof"])
        reviewed_replay._render(dict(prelude=item["prelude"], statements={item["name"]: item["statement"]},
                                     proofs={item["name"]: item["proof"]}))

    def test_missing_model_never_compiles(self):
        for target in (*bridge._TEMPLATES, *bridge._LOOKUPS):
            with self.subTest(target=target), patch.object(reviewed_claims, "models", return_value=[]):
                self.assertEqual(bridge.candidates({}, target, {"entrypoints": [target]}, {}), [])
                self.assertEqual(bridge.candidates({}, target, {"entrypoints": ["other"]}, {}), [])

    def test_wrong_lean_root_rejected(self):
        for target in bridge._LOOKUPS:
            with self.assertRaisesRegex(CheckError, "lookup root"):
                bridge._lookup(target, "other.method")

    def test_factory_rejects_ambiguous_retry(self):
        attempt = {"mode": "native", "endpoint": "init"}
        with self.assertRaisesRegex(CheckError, "unique factory"):
            bridge._initialization({"packages": {"factory": {"attempts": [attempt, attempt]}}}, {})

    def test_swap_uses_returned_amount_and_price(self):
        self.assertIn("ok (paid, price)", bridge._SWAP)
        self.assertIn("SrblProjection.swap outAmt.val maxIn.val cap.val paid.val price.val", bridge._SWAP)
        self.assertIn("execute_swap_exact_amount_out", bridge._SWAP_PROOF)
