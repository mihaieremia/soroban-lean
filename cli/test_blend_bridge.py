"""Portable controls for the conditional Blend refinements."""
from copy import deepcopy
import unittest
from unittest.mock import patch

from srbl_core import blend_bridge as bridge, reviewed_claims, reviewed_replay
from srbl_core.execution import CheckError


class Bridge(unittest.TestCase):
    def test_exact_singleton_mapping(self):
        for target in bridge._CASES:
            with self.subTest(target=target), self.assertRaises(CheckError):
                bridge.candidates({}, target, {"entrypoints": ["pool::unrelated"]}, {})
        self.assertEqual(bridge.candidates({}, "pool::unrelated", {}, {}), [])

    def test_unmatched_record_never_loads_extractions(self):
        for target in bridge._CASES:
            self.assertEqual(bridge.candidates({}, target, dict(entrypoints=[target]), {}), [])

    def test_model_preserved_and_used_under_conditional_scope(self):
        for target in bridge._CASES:
            key = target.split("::")[-1]
            _, _, _, _, _, prop, tactic, _ = reviewed_claims._CASES[key]
            model = dict(statement=prop, proof=tactic, scope="model", prelude=reviewed_claims._PRELUDE,
                         assumptions=["A"], bindings={"x": "1"*64}, coverage="projection")
            original = deepcopy(model)
            base = dict(bindings=dict(llbc_sha256="2"*64, funs_sha256="3"*64),
                        prelude="import Aeneas", assumptions=["conditional code generation"])
            with self.subTest(target=target), patch.object(reviewed_claims, "freeze",
                                                         return_value={"sha256": "4"*64}) as freeze:
                job = bridge._compose(target, {}, {}, model, base)
                freeze.assert_called_once_with({}, {}, statement=prop, scope="model", assumptions=["A"],
                                               bindings={"x": "1"*64}, coverage="projection")
                self.assertEqual(original, model)
                self.assertEqual(job["scope"], "conditional")
                self.assertEqual(job["bindings"]["frozen_model_sha256"], "4"*64)
                self.assertEqual(job["bindings"]["llbc_sha256"], "2"*64)
                self.assertIn(prop, job["proof"])
                self.assertGreaterEqual(job["proof"].count("model"), 2)
                self.assertIn(key, job["statement"])
                name = job["name"]
                reviewed_replay._render(dict(prelude=job["prelude"], statements={name: job["statement"]},
                                             proofs={name: job["proof"]}))

    def test_conditional_rejection_requires_local_helper_contract(self):
        for target in bridge._BOUNDARY:
            statement, proof, _ = bridge._CASES[target]()
            self.assertEqual(statement.count("= fail panic"), 2)
            self.assertIn("storage.extend_instance e = ok ()", statement)
            self.assertIn("have rejected := helper", proof)
            self.assertIn("bind_fail", proof)

    def test_changed_wrapper_receipt_rejected(self):
        scan = {"packages": {"pool": {"wasm": {"path": "/tmp/output/scan/pool/test.wasm"}}}}
        with patch.object(bridge, "read", return_value={"translations": {"update_pool": {}}}):
            with self.assertRaisesRegex(CheckError, "changed conditional translation"):
                bridge._prepare(scan, "pool::update_pool", {"boundary_translation": {"status": "conditional"}})
