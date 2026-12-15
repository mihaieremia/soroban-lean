"""Model scope and evidence controls in mixed source sessions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from srbl_core import hybrid_models
from srbl_core.execution import CheckError


class ModelChecks(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.scan = dict(workspace=str(self.root), packages={"p": dict(wasm={"sha256": "a"*64})},
                         lockfile={"after_sha256": "b"*64})
        self.transfer = dict(kind="transfer", endpoint="move", package="p", id="move-balances")
        self.storage = dict(format="srbl-slots-v1", id="bounds")
        self.plan = dict(format="srbl-hybrid-spec-v1", stateful=[self.transfer])

    def test_explicit_and_implicit_scope(self):
        source, items = hybrid_models.split(self.storage, self.scan)
        self.assertIsNone(source)
        self.assertEqual(items[0]["package"], "p")
        self.scan["packages"]["q"] = {}
        with self.assertRaises(CheckError):
            hybrid_models.split(self.storage, self.scan)
        spec = dict(format="srbl-spec-v1", properties=[])
        self.assertEqual(hybrid_models.split(dict(self.plan, source=spec), self.scan), (spec, [self.transfer]))

    def test_unknown_obligations_stay_out_of_accepted_set(self):
        for bad in (dict(self.transfer, kind="update"), dict(self.transfer, package="other"),
                    dict(self.transfer, ignore_failure=True), dict(self.transfer, id="")):
            with self.subTest(bad=bad), self.assertRaises(CheckError):
                hybrid_models.split(dict(self.plan, stateful=[bad]), self.scan)
        with self.assertRaises(CheckError):
            hybrid_models.split(dict(self.plan, stateful=[self.transfer]*2), self.scan)

    def test_replay_required_for_transfer(self):
        candidate = dict(status="checked_under_model", sha256="a"*64, exit_code=0,
                         theorem_types={"law": "c"*64})
        with patch.object(hybrid_models.transfer, "check", return_value=candidate):
            result, code = hybrid_models.verify(self.transfer, self.scan, self.root, self.root / "trial")
        self.assertEqual((result["status"], code), ("open", 3))

    def test_refutation_keeps_model_scope(self):
        _, items = hybrid_models.split(self.storage, self.scan)
        witness = dict(initializer="init")
        candidate = dict(status="refuted_under_model", sha256="a"*64, exit_code=1, replay="passed",
                         theorem_types={"refuted": "c"*64}, counterexample=witness, bindings={"init": {}})
        with patch.object(hybrid_models.storage_workflow, "verify", return_value=candidate):
            result, code = hybrid_models.verify(items[0], self.scan, self.root, self.root / "trial")
        self.assertEqual(code, 1)
        self.assertEqual(result["status"], "refuted_under_model")
        self.assertEqual(result["counterexample"], witness)
        self.assertEqual(result["entrypoints"], ["p::init"])
        self.assertEqual(result["correspondence"], "open")
