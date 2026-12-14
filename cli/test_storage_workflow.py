"""Cross-check a dispatcher against the external interface and typed arithmetic."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.execution import CheckError, write_json
from srbl_core.storage_workflow import _binding


class WorkflowTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        artifact = self.root / "EndpointScan/Funs.lean"
        artifact.parent.mkdir()
        artifact.write_text("test")
        self.origin = dict(mode="native", artifact=str(artifact), origin="crate", dispatchers=["d"],
                           file="src/lib.rs", span={}, opaque_callees=[], unresolved_calls=0,
                           missing_function_ids=[], llbc_id=9, lean=["Cap.deposit"], rust="cap::deposit")
        self.ep = dict(name="deposit", evidence=[self.origin],
                       abi=dict(name="deposit", outputs=[], inputs=[
                           dict(name="user", type="address"), dict(name="amount", type="u128")]))
        self.method = dict(inputs=dict(user="Address", amount="u128"))

    def bind(self, op="Add", mode="Panic", role="credit", slots=False):
        stmts = [dict(BinaryOp=[{op: mode}]), dict(BinaryOp=[{"Add": "Panic"}])]
        write_json(self.root / "contract.llbc", dict(translated=dict(fun_decls=[
            None, dict(def_id=9, body=dict(Structured=stmts))])))
        with patch("srbl_core.storage_review.review", return_value={"status": "matched"}), \
                patch("srbl_core.slot_operands.review", return_value={"status": "matched"}):
            return _binding(self.ep, self.method, role, self.root / "src/lib.rs", self.root, {}, slots=slots)

    def test_operator_and_overflow_policy(self):
        self.assertEqual(self.bind()["arithmetic"], [{"Add": "Panic"}]*2)
        for args in [("Sub",), ("Add", "Wrap")]:
            with self.assertRaisesRegex(CheckError, "arithmetic"):
                self.bind(*args)

    def test_computed_initializer(self):
        self.method["effects"] = [dict(op="let", bind="a", value="amount+amount"),
                                  dict(op="set", field="total", value="(a+7)")]
        self.assertEqual(self.bind(role="init", slots=True)["arithmetic"], [{"Add": "Panic"}]*2)
        for args in [("Sub",), ("Add", "Wrap")]:
            with self.assertRaisesRegex(CheckError, "arithmetic"):
                self.bind(*args, role="init", slots=True)
        with self.assertRaisesRegex(CheckError, "arithmetic"):
            self.bind(role="init")

    def test_abi_order(self):
        self.ep["abi"]["inputs"].reverse()
        with self.assertRaisesRegex(CheckError, "interface"):
            self.bind()

    def test_unresolved_call(self):
        self.origin["unresolved_calls"] = 1
        with self.assertRaisesRegex(CheckError, "unresolved"):
            self.bind()
