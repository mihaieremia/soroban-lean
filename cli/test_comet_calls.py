"""Portable controls for Comet's conditional wrapper projections."""
import unittest

from srbl_core import comet_calls as calls
from srbl_core.execution import CheckError


class CometCalls(unittest.TestCase):
    def test_candidate_scope(self):
        for target in ("contracts::gulp", "contracts::swap_exact_amount_out", "other::join_pool"):
            self.assertEqual(calls.candidates({}, target, {}, {"boundary_translation": {"batch": 1}}), [])
        self.assertEqual(calls.candidates({}, "contracts::init", {}, {}), [])

    def test_changed_module_rejected_before_render(self):
        with self.assertRaisesRegex(CheckError, "different Comet boundary modules"):
            calls._prelude(["arbitrary" for _ in calls._FILES])

    def test_ambiguous_dispatch_not_bound(self):
        target = "contracts::join_pool"
        endpoint = dict(boundary_translation=dict(status="conditional", root="contracts." + calls._method("init")))
        with self.assertRaisesRegex(CheckError, "unbound Comet conditional method"):
            calls.candidates({}, target, dict(entrypoints=[target]), endpoint)

    def test_pool_propagation_preserves_arguments_and_authorizer(self):
        self.assertEqual(len(calls._POOL), 7)
        for name, args in calls._POOL.items():
            statement, proof, _ = calls._projection(name)
            with self.subTest(name=name):
                signer = "controller" if name == "init" else "user"
                self.assertIn(f"require_auth {signer} = ok ()", statement)
                self.assertIn("extend_ttl i CometCalls.threshold CometCalls.bump = ok ()", statement)
                self.assertIn(f"{calls._method(name)} {args} =", statement)
                self.assertTrue(statement.endswith(f"execute_{name} {args}"))
                self.assertIn("CometCalls.calc.1", proof)
                self.assertIn("CometCalls.calc.2", proof)

    def test_token_sequences(self):
        transfer, _, _ = calls._projection("transfer_from")
        burn, _, _ = calls._projection("burn_from")
        for statement in (transfer, burn):
            self.assertIn("spend_allowance e src spender amount = ok ()", statement)
            self.assertIn("spend_balance e src amount = ok ()", statement)
        self.assertIn("receive_balance e dst amount = ok ()", transfer)
        self.assertTrue(transfer.endswith("Events.transfer ev src dst amount"))
        self.assertIn("Events.burn ev src amount = ok ()", burn)
        self.assertIn("(total - amount) = ok remaining", burn)
        self.assertTrue(burn.endswith("put_total_shares e remaining"))
