"""Portable controls for the explicitly conditional Blend batch projections."""
from unittest import TestCase
from unittest.mock import patch

from srbl_core import blend_calls as calls
from srbl_core.execution import CheckError


class BlendCalls(TestCase):
    def test_inventory_and_no_generic_fallback(self):
        targets = {f"{p}::{n}" for p, names in calls._METHODS.items() for n in names}
        self.assertEqual(len(targets), 19)
        self.assertEqual(targets, set(calls._PINS))
        self.assertEqual(calls.candidates({}, "pool::deposit", {}, {"boundary_translation": {}}), [])
        self.assertEqual(calls.candidates({}, "pool::get_config", {}, {"translation": "translated"}), [])
        self.assertEqual(set(calls._NATIVE_PINS), targets)

    def test_native_restatement_requires_exact_binding(self):
        bindings = dict(zip(calls.blend_proofs._HASHES, "abcd"))
        native = ("", "", "", ""), bindings, {}, None, "pool.contract.PoolContract.Insts.PoolContractPool.claim"
        endpoint = dict(translation="translated", abi_sha256="0" * 64, source={}, closure={})
        with patch.object(calls.blend_proofs, "native", return_value=native):
            with self.assertRaisesRegex(CheckError, "different native Blend binding"):
                calls.candidates({}, "pool::claim", {}, endpoint)
        for package, names in calls._METHODS.items():
            for name in names:
                _, checks, result, coverage, _ = calls._law(package, name)
                self.assertIn("storage.extend_instance e = ok ()", checks)
                self.assertTrue(result and coverage)
                self.assertNotIn(calls._PREFIX[package], result)

    def test_deposit_distinguishes_input_amount_and_output(self):
        _, checks, result, _, _ = calls._law("backstop", "deposit")
        self.assertIn("backstop.deposit.execute_deposit e «from» pool_address amount = ok quantity", checks)
        self.assertIn("events.BackstopEvents.deposit e pool_address «from» amount quantity = ok ()", checks)
        self.assertEqual(result, "ok quantity")

    def test_event_projection(self):
        _, checks, result, _, _ = calls._law("backstop", "gulp_emissions")
        self.assertIn("events.BackstopEvents.gulp_emissions e pool b p = ok ()", checks)
        self.assertEqual(result, "ok p")
        _, checks, result, _, _ = calls._law("backstop", "queue_withdrawal")
        self.assertIn("quantity.exp", checks[-1])
        self.assertEqual(result, "ok quantity")

    def test_authorization_and_allowance(self):
        for name, flag in [("submit", "false"), ("submit_with_allowance", "true")]:
            _, checks, result, _, _ = calls._law("pool", name)
            self.assertEqual(checks[1], "soroban_sdk.address.Address.require_auth spender = ok ()")
            self.assertIn("different = true → soroban_sdk.address.Address.require_auth «from»", checks[-1])
            self.assertEqual(result, "pool.submit.execute_submit e «from» spender «to» requests " + flag)
        self.assertIn("storage.get_admin e = ok admin", calls._law("pool", "set_emissions_config")[1])

    def test_only_exact_declaration_and_conditional_scope(self):
        fn = calls._PREFIX["pool"] + "bad_debt"
        method = f"def {fn} (e : soroban_sdk.env.Env) (user : soroban_sdk.address.Address) : Result Unit := do\n  storage.extend_instance e\n  pool.bad_debt.bad_debt e user"
        with self.assertRaises(CheckError):
            calls._definition(method + "\n\n" + method, fn)
        with self.assertRaises(CheckError):
            calls._definition(method.replace(fn, fn + "_suffix"), fn)
        with patch.object(calls.blend_codec, "interface", side_effect=lambda *modules: modules[-1]):
            candidate = calls._projection("pool", "bad_debt", ["", "", "", method])
        self.assertIn(method, candidate["prelude"])
        self.assertEqual(candidate["scope"], "conditional")
        self.assertTrue(candidate["statement"].startswith("∀ [host : SDK]"))

    def test_different_abi_is_rejected_before_loading_artifacts(self):
        target = "pool::bad_debt"
        row = dict(name="bad_debt", abi={"name": "bad_debt"})
        scan = dict(packages={"pool": {"endpoints": [row]}})
        endpoint = dict(closure={"root": {}}, boundary_translation={}, abi_sha256="0" * 64)
        with self.assertRaisesRegex(CheckError, "different helper boundary"):
            calls.candidates(scan, target, {"entrypoints": [target]}, endpoint)
