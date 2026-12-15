"""Portable controls for conditional Comet panic and helper recovery."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import comet_helpers as ch, reviewed_replay
from srbl_core.execution import CheckError


class CometHelpers(unittest.TestCase):
    def test_limit_to_boundaries_and_supported_methods(self):
        for target in ("contracts::bad", "factory::gulp", "contracts::allowance"):
            self.assertEqual(ch.candidates({}, target, {}, {"boundary_translation": True}), [])
        self.assertEqual(ch.candidates({}, "contracts::gulp", {}, {}), [])
        with self.assertRaisesRegex(CheckError, "different Comet record"):
            ch.candidates({}, "contracts::gulp", {"entrypoints": ["contracts::init"]},
                          {"boundary_translation": True})

    def test_no_source_credit_for_regenerated_helpers(self):
        target = "contracts::join_pool"
        with patch.object(ch, "_bind", return_value=({}, {})), patch.object(ch, "_interface", return_value=""):
            job, = ch.candidates({}, target, {"entrypoints": [target]}, {"boundary_translation": True})
        self.assertEqual(job["scope"], "conditional")
        self.assertIn("panic successor", job["assumptions"][0])
        self.assertIn("read_freeze e = ok true", job["statement"])
        self.assertIn("execute_join_pool", job["proof"])

    def test_all_typed_templates_have_proof_and_frozen_claim(self):
        self.assertEqual(set(ch._PINS), {"gulp", "init"} | ch._FROZEN | ch._TOKEN | ch._WITHDRAW)
        for name in sorted(set(ch._PINS) - {"gulp"}):
            with self.subTest(name=name):
                template = ch._token(name) if name in ch._TOKEN else ch._pool(name)
                label = template["name"]
                frozen, checked = reviewed_replay._render(dict(
                    prelude="", statements={label: template["statement"]}, proofs={label: template["proof"]}))
                self.assertIn("CometPoolContract.", frozen)
                self.assertIn("require_auth", frozen)
                self.assertIn("Instance.extend_ttl", checked)
                self.assertIn("." + name + " e ", frozen)
                if name in ch._TOKEN:
                    self.assertIn("write_allowance e owner spender left a.expiration_ledger", frozen)
                    self.assertIn("spend_allowance", checked)

    def test_reject_changed_wrapper_and_missing_helpers(self):
        endpoint = dict(boundary_translation=dict(root="contracts.M.f", rust="contracts::f",
                                                   file="lib.rs", span={"beg": 1}),
                        closure=dict(helpers=[dict(path="contracts::g", file="lib.rs", span={"beg": 2})]))
        body = "def M.f : Nat := 1"
        link = dict(path="contracts::f", local=True, body_available=True, file="lib.rs",
                    span={"beg": 1}, lean_candidates=["contracts.M.f"])
        with tempfile.TemporaryDirectory() as tmp, patch("srbl_core.extraction.link_sources", return_value=[link]):
            llbc = Path(tmp) / "contract.llbc"
            with self.assertRaisesRegex(CheckError, "differs from boundary"):
                ch._verify_links(llbc, {"Funs.lean": body}, endpoint, body.replace("1", "2"))
            with self.assertRaisesRegex(CheckError, "unresolved recovered helper"):
                ch._verify_links(llbc, {"Funs.lean": body}, endpoint, body)

    def test_gulp_requires_real_record_and_closure(self):
        with self.assertRaisesRegex(CheckError, "concrete record"):
            ch._slice({"Types.lean": "", "Funs.lean": ""})
        with self.assertRaisesRegex(CheckError, "callback dictionary"):
            ch._slice({"Types.lean": "structure c_pool.storage_types.Record where\n  amount : Int",
                       "Funs.lean": "\n".join(f"def {name} := 0" for name in ch._NAMES)})
