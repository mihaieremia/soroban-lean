"""Portable controls for Comet's conditional SDK conversion projections."""
from unittest.mock import patch
import unittest

from srbl_core import comet_codec as cc
from srbl_core.execution import CheckError


def _conversion(direction, name):
    return dict(direction=direction, function=name, lean_type="c_pool.storage_types.Record")


class CometCodec(unittest.TestCase):
    def test_roundtrip_conjuncts_preserve_the_original_property(self):
        equations = [_conversion("encode", "as_val"), _conversion("decode", "as_record")]
        original = "∀ x : Nat, x = x"
        claim, proof = cc.with_codec(equations, original, "by\n  intro x\n  rfl")
        self.assertIn("as_val env x = ok (.Ok raw)", claim)
        self.assertIn("as_record env (codec.encode x) = ok (.Ok x)", claim)
        self.assertIn("codec.decode raw = some x", claim)
        self.assertEqual(claim.count(") ∧\n("), 2)
        self.assertTrue(claim.endswith(f"({original}))"))
        self.assertEqual(proof.count("codec.roundtrip"), 2)

    def test_refuse_missing_conversion_and_bad_direction(self):
        for rows in ([], [_conversion("other", "unknown")]):
            with self.assertRaises(CheckError):
                cc.with_codec(rows, "True", "by\n  trivial")

    def test_only_exact_package_and_conditional_translation(self):
        self.assertEqual(cc.candidates({}, "an_example::balance", {}, {"codec_translation": True}), [])
        self.assertEqual(cc.candidates({}, "contracts::balance", {}, {"translation": "translated"}), [])
        with self.assertRaisesRegex(CheckError, "conditional Comet"):
            cc.bind({}, "contracts::balance", {"codec_translation": {"status": "generated"}})

    def test_pin_covers_abi_source_closure_and_modules(self):
        ep = dict(abi_sha256="abi", source={"method_sha256": "body"}, closure={"sha256": "graph"})
        modules = dict(funs_sha256="funs")
        identity = cc._pin(ep, modules)
        for key in ep:
            self.assertNotEqual(identity, cc._pin(dict(ep, **{key: {"sha256": "changed"}}), modules))
        self.assertNotEqual(identity, cc._pin(ep, dict(funs_sha256="changed")))

    def test_all_equations_keep_method_scope_and_omit_provider_text(self):
        for name in cc._BUILDERS:
            target = "contracts::" + name
            endpoint = dict(codec_translation=dict(lean="contracts.Real." + name))
            record = dict(entrypoints=[target], description="PROVIDER_TEXT")
            with patch.object(cc, "_bind", return_value=("gen", {}, ["assumed"],
                                                       [_conversion("encode", "try_from_val")])):
                row, = cc.candidates({}, target, record, endpoint)
            self.assertEqual(row["scope"], "conditional")
            self.assertIn(endpoint["codec_translation"]["lean"] + " e", row["statement"])
            self.assertNotIn("PROVIDER_TEXT", repr(row))
            self.assertNotIn("frozen_model_sha256", row["bindings"])

    def test_external_types_and_bool_resolution(self):
        prelude = cc._interface("axiom example.Map (K : Type _) (V : Type _) : Type\n",
                                "namespace contracts\nend contracts",
                                "open contracts\naxiom val.foo : Bool → val.Bool\n\n",
                                "noncomputable section\nnamespace contracts\nend contracts")
        self.assertIn("token : Nat → example.Map K V", prelude)
        self.assertIn("_root_.Bool → val.Bool", prelude)
        self.assertNotIn("axiom ", prelude)
