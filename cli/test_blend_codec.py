"""Portable controls for the pinned, conditional Blend codec projections."""
import unittest
from unittest.mock import patch

from srbl_core import blend_codec as codec
from srbl_core.execution import CheckError


class BlendCodec(unittest.TestCase):
    def test_scoped_to_codec_attempts(self):
        for target in ["pool::unrecognized", "contracts::get_config", "pool::get_auction"]:
            self.assertEqual(codec.candidates({}, target, {}, {"codec_translation": {}}), [])
        self.assertEqual(codec.candidates({}, "pool::get_config", {}, {}), [])

    def test_changed_target_and_missing_extraction(self):
        endpoint = {"codec_translation": {}}
        with self.assertRaisesRegex(CheckError, "different Blend codec record"):
            codec.candidates({}, "pool::get_config", {"entrypoints": ["pool::get_positions"]}, endpoint)
        with self.assertRaisesRegex(CheckError, "missing or ambiguous"):
            codec._checked_modules({"packages": {"pool": {"attempts": []}}}, "pool::get_config", endpoint)

    def test_conditional_and_pinned_model(self):
        target = "pool::get_config"
        template = dict(prelude="", assumptions=[], bindings={})
        model = dict(statement="a", assumptions=[], scope="model", coverage="b", bindings={})
        with patch.object(codec, "prepare", return_value=template), \
                patch("srbl_core.reviewed_claims.models", return_value=[model]), \
                patch("srbl_core.reviewed_claims.freeze", return_value={"sha256": "a"*64}):
            candidate, = codec.candidates({}, target, {"entrypoints": [target]},
                                          {"codec_translation": {"lean": "pool.get_config"}})
        self.assertEqual(candidate["scope"], "conditional")
        self.assertEqual(candidate["bindings"]["frozen_model_sha256"], "a"*64)
        self.assertIn("pool.get_config", candidate["statement"])
        self.assertIn("storage.get_pool_config", candidate["proof"])

    def test_getters_use_typed_laws_and_absence(self):
        for target, (typ, helper) in codec._READS.items():
            statement, proof, _ = codec._getter(target, "example")
            self.assertIn(f"SrblCodec.Codec {typ}", statement)
            self.assertIn(".try_from_val e (codec.encode value)", statement)
            self.assertIn(" = ok none → ", statement)
            self.assertIn("codec.roundtrip value", proof)
            self.assertIn("storage." + helper, proof)
            if target != "pool::get_config":
                self.assertIn(".Persistent.extend_ttl", statement)

    def test_cancellation_and_status_conditions(self):
        statement, proof, _ = codec._cancel("example")
        self.assertLess(statement.index("require_auth"), statement.index("Temporary.remove"))
        self.assertIn("storage.del_queued_reserve_set", proof)
        for target in codec._STATUS:
            statement, proof, _ = codec._status(target, "example")
            self.assertIn("Instance.set", statement)
            self.assertIn("storage.set_pool_config", proof)
            self.assertIn("Client.pool_data", statement)

    def test_literal_proof_terms_outside_frozen_status(self):
        for target in codec._STATUS:
            with patch.object(codec, "prepare", return_value=dict(prelude="", assumptions=[], bindings={})):
                item, = codec.candidates({}, target, {"entrypoints": [target]},
                                         {"codec_translation": {"lean": "pool.example"}})
            self.assertNotIn("#u32", item["statement"])
            self.assertNotIn("#i128", item["statement"])
            self.assertIn("def BlendCodec.", item["prelude"])
            self.assertEqual(item["bindings"]["prelude_sha256"], codec.blend_proofs._hash(item["prelude"]))
