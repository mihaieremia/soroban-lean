"""Portable controls for the five conditional recovered Blend projections."""
import unittest
from unittest.mock import patch

from srbl_core import blend_helpers as helpers
from srbl_core.execution import CheckError


class Helpers(unittest.TestCase):
    def test_strict_scope(self):
        for target in ["pool::unrecognized", "backstop::gulp", "contracts::get_reserve"]:
            self.assertEqual(helpers.candidates({}, target, {}, {"boundary_translation": {}}), [])
        self.assertEqual(helpers.candidates({}, "pool::gulp", {}, {}), [])

    def test_reject_unbound_record(self):
        with self.assertRaisesRegex(CheckError, "different Blend claim endpoint"):
            helpers.candidates({}, "pool::gulp", dict(entrypoints=["pool::get_reserve"]),
                               dict(boundary_translation={}))

    def test_changed_lean_module_rejected(self):
        with patch.object(helpers, "_recover", return_value=("different", {})):
            with self.assertRaisesRegex(CheckError, "different generated Blend Lean modules"):
                helpers.candidates({}, "pool::get_reserve", dict(entrypoints=["pool::get_reserve"]),
                                   dict(boundary_translation={}))

    def test_all_recoveries_are_conditional(self):
        self.assertEqual(set(helpers._PINS), set(helpers._PRELUDES))
        for target in helpers._PINS:
            record = dict(entrypoints=[target])
            endpoint = dict(boundary_translation={})
            with patch.object(helpers, "_recover", return_value=("mock", {})), \
                    patch.object(helpers, "_hash", return_value=helpers._PRELUDES[target]):
                item, = helpers.candidates({}, target, record, endpoint)
            self.assertEqual(item["scope"], "conditional")
            self.assertIn("PoolContract.", item["statement"])
            self.assertIn("panic successor", item["assumptions"][0])
            self.assertNotIn("frozen_model_sha256", item["bindings"])

    def test_reviewer_binding_is_explicit(self):
        target = "pool::queue_set_reserve"
        model = {k: "test" for k in ("statement", "assumptions", "scope", "coverage", "bindings")}
        with patch.object(helpers, "_recover", return_value=("mock", {})), \
                patch.object(helpers, "_hash", return_value=helpers._PRELUDES[target]), \
                patch.object(helpers.reviewed_claims, "models", return_value=[model]), \
                patch.object(helpers.reviewed_claims, "freeze", return_value={"sha256": "1"*64}):
            item, = helpers.candidates({}, target, dict(entrypoints=[target]), dict(boundary_translation={}))
        self.assertEqual(item["bindings"]["frozen_model_sha256"], "1"*64)
        self.assertEqual(item["scope"], "conditional")
