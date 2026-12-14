"""Proof selection for validated integer record expressions."""
import unittest
from srbl_core.record_values import sufficient


class AffineInputs(unittest.TestCase):
    def setUp(self):
        self.x = {"field": {"storage": "row", "field": "x"}}
        self.y = {"field": {"storage": "row", "field": "y"}}
        self.writer = dict(record_fields=[dict(name=name, index=i, source="u32")
                                          for i, name in enumerate(("x", "y"))])

    def selected(self, expr):
        return sufficient(self.writer, expr, {})

    def test_aliases_follow_rust_input_slots(self):
        equality = {"eq": [{"sub": [self.x, self.y]}, 0]}
        self.assertFalse(self.selected(equality))
        self.writer["record_fields"][1]["index"] = 0
        self.assertTrue(self.selected(equality))

    def test_negative_scaling_and_cancellation(self):
        delta = {"add": [{"mul": [-2, self.x]}, {"add": [self.x, self.y]}]}
        self.assertTrue(self.selected({"ge": [delta, 1 - 2**32]}))
        self.assertFalse(self.selected({"ge": [delta, 2 - 2**32]}))
        self.assertTrue(self.selected({"not": {"gt": [delta, 2**32 - 1]}}))

    def test_signed_and_nested_products(self):
        product = {"mul": [self.x, self.y]}
        top = 2**32 - 1
        self.assertTrue(self.selected({"le": [product, top**2]}))
        self.assertFalse(self.selected({"le": [product, top**2 - 1]}))
        self.writer["record_fields"][0]["source"] = "i32"
        self.assertTrue(self.selected({"ge": [product, -(2**31)*top]}))
        self.assertFalse(self.selected({"ge": [product, -(2**31)*top + 1]}))
        nested = {"mul": [product, self.y]}
        self.assertTrue(self.selected({"ge": [nested, -(2**31)*top**2]}))
        self.assertFalse(self.selected({"ge": [nested, -(2**31)*top**2 + 1]}))

    def test_boolean_polarity(self):
        possible = {"eq": [self.x, 3]}
        impossible = {"lt": [self.y, 0]}
        self.assertTrue(self.selected({"implies": [impossible, possible]}))
        self.assertFalse(self.selected({"implies": [possible, impossible]}))
        self.assertFalse(self.selected({"not": {"or": [possible, impossible]}}))
        self.assertTrue(self.selected({"not": {"and": [possible, impossible]}}))
