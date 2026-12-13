"""Domain, argument and type checks for quantified design requirements."""
import unittest

from srbl_core.design import _rule
from srbl_core.execution import CheckError


def abi(*names, ty="u32"):
    return dict(inputs=[dict(name=n, type=ty) for n in names], outputs=[ty])


class Quantified(unittest.TestCase):
    def test_exact_domain(self):
        args = abi("count", "unit")
        claim = "Whenever count times unit plus 17 fits in u32, succeed and return count times unit plus 17."
        self.assertEqual(_rule(claim, args, "bill"), dict(operation="expr", formula="add(mul(x,y),17)"))
        for bad in [claim.replace("17", "18", 1), claim.replace("17", "4294967296"),
                    claim + " Except zero.", claim.replace("count", "total"),
                    claim.replace("u32", "u64"), claim.replace("times", "minus")]:
            with self.subTest(bad=bad), self.assertRaises(CheckError):
                _rule(bad, args, "bill")

    def test_guarded_delta(self):
        args = abi("before", "after")
        prefix = "For all before and after, succeed and return "
        self.assertEqual(_rule(prefix + "their absolute difference.", args, "delta")["formula"],
                         "iflt(x,y,sub(y,x),sub(x,y))")
        delta = prefix + "zero if before is less than after, otherwise return before minus after."
        self.assertEqual(_rule(delta, args, "delta")["formula"], "iflt(x,y,0,sub(x,y))")
        with self.assertRaises(CheckError):
            _rule(delta.replace("before minus after", "after minus before"), args, "delta")

    def test_typed_extrema(self):
        rule = "For every u128 limit and total, succeed and return their maximum."
        wide = abi("limit", "total", ty="u128")
        claim = _rule(rule, wide, "cap")["proposition"]
        self.assertIn("Std.U128", claim)
        self.assertIn("max x.val y.val", claim)
        for args in (None, abi("limit", "total"), dict(wide, outputs=["i128"]),
                     abi("limit", "fee", ty="u128"), abi("limit", "limit", ty="u128")):
            with self.assertRaises(CheckError):
                _rule(rule, args, "cap")
        signed = "For every signed i64 cash, succeed and return the smaller of zero and the cash."
        self.assertIn("min 0 x.val", _rule(signed, abi("cash", ty="i64"), "cap")["proposition"])

    def test_fee_domain(self):
        args = dict(abi("amount", "rate"), outputs=[{"tuple": {"value_types": ["u32", "u32"]}}])
        claim = ("For every u32 amount and every rate from 0 through 10000 basis points, succeed and "
                 "return (net, charge) totaling amount. Charge equals the mathematical floor of "
                 "amount times rate divided by 10000.")
        self.assertEqual(_rule(claim, args, "split"), dict(operation="fee-floor", denominator=10000))
        with self.assertRaises(CheckError):
            _rule(claim.replace("10000", "9999", 1), args, "split")
