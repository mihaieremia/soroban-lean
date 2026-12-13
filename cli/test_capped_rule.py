"""Capped split discovery must bind both outputs to ABI-ordered inputs."""
from pathlib import Path
import unittest

from srbl_core.capped_rule import capped_rule
from srbl_core.judge import judge


SOURCE = """pub fn debit(_: soroban_sdk::Env, gross: u32, bid: u32,) -> (u32, u32) {
    let cost: u32 = if gross <= bid { gross } else { bid };
    return (gross - cost, cost);
}"""
ROOT = "invoice.Offer.debit"


def abi(endpoint="debit", names=("gross", "bid")):
    return {"name": endpoint, "inputs": [{"name": n, "type": "u32"} for n in names],
            "outputs": [{"tuple": {"value_types": ["u32", "u32"]}}]}


class CappedRuleTests(unittest.TestCase):
    def test_existing_contract(self):
        path = Path(__file__).resolve().parents[1] / "examples/fee-split/contract/src/lib.rs"
        root = "fee_split_contract.FeeSplitContract.split"
        prop, goal, signature, proof = capped_rule(
            path.read_text(), abi("split", ("amount", "requested_fee")), root)
        self.assertEqual(prop["endpoints"], ["split"])
        self.assertEqual(goal["observations"], ["net", "charge"])
        self.assertIn("net.val + charged.val = amount.val", signature)
        self.assertIn("charged.val = min amount.val requested.val", signature)
        self.assertIn("unfold " + root, proof)
        self.assertEqual(judge(signature, root), [])

    def test_renamed(self):
        for cmp in ("gross < bid", "gross <= bid", "bid > gross", "bid >= gross"):
            src = SOURCE.replace("gross <= bid", cmp)
            _, _, signature, proof = capped_rule(src, abi(), ROOT)
            self.assertIn(ROOT + " env amount requested", signature)
            self.assertIn("unfold " + ROOT, proof)

    def test_reject_mismatch(self):
        for before, after in (("gross <=", "gross >"), ("- cost", "+ cost"),
                              ("cost, cost", "cost, bid"), ("gross - cost", "bid - cost"),
                              ("let cost", "extra(); let cost"), ("pub fn", "fn"),
                              ("let cost", "let bid")):
            with self.subTest(before=before):
                self.assertIsNone(capped_rule(SOURCE.replace(before, after), abi(), ROOT))
        for source in (SOURCE + SOURCE, "/*" + SOURCE + "*/", 'r#"' + SOURCE + '"#'):
            self.assertIsNone(capped_rule(source, abi(), ROOT))
        for wrong in (abi(names=("bid", "gross")), dict(abi(), outputs=["u32"]),
                      dict(abi(), inputs=[None, None]), abi("other")):
            self.assertIsNone(capped_rule(SOURCE, wrong, ROOT))
        for root in ("offer.debit\n#check True\n.debit", "invoice.Offer.other"):
            self.assertIsNone(capped_rule(SOURCE, abi(), root))
