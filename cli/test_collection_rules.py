"""Portable controls for pure SDK collection rule discovery."""
import unittest

from srbl_core.collection_rules import collection_rule
from srbl_core.judge import judge

ROOT = "sample.Buffer.read"
OPTION = [{"option": {"value_type": "u32"}}]


def abi(*args, output=OPTION):
    return {"name": "read", "inputs": [{"name": n, "type": t} for n, t in args], "outputs": output}


CASES = (
    ("mut xs: Vec<u32>, n: u32", "xs.push_front(n); xs.pop_front()",
     abi(("xs", {"vec": {"element_type": "u32"}}), ("n", "u32")), "ok (some x)"),
    ("mut data: Bytes", "match data.pop_back() { Some(k) => Some(k as u32), None => None, }",
     abi(("data", "bytes")), "getLast?.map"),
    ("pairs: Map<u32,u32>", "pairs.values().first()",
     abi(("pairs", {"map": {"key_type": "u32", "value_type": "u32"}})), "head?.map Prod.snd"),
    ("id: soroban_sdk::BytesN<12>", "return id.last_unchecked() as u32;",
     abi(("id", {"bytes_n": {"n": 12}}), output=["u32"]), "getLast?.getD"),
)


def method(params, body, interface):
    out = "Option<u32>" if interface["outputs"] == OPTION else "u32"
    return f"impl Buffer {{ pub fn read(_: soroban_sdk::Env, {params},) -> {out} {{ {body} }} }}"


class CollectionRuleTests(unittest.TestCase):
    def test_inferred(self):
        for params, body, interface, expected in CASES:
            with self.subTest(params=params):
                source = method(params, body, interface)
                prop, goal, signature, proof = collection_rule(source, interface, ROOT)
                self.assertEqual(prop["endpoints"], ["read"])
                self.assertTrue(goal["assumptions"])
                self.assertIn("Nonempty", signature)
                self.assertEqual(judge(signature, ROOT), [])
                for text in (signature, proof):
                    self.assertIn(ROOT, text)
                    self.assertIn(expected, text)

    def test_reject_mismatch(self):
        for params, body, interface, _ in CASES:
            source = method(params, body, interface)
            for bad in (source + source, "/*" + source + "*/", source.replace(body, "effect(); " + body),
                        source.replace("pub fn", "fn")):
                self.assertIsNone(collection_rule(bad, interface, ROOT))
            for bad in (dict(interface, outputs=[]), dict(interface, inputs=[None]),
                        dict(interface, inputs=[]), dict(interface, name="other")):
                self.assertIsNone(collection_rule(source, bad, ROOT))
            self.assertIsNone(collection_rule(source, interface, "X\n#check True\n.read"))
            self.assertIsNone(collection_rule(source, interface, ROOT + "Other"))

    def test_unchecked_last_requires_nonempty_fixed_length(self):
        params, body, interface, _ = CASES[-1]
        for rust_n, abi_n in [(0, 0), (1, True), (12, 12.0)]:
            source = method(params.replace("12", str(rust_n)), body, interface)
            wrong = abi(("id", {"bytes_n": {"n": abi_n}}), output=["u32"])
            self.assertIsNone(collection_rule(source, wrong, ROOT))

    def test_reject_nearby_operations(self):
        for case, before, after in zip(CASES, ["pop_front", "k as", "first", "12"],
                                      ["pop_back", "9 as", "last", "13"]):
            params, body, interface, _ = case
            self.assertIsNone(collection_rule(method(params, body, interface).replace(before, after),
                                              interface, ROOT))


if __name__ == "__main__":
    unittest.main()
