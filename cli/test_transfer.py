"""Portable controls for the scoped address-transfer extraction."""
from pathlib import Path
import sys
import tempfile
import unittest

from srbl_core.execution import CheckError, run
from srbl_core.transfer import _body, _proof, derive

ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / "tests/transfer/src/lib.rs").read_text()
ABI = dict(name="transfer", inputs=[dict(name=k, type=t) for k, t in
           (("from", "address"), ("to", "address"), ("amount", "u64"), ("hook", "address"))],
           outputs=[])
SYMBOL = '''def Transfer.transfer.SYMBOL : Result soroban_sdk.symbol.Symbol :=
  soroban_sdk.symbol.Symbol.short (toStr "check")
'''
METHOD = '''def Transfer.transfer
  := do
  soroban_sdk.storage.Persistent.set first value
  soroban_sdk.storage.Persistent.set second value
  soroban_sdk.env.Env.invoke_contract hook
'''


class TransferTests(unittest.TestCase):
    def test_address_keys(self):
        effects = derive(SOURCE, ABI)
        self.assertEqual(effects["reads"], ["from", "to"])
        self.assertEqual(effects["authorize"], "from")
        self.assertEqual(effects["writes"], [
            dict(key="from", operation="checked_sub"), dict(key="to", operation="checked_add")])
        self.assertEqual(effects["hook"], "hook")

    def test_other_names(self):
        source = SOURCE.replace("amount", "units").replace("debit", "outgoing")
        args = [dict(arg, name="units") if arg["name"] == "amount" else arg for arg in ABI["inputs"]]
        self.assertEqual(derive(source, dict(ABI, inputs=args))["amount"], "units")

    def test_abi_mismatch(self):
        for abi in (dict(ABI, inputs=ABI["inputs"][1:]), dict(ABI, outputs=["bool"]),
                    dict(ABI, name="__constructor"), dict(ABI, inputs=list(reversed(ABI["inputs"])))):
            with self.subTest(abi=abi), self.assertRaises(CheckError):
                derive(SOURCE, abi)

    def test_changed_effects(self):
        for old, new in (("from.require_auth()", "to.require_auth()"), ("from != to", "from == to"),
                         ("persistent()", "temporary()"), ("get(&to)", "get(&from)"),
                         ("unwrap_or(0)", "unwrap_or(1)"), ("checked_sub", "checked_add"),
                         ("checked_add(amount)", "checked_add(1)"), ("&next_debit", "&next_credit"),
                         ("&hook,", "&from,"), ("vec![&env]", "vec![&env, amount]"),
                         ("from.require_auth();", "from.require_auth(); return;"),
                         ("let next_credit =", "let next_debit =")):
            with self.subTest(old=old), self.assertRaises(CheckError):
                derive(SOURCE.replace(old, new), ABI)

    def test_verbatim_definitions(self):
        source = SYMBOL + "\n" + METHOD + "\ndef unrelated := 3\n"
        body = _body(source, "Transfer.transfer")
        proof = _proof(body, "Transfer.transfer")
        self.assertIn(SYMBOL, proof)
        self.assertIn(METHOD, proof)
        self.assertIn("theorem history_total", proof)
        self.assertIn("theorem history_frame", proof)
        self.assertNotIn("unrelated", proof)
        self.assertIn("#assert_module_standard_axioms", proof)

    def test_symbol_and_body_required(self):
        for source in (SYMBOL, METHOD, SYMBOL + SYMBOL + METHOD, SYMBOL + METHOD + METHOD,
                       SYMBOL.replace('"check"', '"ignore"') + METHOD,
                       SYMBOL + METHOD.replace("Persistent.set first", "Persistent.remove first")):
            with self.subTest(source=source), self.assertRaises(CheckError):
                _body(source, "Transfer.transfer")


if __name__ == "__main__":
    if "--proof" in sys.argv:
        index = sys.argv.index("--proof")
        proof = Path(sys.argv[index + 1]).read_text()
        del sys.argv[index:index + 2]

        class ExtractedControls(unittest.TestCase):
            def test_changed_operands_fail_in_lean(self):
                with tempfile.TemporaryDirectory() as work:
                    candidate = Path(work) / "TransferProof.lean"
                    log = Path(work) / "proof.log"
                    candidate.write_text(proof)
                    run(["lake", "env", "lean", candidate], ROOT, log, timeout=180)
                    for old, new in (("require_auth «from»", "require_auth «to»"),
                                     ("«from» next_debit", "«from» next_credit"),
                                     ("env hook s1 v", "env «from» s1 v")):
                        with self.subTest(old=old):
                            self.assertEqual(proof.count(old), 1)
                            candidate.write_text(proof.replace(old, new))
                            with self.assertRaises(CheckError):
                                run(["lake", "env", "lean", candidate], ROOT, log, timeout=180)
                            self.assertIn("Interpretation.extracted depends on unsupported axioms",
                                          log.read_text())
    unittest.main()
