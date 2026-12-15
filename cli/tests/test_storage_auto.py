"""Portable controls for the inferred persistent u32 bridge."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError
from srbl_core.stateful import (AUTO, automatic_config, check_native_symbol, configuration, extracted_bindings,
                                render_storage, storage_equations)


class StorageAutoTests(unittest.TestCase):
    def setUp(self):
        self.funs = '''namespace book
def COINS : Result soroban_sdk_aeneas_shim.Symbol :=
  soroban_sdk_aeneas_shim.Symbol.short (toStr "CREDIT")
'''
        self.rows = [{}, dict(bindings={
            "read": dict(root="book.Bank.get_credit", endpoint="get_credit"),
            "write": dict(root="book.Bank.set_credit", endpoint="set_credit")})]
        self.functions = [
            dict(id=i, local=True, lean_candidates=["book." + name], calls=calls,
                 body_available=True, unresolved_calls=0)
            for i, (name, calls) in enumerate((
                ("Bank.get_credit", [4]), ("Bank.set_credit", [2]), ("update", [3]), ("save", [4])))
        ]
        self.functions.append(dict(id=4, local=False))

    def test_auto_configuration_is_exact(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "bridge.json"
            path.write_text(json.dumps(AUTO))
            self.assertEqual(configuration(path), AUTO)
            path.write_text(json.dumps(dict(**AUTO, proof="Proof.lean")))
            with self.assertRaises(CheckError):
                configuration(path)

    def test_support_requires_a_complete_transition_set(self):
        roles = self.rows[1]["bindings"]
        planned = dict(typed_drafts=[dict(template=t, source=deepcopy(roles))
                                     for t in ("read-after-write", "typed-slot")])
        self.assertEqual(automatic_config(planned)["drafts"][0]["adapters"]["read"], "SrblStorage.read")
        planned["typed_drafts"][1]["source"]["write"]["endpoint"] = "reset"
        with self.assertRaises(CheckError):
            automatic_config(planned)
        planned["typed_drafts"].pop()
        with self.assertRaises(CheckError):
            automatic_config(planned)

    def test_two_endpoint_project(self):
        bindings = extracted_bindings(self.rows, self.functions, self.funs)
        self.assertEqual(bindings["writeCore"], "book.update")
        self.assertEqual(bindings["symbol"], "CREDIT")
        self.assertEqual(len(storage_equations(bindings)), 9)
        proof = render_storage(bindings)
        self.assertIn("book.Bank.set_credit s v = (do let _ ← book.update s v", proof)
        self.assertIn("book.update, book.save, book.COINS", proof)
        self.assertIn('.symbol "CREDIT".toUTF8', proof)
        self.assertNotIn("announce", proof)
        self.assertNotIn("LIMIT", proof)
        self.assertNotIn("StorageContractProof", proof)

    def test_native_key_declaration_must_agree(self):
        bindings = extracted_bindings(self.rows, self.functions, self.funs)
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "Funs.lean"
            scan = dict(endpoints=[dict(evidence=[dict(mode="native", artifact=str(path))])])
            declaration = '''def COINS.SYMBOL : Result soroban_sdk.symbol.Symbol :=
  soroban_sdk.symbol.Symbol.short (toStr "CREDIT")
def COINS : Result soroban_sdk.symbol.Symbol := COINS.SYMBOL
'''
            path.write_text(declaration)
            check_native_symbol(scan, bindings)
            for change in (declaration.replace("CREDIT", "DEBIT"), declaration.replace("COINS", "OTHER"),
                           declaration * 2, declaration.splitlines()[0]):
                path.write_text(change)
                with self.assertRaises(CheckError):
                    check_native_symbol(scan, bindings)

    def test_ambiguous_or_untrusted_tokens(self):
        for text in (self.funs.replace("CREDIT", "BAD-KEY"), self.funs * 2, self.funs.replace("COINS", "x #check")):
            with self.assertRaises(CheckError):
                extracted_bindings(self.rows, self.functions, text)
        for index, bad in ((0, dict(lean_candidates=[])), (1, dict(calls=[2, 3])),
                           (2, dict(local=False)), (2, dict(lean_candidates=["book.fake #check"])),
                           (3, dict(unresolved_calls=1)), (3, dict(calls=[9]))):
            functions = deepcopy(self.functions)
            functions[index].update(bad)
            with self.assertRaises(CheckError):
                extracted_bindings(self.rows, functions, self.funs)


if __name__ == "__main__":
    unittest.main()
