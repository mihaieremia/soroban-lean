"""Contract trait scopes with literal SDK namespace aliases."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from srbl_core import source_resolution


class TraitScopes(unittest.TestCase):
    def locate(self, text, outputs=None):
        with TemporaryDirectory() as work:
            Path(work, "lib.rs").write_text(text)
            abi = dict(name="read", inputs=[], outputs=[] if outputs is None else outputs)
            project = dict(project=dict(source="lib.rs"), endpoints=[dict(name="read", abi=abi)])
            return source_resolution.resolve(dict(workspace=work, packages=dict(p=project)))["p::read"]

    def test_namespace_alias_with_trait_where(self):
        for use in ("use soroban_sdk as sdk;", "use ::soroban_sdk as sdk;",
                    "use soroban_sdk::{Env, self as sdk};"):
            body = "fn read(e: Env) where Self: Sized {}"
            text = use + "#[sdk::contractimpl] impl<T> Display<T> for Vault where T: Copy {" + body + "}"
            row = self.locate(text)
            self.assertEqual(row["status"], "resolved")
            self.assertTrue(row["trait_impl"])
            self.assertEqual(row["method"], body)
            self.assertEqual(self.locate(text, ["u32"])["status"], "open")

    def test_nested_or_inactive_alias_is_not_visible(self):
        for use in ("use soroban_sdk::{nested::{contractimpl as expose}};",
                    "mod inner {use soroban_sdk::contractimpl as expose;}",
                    "#[cfg(test)] use soroban_sdk::contractimpl as expose;"):
            self.assertEqual(self.locate(use + "#[expose] impl Vault {pub fn read() {}}")["status"], "open")

    def test_higher_ranked_bound_is_not_trait_impl(self):
        text = "#[contractimpl] impl<T> Vault<T> where T: for<'a> Test<'a> {fn read() {}}"
        self.assertEqual(self.locate(text)["status"], "open")

    def test_where_does_not_mask_scalar_mismatch(self):
        text = "#[contractimpl] impl Display for Vault {fn read() -> u32 where Self: Sized {1}}"
        self.assertEqual(self.locate(text, ["u32"])["status"], "resolved")
        self.assertEqual(self.locate(text, ["bool"])["status"], "open")
