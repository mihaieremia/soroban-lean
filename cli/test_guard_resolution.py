"""Portable controls for OpenZeppelin attribute guards on contract methods."""
from pathlib import Path
import tempfile
import unittest

from srbl_core import obligations, source_resolution, state_candidates, storage_effects


LOCK = '''
[[package]]
name = "stellar-macros"
version = "0.8.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
'''
BODY = '''
        let s = e.storage().instance();
        let x: u64 = s.get(&Key::Units).unwrap();
        s.set(&Key::Units, &(x + amount));
'''
OWNER = '''
use soroban_sdk::{contractimpl, Env};
use stellar_macros::only_owner;

#[contractimpl]
impl BookInterface for Book {
    /// Owner-only.
    #[only_owner]
    fn update(e: Env, amount: u64) {''' + BODY + '''    }
}
'''
PAUSABLE = '''
use soroban_sdk::{contractimpl, Env};
use stellar_macros::{only_owner, when_not_paused};

#[contractimpl]
impl BookInterface for Book {
    #[only_owner]
    #[when_not_paused]
    fn update(e: Env, amount: u64) {''' + BODY + '''    }
}
'''
UNKNOWN = '''
use soroban_sdk::{contractimpl, Env};
use stellar_macros::only_owner;

#[contractimpl]
impl BookInterface for Book {
    #[only_owner]
    #[audit_log(level = 2)]
    fn update(e: Env, amount: u64) {''' + BODY + '''    }
}
'''


def inputs(text, name="update", lock=LOCK, line=None):
    """Resolve one endpoint, through the Charon span when `line` is given."""
    row = storage_effects.extract("pub fn update(e: Env, amount: u64) {" + BODY + "}", [name],
                                  address_keys=True)["endpoints"][name]
    args = [dict(name=k, type=v.lower()) for k, v in row["inputs"].items()]
    ep = dict(name=name, abi=dict(name=name, inputs=args, outputs=[]))
    if line is not None:
        ep["generated_roots"] = [dict(local=True, body_available=True, path="p::" + name,
                                      file="lib.rs", line=line)]
    package = dict(status="discovered", endpoints=[ep], project=dict(source="lib.rs"))
    with tempfile.TemporaryDirectory() as root:
        Path(root, "lib.rs").write_text(text)
        if lock is not None:
            Path(root, "Cargo.lock").write_text(lock)
        scan = dict(workspace=root, status="completed", packages=dict(p=package))
        resolved = source_resolution.resolve(scan)
    return scan, resolved, {"p::"+name: dict(status="complete", sha256="d"*64)}


def line_of(text, needle):
    return next(i for i, row in enumerate(text.splitlines(), 1) if needle in row)


class GuardResolution(unittest.TestCase):
    def test_only_owner_resolves_with_named_precondition(self):
        # The guard expansion can carry the attribute's span. Both lines bind.
        for line in (None, line_of(OWNER, "#[only_owner]"), line_of(OWNER, "fn update")):
            scan, resolved, closures = inputs(OWNER, line=line)
            row = resolved["p::update"]
            self.assertEqual(row["status"], "resolved", (line, row))
            self.assertTrue(row["trait_impl"])
            self.assertTrue(row["method"].startswith("fn update("))
            self.assertEqual(row["line"], line_of(OWNER, "fn update"))
            self.assertEqual(row["assumptions"], ["owner_auth"])
            guard, = row["guards"]
            self.assertEqual((guard["attribute"], guard["version"], guard["correspondence"]),
                             ("only_owner", "0.8.0", "open"))
            self.assertEqual(guard["call"], "stellar_access::ownable::enforce_owner_auth")
            self.assertEqual(guard["model"], "SorobanLean.OpenZeppelin.Ownable.withOnlyOwner")
            # Receipts keep the guard; drafts state it as a precondition.
            self.assertEqual(source_resolution.receipt(row)["guards"], row["guards"])
            drafts, coverage = state_candidates.analyze(scan, resolved, closures)
            self.assertEqual(coverage["p::update"]["status"], "drafted")
            self.assertEqual(coverage["p::update"]["assumptions"], ["owner_auth"])
            self.assertTrue(drafts)
            for draft in drafts:
                self.assertTrue(draft["assumptions"][0].startswith("#[only_owner] (owner_auth)"))
                self.assertIn("SorobanLean.OpenZeppelin.Ownable.withOnlyOwner correspondence is open",
                              draft["assumptions"][0])
                self.assertEqual(draft["dependencies"]["guards"],
                                 [dict(attribute="only_owner", version="0.8.0")])
                self.assertEqual(draft["proof"], "open")

    def test_when_not_paused_runs_before_owner_check(self):
        for line in (None, line_of(PAUSABLE, "#[when_not_paused]")):
            row = inputs(PAUSABLE, line=line)[1]["p::update"]
            self.assertEqual(row["status"], "resolved")
            # #[only_owner] expands first and wraps the pause check, so the
            # pause check executes first.
            self.assertEqual(row["assumptions"], ["not_paused", "owner_auth"])
            self.assertEqual(row["guards"][0]["model"],
                             "SorobanLean.OpenZeppelin.Pausable.withWhenNotPaused")

    def test_unknown_attribute_macro_stays_open_and_named(self):
        for line in (None, line_of(UNKNOWN, "#[audit_log"), line_of(UNKNOWN, "fn update")):
            scan, resolved, closures = inputs(UNKNOWN, line=line)
            row = resolved["p::update"]
            self.assertEqual((row["status"], row["evidence"]), ("open", "attribute_macro"))
            self.assertEqual(row["attributes"], ["audit_log"])
            self.assertIn("#[audit_log]", row["diagnostics"][0])
            self.assertNotIn("method", row)
            self.assertNotIn("guards", row)
            _, coverage = state_candidates.analyze(scan, resolved, closures)
            self.assertEqual(coverage["p::update"]["status"], "unresolved_source")

    def test_guard_name_needs_import_and_pinned_release(self):
        local = OWNER.replace("use stellar_macros::only_owner;", "use my_macros::only_owner;")
        row = inputs(local)[1]["p::update"]
        self.assertEqual((row["status"], row["attributes"]), ("open", ["only_owner"]))
        glob = OWNER.replace("use stellar_macros::only_owner;", "use stellar_macros::*;")
        self.assertEqual(inputs(glob)[1]["p::update"]["status"], "open")
        qualified = OWNER.replace("use stellar_macros::only_owner;", "").replace(
            "#[only_owner]", "#[stellar_macros::only_owner]")
        self.assertEqual(inputs(qualified)[1]["p::update"]["assumptions"], ["owner_auth"])
        aliased = OWNER.replace("use stellar_macros::only_owner;", "use stellar_macros::only_owner as owner;"
                                ).replace("#[only_owner]", "#[owner]")
        self.assertEqual(inputs(aliased)[1]["p::update"]["assumptions"], ["owner_auth"])
        for lock in (None, LOCK.replace("0.8.0", "0.9.0"), LOCK.replace("registry+", "git+"),
                     LOCK + LOCK.replace("0.8.0", "0.7.0")):
            row = inputs(OWNER, lock=lock)[1]["p::update"]
            self.assertEqual(row["status"], "open", lock)
            self.assertIn("#[only_owner]", row["diagnostics"][0])

    def test_guarded_method_never_feeds_rule_inference(self):
        add = """
use stellar_macros::only_owner;
#[contractimpl]
impl Api for Book {
    #[only_owner]
    fn amount(e: Env, x: u32, y: u32) -> u32 { x + y }
}
"""
        ep = dict(name="amount", abi=dict(name="amount", inputs=[dict(name="x", type="u32"),
                                                                 dict(name="y", type="u32")], outputs=["u32"]))
        for text, expected in ((add, {}), (add.replace("    #[only_owner]\n", ""), {"operation": "add"})):
            with tempfile.TemporaryDirectory() as root:
                Path(root, "lib.rs").write_text(text)
                Path(root, "Cargo.lock").write_text(LOCK)
                scan = dict(workspace=root, packages=dict(p=dict(endpoints=[ep], project=dict(source="lib.rs"))))
                resolved = source_resolution.resolve(scan)
            self.assertEqual(resolved["p::amount"]["status"], "resolved")
            patterns, _, _ = obligations._inference(scan, ["p::amount"], dict(p=text), {},
                                                     index=dict(resolved=resolved))
            self.assertEqual(patterns.get("p::amount", {}), expected)

    def test_inert_attributes_do_not_block(self):
        text = OWNER.replace("#[only_owner]", "#[only_owner]\n    #[allow(clippy::too_many_arguments)]\n"
                             "    #[doc = \"x\"]\n    #[inline]")
        row = inputs(text)[1]["p::update"]
        self.assertEqual(row["status"], "resolved")
        self.assertEqual(row["assumptions"], ["owner_auth"])
        plain = OWNER.replace("    #[only_owner]\n", "")
        row = inputs(plain)[1]["p::update"]
        self.assertEqual(row["status"], "resolved")
        self.assertNotIn("guards", row)


if __name__ == "__main__":
    unittest.main()
