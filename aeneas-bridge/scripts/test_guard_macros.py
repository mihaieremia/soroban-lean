"""Fixtures for the OpenZeppelin guard macro stand-ins.

A guard macro must either inject its check or stop the build. Each fixture is a
small binary crate depending only on `stellar-macros-aeneas-shim`, with local
`stellar_oz_aeneas_shim` guard functions that panic with a marker.
"""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

SHIM = Path(__file__).resolve().parents[1] / "rust/stellar-macros-aeneas-shim"
PRELUDE = """
extern crate self as stellar_oz_aeneas_shim;
use stellar_macros_aeneas_shim::*;
pub struct Env;
pub struct Address;
pub struct Symbol;
impl Symbol { pub fn new(_: &Env, _: &str) -> Symbol { Symbol } }
impl Address { pub fn require_auth(&self) {} }
pub mod ownable { pub fn enforce_owner_auth(_: &super::Env) -> u32 { panic!("guard ran: owner") } }
pub mod access_control {
    pub fn enforce_admin_auth(_: &super::Env) -> u32 { panic!("guard ran: admin") }
    pub fn ensure_role(_: &super::Env, _: &super::Symbol, _: &super::Address) { panic!("guard ran: role") }
    pub fn has_role(_: &super::Env, _: &super::Address, _: &super::Symbol) -> Option<u32> { None }
    pub fn fail_unauthorized(_: &super::Env) -> ! { panic!("guard ran: any role") }
}
pub mod pausable {
    pub fn when_not_paused(_: &super::Env) { panic!("guard ran: not paused") }
    pub fn when_paused(_: &super::Env) { panic!("guard ran: paused") }
}
"""
REJECTED = {
    "no_params": ("#[only_owner] fn f() {}", "first parameter is `name: Env`"),
    "first_not_env": ("#[only_owner] fn f(x: u32, e: Env) {}", "first parameter is `name: Env`"),
    "trait_declaration": ("trait T { #[when_not_paused] fn f(e: &Env); }", "a function with a body"),
    "arguments": ("#[only_owner(strict)] fn f(e: Env) {}", "does not accept any arguments"),
    "role_shape": ('#[only_role(caller)] fn f(e: Env, caller: Address) {}', 'expected `(account, "role")`'),
    "role_account": ('#[only_role(owner, "minter")] fn f(e: Env, caller: Address) {}',
                     "must be a parameter of type `Address`"),
    "any_role_empty": ("#[only_any_role(caller, [])] fn f(e: &Env, caller: Address) {}",
                       "at least one string literal role"),
}
ACCEPTED = {
    "only_owner": "#[only_owner] fn f(e: Env) -> u32 { 0 }\nfn main() { f(Env); }",
    "only_admin": "#[only_admin] fn f(env: Env) {}\nfn main() { f(Env); }",
    "not paused": "#[when_not_paused] fn f(e: Env, x: u32) -> u32 { x }\nfn main() { f(Env, 1); }",
    "paused": "#[when_paused] fn f(mut e: Env) { let _ = &mut e; }\nfn main() { f(Env); }",
    "role": '#[only_role(caller, "minter")] fn f(e: Env, caller: Address) {}\nfn main() { f(Env, Address); }',
    "any role": '#[only_any_role(caller, ["a", "b"])] fn f(e: Env, caller: &Address) {}\n'
                'fn main() { f(Env, &Address); }',
}


class GuardMacros(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.target = Path(cls.tmp.name) / "target"

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def cargo(self, name, body, command):
        crate = Path(self.tmp.name) / name.replace(" ", "_")
        (crate / "src").mkdir(parents=True)
        (crate / "Cargo.toml").write_text(
            f'[package]\nname = "fixture_{crate.name}"\nversion = "0.0.0"\nedition = "2021"\n'
            f'[dependencies]\nstellar-macros-aeneas-shim = {{ path = "{SHIM.as_posix()}" }}\n[workspace]\n')
        main = "" if "fn main" in body else "\nfn main() {}"
        (crate / "src/main.rs").write_text("#![allow(dead_code, unused)]\n" + PRELUDE + body + main)
        env = dict(os.environ, CARGO_TARGET_DIR=str(self.target))
        return subprocess.run(["cargo", command, "--offline", "--quiet"], cwd=crate, env=env,
                              capture_output=True, text=True, timeout=600)

    def test_unsupported_shapes_fail_to_compile(self):
        for name, (body, reason) in REJECTED.items():
            with self.subTest(name):
                run = self.cargo("reject_" + name, body, "build")
                self.assertNotEqual(run.returncode, 0, run.stderr)
                self.assertIn("(stellar-macros-aeneas-shim)", run.stderr)
                self.assertIn(reason, run.stderr)

    def test_supported_shapes_run_their_guard(self):
        for name, body in ACCEPTED.items():
            with self.subTest(name):
                run = self.cargo("accept_" + name, body, "run")
                self.assertNotEqual(run.returncode, 0, run.stderr)
                self.assertIn("guard ran", run.stderr)


if __name__ == "__main__":
    unittest.main()
