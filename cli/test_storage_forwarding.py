"""Forwarding tests using only synthetic Rust and a pinned local graph."""
from hashlib import sha256
import unittest

from srbl_core.storage_helpers import forwarded


def analyze(body):
    endpoint = "pub fn save(env: Env, qty: u32) -> u32 { " + body + " }"
    helpers = []
    caller = "p::save"
    for name, text in [
        ("relay", "let arg = n; let result = set(e, arg); return result;"),
        ("set", "e.storage().persistent().set(&Key::Units, &n); n"),
    ]:
        source = f"fn {name}(e: &Env, n: u32) -> u32 {{ {text} }}"
        path = "p::" + name
        helpers.append(dict(path=path, called_by=[caller], source=source,
                            sha256=sha256(source.encode()).hexdigest(), citation="lib.rs#L1"))
        caller = path
    return forwarded(endpoint, "save", dict(status="complete", root=dict(path="p::save"), helpers=helpers))


class ForwardAliases(unittest.TestCase):
    def test_chain(self):
        for body in ("let e: &Env = &env; let arg: u32 = qty; let copy = arg; relay(e, copy)",
                     "let out: u32 = relay(&env, qty); out",
                     "let out = relay(&env, qty); return out;"):
            with self.subTest(body=body):
                inventory, chain = analyze(body)
                method = inventory["endpoints"]["save"]
                self.assertEqual(method["result_expressions"], ["qty"])
                self.assertEqual(method["effects"][0]["value"], "qty")
                self.assertEqual([link["arguments"] for link in chain], [{"e": "env", "n": "qty"}]*2)

    def test_decline_changed_result_or_alias(self):
        for body in ("let x = relay(&env, qty); qty",
                     "let x = relay(&env, qty); x + 1",
                     "let x = relay(&env, qty); log(); x",
                     "let x: u64 = relay(&env, qty); x",
                     "let x: u64 = qty; relay(&env, x)",
                     "let x = qty + 1; relay(&env, x)",
                     "let qty = qty; relay(&env, qty)",
                     "let x = other; relay(&env, x)",
                     "let mut x = qty; relay(&env, x)",
                     "relay(&env, qty);"):
            with self.subTest(body=body):
                self.assertIsNone(analyze(body))
