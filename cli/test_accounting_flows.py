"""Accounting observations remain conditional, attributed and scoped."""
from hashlib import sha256
import unittest

from srbl_core import accounting_flows as flows
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError


def inputs(body, helper=""):
    def digest(text):
        return sha256(text.encode()).hexdigest()

    endpoints = [dict(name=name, abi=dict(name=name, inputs=[], outputs=[])) for name in ("run", "other")]
    scan = dict(status="completed", packages=dict(pool=dict(status="discovered", endpoints=endpoints)))
    method = "pub fn run() {\n" + body + "\n}"
    root = dict(status="resolved", method=method, file="pool/src/impl.rs", line=10,
                source_sha256=digest("// header\n" + method), method_sha256=digest(method))
    text = "fn update() {\n" + helper + "\n}"
    function = dict(path="pool::balances::update", file="pool/src/balances.rs", line=15,
                    source=text, source_sha256=digest("mod body {" + text + "}"), sha256=digest(text))
    closure = dict(status="partial", helpers=[function], unresolved=["unresolved conditional target"])
    closure["sha256"] = fingerprint(closure)
    return scan, {"pool::run": root}, {"pool::run": closure}


def infer(*args):
    return {row["predicate"]["operation"]: row for row in flows.infer(*inputs(*args))}


class AccountingFlows(unittest.TestCase):
    def test_adjacent_delta_and_citations(self):
        rows = infer("update();", """
            left.balance = left.balance.checked_sub(q).unwrap_optimized();
            right.balance += q;
            self.shares = self.shares + n;
        """)
        change, pair = rows["field_delta"], rows["conserved_pair"]
        operations = change["predicate"]["observations"]
        self.assertEqual([o["change"] for o in operations], ["sub", "add", "add"])
        self.assertEqual(operations[0]["definition"], "pool::balances::update")
        self.assertTrue(operations[0]["citation"].startswith("pool/src/balances.rs#L17 sha256="))
        self.assertEqual(pair["predicate"]["observations"][0]["fields"], ["left.balance", "right.balance"])
        self.assertEqual(pair["dependencies"]["closure_status"], "partial")
        for row in rows.values():
            self.assertEqual(row["proof"], "open")
            self.assertEqual(row["status"], "open")
            self.assertEqual(row["intent"], "inferred")
            self.assertFalse(row["locked"])
            self.assertNotIn("stateful", row)
            self.assertEqual(row["sha256"], fingerprint({k: v for k, v in row.items() if k != "sha256"}))

    def test_rounding_preserves_divisor_and_scale(self):
        row = infer("let p = shares.fixed_mul_ceil(balance.tokens, SCALE);\n"
                    "let r = shares.fixed_div_floor(&e, &supply, &scale);")["rounding"]
        mul, div = row["predicate"]["observations"]
        self.assertEqual((mul["numerator"], mul["denominator"], mul["direction"]),
                         (["shares", "balance.tokens"], "SCALE", "ceil"))
        self.assertEqual((div["numerator"], div["denominator"], div["direction"]),
                         (["shares", "scale"], "supply", "floor"))
        self.assertTrue(div["citation"].startswith("pool/src/impl.rs#L12 sha256="))

    def test_transfer_candidate(self):
        row = infer("token_client.transfer(&owner, &dest, &units);")["token_transfer"]
        transfer, = row["predicate"]["observations"]
        self.assertEqual((transfer["sender"], transfer["recipient"], transfer["amount"]), ("owner", "dest", "units"))
        self.assertIn("fee-free", row["assumptions"][1])
        self.assertFalse(infer("other.transfer(&owner, &dest, &units);"))

    def test_inline_token_transfer_is_distinct_from_event(self):
        body = """
            token::Client::new(e, token).transfer(&e.current_contract_address(), to, &amount);
            TokenUtils::new(&e).events().transfer(from, to, amount);
        """
        row = infer("update();", body)["token_transfer"]
        effect, = row["predicate"]["observations"]
        self.assertEqual(effect["sender"], "e.current_contract_address()")
        self.assertEqual(effect["token"], "token")
        self.assertEqual(effect["recipient"], "to")
        self.assertTrue(any("local names" in a for a in row["assumptions"]))

    def test_only_local_matches(self):
        for body in ('trace!(self.shares += q;);', 'let text = r#"self.shares += q;"#;',
                     "/* rec.balance -= amount; */ // self.tokens += tokens;",
                     "fn unused() { account.balance += n; }", "self.shares = other.shares + shares;",
                     "a.balance += b + 1;", "a.balance = b;", "a.balance += b.call();",
                     "a.balance = a.balance.checked_sub(x).unwrap_or(0);",
                     "client.balance().fixed_div_floor(denom, SCALE);"):
            with self.subTest(body=body):
                self.assertFalse(infer(body))
        for body in ("a.balance -= q; b.balance += r;", "a.balance -= q; a.balance += q;",
                     "a.balance -= q; f(); b.balance += q;", "a.balance -= q; if ok { b.balance += q; }",
                     "a.balance -= q; b.balance -= q;", "a.balance -= a.balance; b.balance += a.balance;"):
            with self.subTest(body=body):
                self.assertNotIn("conserved_pair", infer(body))

    def test_scope_and_pins(self):
        scan, roots, closures = inputs("update();", "b.balance += n;")
        self.assertFalse(flows.infer(scan, roots, closures, ["pool::other"]))
        with self.assertRaises(CheckError):
            flows.infer(scan, roots, closures, ["absent::other"])
        first, = flows.infer(scan, roots, closures)
        closures["pool::run"]["sha256"] = "0"*64
        second, = flows.infer(scan, roots, closures)
        self.assertNotEqual(first["dependencies_sha256"], second["dependencies_sha256"])
        closures["pool::run"]["helpers"][0]["source"] += " "
        self.assertFalse(flows.infer(scan, roots, closures))
        roots["pool::run"]["status"] = "open"
        self.assertFalse(flows.infer(scan, roots, closures))
