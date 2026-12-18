"""Portable controls for typed protocol operation requirements."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from srbl_core import functional_specs as specs, source_resolution, helper_closure, obligations
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError


class FunctionalSpecs(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        src = self.root / "src"
        src.mkdir()
        self.path = src / "lib.rs"
        self.path.write_text("""#[contractimpl]
impl Pool {
    pub fn deposit(e: Env, from: Address, pool: Address, amount: i128) -> i128 {
        // from.require_auth(); treasury::execute_deposit(&e, &pool, &from, amount)
        from.require_auth();
        let shares = treasury::execute_deposit(&e, &from, &pool, amount);
        shares
    }
}
""")
        self.target = "treasury::deposit"
        fn = dict(path="treasury::deposit", line=3, local=True, body_available=True, file="src/lib.rs")
        self.abi = dict(name="deposit", inputs=[dict(name=n, type=t) for n, t in
                        [("from", "address"), ("pool", "address"), ("amount", "i128")]], outputs=["i128"])
        ep = dict(name="deposit", abi=self.abi, generated_roots=[fn])
        package = dict(project=dict(source="src/lib.rs"), endpoints=[ep])
        self.scan = dict(workspace=str(self.root), packages={"treasury": package})
        source = source_resolution.receipt(source_resolution.resolve(self.scan)[self.target])
        self.helper = src / "treasury.rs"
        text = "pub fn execute_deposit(e:&Env,a:&Address,b:&Address,x:i128)->i128 {x}"
        self.helper.write_text(text)
        site = dict(path="treasury::treasury::execute_deposit", file="src/treasury.rs",
                    span=dict(beg=dict(line=1, col=0), end=dict(line=1, col=len(text))))
        h = helper_closure._source(self.root, site, {})
        h.pop("source")
        h["called_by"] = [fn["path"]]
        self.graph = helper_closure._result(fn, helpers=[h])
        self.endpoint = dict(source=source, closure=self.graph, abi_sha256=fingerprint(self.abi))
        self.record = obligations._seal(dict(entrypoints=[self.target], ai_review=dict(status="open"),
                          intent="inferred", source="inferred", locked=False, status="open",
                          assumptions=[], predicate=None, abi={self.target: self.abi},
                          dependencies=dict(source_locations={self.target: source},
                          rust_sources={self.target: source["source_sha256"]},
                          helper_closures={self.target: self.graph["sha256"]})))
        self.args = (self.scan, self.target, self.record, self.endpoint)

    def test_return_projection_is_typed_cited_and_open(self):
        original = deepcopy(self.args)
        spec = specs.propose(*self.args)
        specs.validate(*self.args, spec)
        self.assertEqual(self.args, original)
        self.assertEqual(spec["signature"], dict(inputs=["&Env", "&Address", "&Address", "i128"],
                                                output="i128"))
        self.assertEqual(spec["call"], dict(path="treasury::execute_deposit", line=6,
                                           args=[["&", "e"], ["&", "from"], ["&", "pool"], ["amount"]]))
        self.assertEqual(spec["authorization"], [dict(address="from", line=5)])
        self.assertEqual(spec["result"], dict(kind="return"))
        self.assertEqual((spec["proof"], spec["review"], spec["intent"]), ("open", "open", "inferred"))
        self.assertFalse(spec["locked"])

    def test_locked_or_already_reviewed_claims_are_not_redrafted(self):
        for changed in (dict(locked=True), dict(source="design"), dict(ai_review=dict(status="matched")),
                        dict(predicate=dict(operation="add")), dict(assumptions=["extra"])):
            record = obligations._seal(dict(self.record, **changed))
            self.assertIsNone(specs.propose(self.scan, self.target, record, self.endpoint))

    def test_rehashed_mutations_rejected(self):
        spec = specs.propose(*self.args)
        for override in (dict(result=dict(kind="unit")), dict(authorization=[]), dict(review="matched"),
                         dict(assumptions=[]), dict(signature=dict(inputs=[], output="i128"))):
            with self.assertRaises(CheckError):
                specs.validate(*self.args, obligations._seal(dict(spec, **override)))

    def test_stale_helper_method_abi_and_edge_abstain(self):
        for path in (self.path, self.helper):
            original = path.read_bytes()
            path.write_bytes(original + b"\n")
            self.assertIsNone(specs.propose(*self.args))
            path.write_bytes(original)
        self.abi["outputs"] = ["u32"]
        self.assertIsNone(specs.propose(*self.args))
        self.abi["outputs"] = ["i128"]
        self.graph["helpers"][0]["called_by"] = ["other"]
        self.assertIsNone(specs.propose(*self.args))

    def test_unknown_nested_and_wrong_type_abstain(self):
        self.assertIsNone(specs.propose(self.scan, "contracts::other", self.record, self.endpoint))
        method = self.path.read_text().split("impl Pool {")[1].strip()[:-1]
        helper = self.helper.read_text()
        with self.assertRaises(CheckError):
            specs._derive(self.target, self.abi, method, helper.replace("b:&Address", "b:i128"), 3)
        with self.assertRaises(CheckError):
            specs._derive(self.target, self.abi, method.replace("let shares =", "let shares = f(")
                          .replace("amount);", "amount));"), helper, 3)

    def test_conditional_authorization_is_not_unconditional(self):
        method = """fn submit(e: Env, from: Address, spender: Address) -> i128 {
            spender.require_auth();
            if from != spender { from.require_auth(); }
            pool::execute_submit(&e, &from, &spender, false)
        }"""
        abi = dict(name="submit", inputs=[dict(name=n, type="address") for n in ("from", "spender")],
                   outputs=["i128"])
        helper = "fn execute_submit(e:&Env,a:&Address,b:&Address,allow:bool)->i128 {0}"
        row = specs._derive("pool::submit", abi, method, helper, 10)
        self.assertEqual(row["authorization"], [dict(address="spender", line=11)])
        self.assertEqual(row["call"]["args"][-1], ["false"])

    def test_balance_projection_keeps_the_key(self):
        method = """fn read_balance(e: Env, token: Address) -> i128 {
            let val = read_record(&e).get(token).unwrap_optimized();
            val.balance
        }"""
        abi = dict(name="read_balance", inputs=[dict(name="token", type="address")], outputs=["i128"])
        helper = "fn read_record(e:&Env)->Map<Address,Record> {unimplemented!()}"
        row = specs._derive("contracts::read_balance", abi, method, helper, 10)
        self.assertEqual(row["result"]["key"], "token")
        with self.assertRaises(CheckError):
            specs._derive("contracts::read_balance", abi, method.replace("get(token)", "get(other)"), helper, 10)
