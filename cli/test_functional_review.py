"""Portable controls for independent review of successful-call observations."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from srbl_core import functional_review as fr, obligations
from srbl_core.execution import digest


TARGET = "pool::submit"


class FunctionalReview(TestCase):
    def setUp(self):
        self.abi = dict(name="submit", inputs=[dict(name=n, type="address") for n in ("spender", "from")],
                        outputs=["Positions"])
        self.method = dict(method="""fn submit(e: Env, spender: Address, from: Address) -> Positions {
            spender.require_auth();
            if from != spender { from.require_auth(); }
            pool::execute_submit(&e, &from, &spender, false)
        }""", source_sha256="1"*64, method_sha256="2"*64, line=10)
        self.helper = dict(path="pool::logic::execute_submit", called_by=[TARGET], citation="logic.rs#L1")
        self.graph = dict(sha256="3"*64, root=dict(path=TARGET), helpers=[
            dict(self.helper, source="""fn execute_submit(e:&Env,from:&Address,spender:&Address,
                    flag:bool) -> Positions { implementation() }""")])
        self.ep = dict(source=dict(line=10))
        self.rec = obligations._seal(dict(
            source="inferred", intent="inferred", status="open", predicate=None, locked=False,
            entrypoints=[TARGET], abi={TARGET: self.abi}, ai_review=dict(status="open", issues=["partial"]),
            assumptions=[], dependencies=dict(source_locations={TARGET: self.ep["source"]},
                                              helper_closures={TARGET: self.graph["sha256"]},
                                              rust_sources={TARGET: self.method["source_sha256"]})))
        self.spec = obligations._seal(dict(
            format="srbl-functional-spec-v1", target=TARGET, abi=deepcopy(self.abi), source=self.ep["source"],
            helper=deepcopy(self.helper), signature=dict(inputs=["&Env", "&Address", "&Address", "bool"],
                                                         output="Positions"),
            call=dict(path="pool::execute_submit", args=[["&", "e"], ["&", "from"], ["&", "spender"], ["false"]],
                      line=13), authorization=[dict(address="spender", line=11)], result=dict(kind="return"),
            assumptions=list(fr._ASSUMPTIONS), intent="inferred", proof="open", review="open", domain="success",
            record_sha256=self.rec["sha256"], closure_sha256=self.graph["sha256"], correspondence="open",
            locked=False))

    def review(self, spec):
        with patch.object(fr, "_evidence", return_value=(self.abi, self.method, self.graph, "4"*64, "5"*64)):
            return fr.review({}, TARGET, self.rec, self.ep, spec)

    def test_scoped_support_preserves_discovery_review(self):
        before = deepcopy(self.rec)
        result = self.review(self.spec)
        self.assertEqual(self.rec, before)
        self.assertEqual(result["status"], "supported")
        self.assertEqual(result["proof"], "open")
        self.assertEqual(result["correspondence"], "open")
        self.assertEqual(result["spec_sha256"], self.spec["sha256"])
        obligations._check(result)

    def test_resealed_overclaims_rejected(self):
        for change in (
                dict(authorization=[dict(address="from", line=12)]),
                dict(authorization=[]), dict(result=dict(kind="unit")),
                dict(call=dict(self.spec["call"], args=[["true"]])),
                dict(call=dict(self.spec["call"], line=14)),
                dict(helper=dict(self.helper, citation="other.rs#L1")),
                dict(assumptions=[]), dict(domain="all"), dict(locked=0), dict(proof="proved"),
                dict(signature=dict(self.spec["signature"], output="u32")), dict(unknown_field="test")):
            with self.subTest(change=change):
                result = self.review(obligations._seal(dict(self.spec, **change)))
                self.assertEqual(result["status"], "open")
                self.assertTrue(result["issues"])

    def test_changed_return_path_rejected(self):
        self.method["method"] = self.method["method"].replace("false)", "false); other()")
        self.assertEqual(self.review(self.spec)["status"], "open")

    def test_conditional_authorization_rejected(self):
        self.method["method"] = self.method["method"].replace("spender.require_auth();",
                                                              "if cond { spender.require_auth(); }")
        self.assertEqual(self.review(self.spec)["status"], "open")

    def test_ambiguous_or_indirect_callee_rejected(self):
        self.graph["helpers"] *= 2
        self.assertEqual(self.review(self.spec)["status"], "open")
        self.graph["helpers"] = self.graph["helpers"][:1]
        self.graph["helpers"][0]["called_by"] = ["pool::unrelated"]
        self.assertEqual(self.review(self.spec)["status"], "open")

    def test_missing_or_changed_artifacts_fail_closed(self):
        self.assertEqual(fr.review({}, TARGET, self.rec, self.ep, self.spec)["status"], "open")
        self.assertEqual(fr.review({}, TARGET, self.rec, self.ep, None)["status"], "open")
        self.assertEqual(fr.review({}, "p::f", {}, {}, {})["status"], "open")

    def test_artifact_digest_mismatch_stops_before_cache(self):
        with TemporaryDirectory() as tmp, patch.object(fr, "_inventory") as cache:
            root = Path(tmp).resolve()
            wasm, llbc = root / "pool.wasm", root / "native/contract.llbc"
            llbc.parent.mkdir()
            wasm.write_bytes(b"wasm")
            llbc.write_bytes(b"original")
            project = dict(wasm=dict(path=str(wasm), sha256=digest(wasm)), attempts=[dict(
                mode="native", flags=dict(charon=["--dest-file", str(llbc)]),
                artifacts={"contract.llbc": digest(llbc)})])
            llbc.write_bytes(b"changed")
            result = fr.review(dict(packages=dict(pool=project)), TARGET, self.rec, self.ep, self.spec)
            self.assertEqual(result["status"], "open")
            self.assertEqual(result["issues"], ["unbound compiler artifacts"])
            cache.assert_not_called()

    def test_generics_and_tuple_types(self):
        sig = fr._signature("pub fn f(x:&Map<Address,Record>, y:Vec<u32>,)->(i128,i128) { todo!() }", "f")
        self.assertEqual(sig, dict(inputs=["&Map<Address,Record>", "Vec<u32>"], output="(i128,i128)"))
