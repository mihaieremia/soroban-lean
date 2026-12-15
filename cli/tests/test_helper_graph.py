"""Portable controls plus an opt-in round trip through the installed Charon."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from srbl_core import helper_graph
from srbl_core.evidence import fingerprint
from srbl_core.execution import binaries, digest


def call(target, refs=()):
    kind = {"Fun": target} if isinstance(target, int) else target
    generics = dict(trait_refs=[dict(skip_binder=ref) for ref in refs])
    return dict(Call=dict(call=dict(func=dict(Regular=dict(kind=kind, generics=generics)))))


def fn(i, name, body=(), local=True):
    meta = dict(name=[dict(Ident=[k, 0]) for k in name.split("::")], is_local=local,
                span=dict(Untagged=dict(data=dict(file_id=0, beg=dict(line=i, col=0)))))
    return dict(def_id=i, item_meta=meta, body=dict(Structured=body) if body is not None else "Opaque")


class HelperGraph(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name).resolve()
        self.path = self.base / "native/contract.llbc"
        self.path.parent.mkdir()
        self.attempt = dict(mode="native", flags=dict(charon=["--dest-file", str(self.path)]),
                            stages=[dict(stage="charon", status="passed")])
        self.endpoint = dict(name="top", generated_roots=[
            dict(path="p::top", file="src/lib.rs", line=1, local=True, body_available=True)])
        self.project = dict(endpoints=[self.endpoint], attempts=[self.attempt],
                            wasm=dict(path=str(self.base / "p.wasm")))
        self.scan = dict(packages={"p": self.project})
        self.functions = [
            fn(0, "p::__top::invoke_raw", [call(1)]),
            fn(1, "p::top", [call(2)]),
            fn(2, "p::inner::helper", [call(3)]),
            fn(3, "other::recurse", [call(2)], local=False),
        ]
        self.data = dict(files=[dict(id=0, name=dict(Local="src/lib.rs"))], fun_decls=self.functions,
                         trait_impls=[])

    def pin(self):
        self.path.write_text(json.dumps(dict(translated=self.data)))
        self.attempt["artifacts"] = {"contract.llbc": digest(self.path)}

    def row(self):
        return helper_graph.graph(self.scan)["p::top"]

    def test_external_recursion_and_pins(self):
        self.pin()
        row = self.row()
        self.assertEqual(row["status"], "resolved")
        self.assertEqual([x["id"] for x in row["nodes"]], [1, 2, 3])
        self.assertEqual(row["nodes"][-1]["disposition"], "external_extracted")
        self.assertEqual(row["nodes"][-1]["calls"], [2])
        self.assertEqual(row["llbc_sha256"], digest(self.path))
        self.assertEqual(row.pop("sha256"), fingerprint(row))
        self.path.write_text("{}")
        self.assertIn("digest mismatch", self.row()["unresolved"][0])
        self.path.unlink()
        self.assertEqual(self.row()["status"], "open")
        self.pin()
        self.attempt["artifacts"] = {}
        self.assertIn("missing LLBC digest", self.row()["unresolved"])
        self.pin()
        self.endpoint["generated_roots"][0]["line"] = 44
        self.assertEqual(self.row()["root"], None)

    def test_opaque_missing_drop_and_function_pointer(self):
        self.functions.extend([fn(4, "p::cb", None), fn(5, "sdk::drop", None, local=False)])
        self.functions[3]["body"]["Structured"] += [
            dict(FnDef=dict(skip_binder=dict(kind=dict(Fun=4)))),
            dict(Drop=dict(fn_ptr=dict(kind=dict(Fun=5)))),
            call(900), dict(Call=dict(call=dict(func=dict(Dynamic=[]))))]
        self.pin()
        result = self.row()
        self.assertEqual(result["status"], "open")
        nodes = {n["id"]: n for n in result["nodes"]}
        self.assertEqual(nodes[3]["disposition"], "unresolved_dispatch")
        self.assertEqual(nodes[4]["disposition"], "opaque_local")
        self.assertEqual(nodes[4]["via"], "potential")
        self.assertEqual(nodes[5]["disposition"], "opaque_external")
        self.assertEqual(nodes[5]["via"], "static")
        self.assertEqual(nodes[900]["disposition"], "missing")

    def test_closure_and_trait_deduplication(self):
        self.data["trait_impls"] = [
            dict(def_id=17, src=dict(Closure=dict(kind="FnOnce")), impl_trait=dict(id=7),
                 methods=[dict(skip_binder=dict(id=4))]),
            dict(def_id=18, src="Normal", impl_trait=dict(id=8),
                 methods=[dict(skip_binder=dict(id=5))])]
        self.data["shared"] = [
            dict(Value=[1, dict(kind=dict(TraitImpl=dict(id=17)), trait_decl_ref=dict(id=7))]),
            dict(Value=[2, dict(kind=dict(TraitImpl=dict(id=18)), trait_decl_ref=dict(id=8))])]
        self.functions[1] = fn(1, "p::top", [call(2, [dict(Deduplicated=1)]),
                                            call(dict(Trait=[dict(Deduplicated=2), 0]))])
        self.functions.extend([fn(4, "p::top::call_once", [call(6)]), fn(5, "p::trait_method"),
                               fn(6, "p::closure_helper", None)])
        self.pin()
        row = self.row()
        self.assertEqual(row["status"], "open")
        self.assertEqual(row["nodes"][0]["calls"], [2, 5])
        self.assertEqual(row["nodes"][0]["closures"], [4])
        self.assertEqual(row["nodes"][-1]["via"], "potential")
        self.assertIn("opaque_local", row["unresolved"][0])
        self.data["shared"] = []
        self.pin()
        self.assertEqual(self.row()["nodes"][0]["unresolved_calls"], 2)

    def test_closure_capture_without_a_trait_dictionary(self):
        self.data["type_decls"] = [dict(def_id=4, kind=dict(Struct=[dict(name="_0")]),
            src=dict(Closure=dict(info=dict(kind="FnOnce", closure_body=dict(id=5)))))]
        operands = [dict(Move=dict(kind=dict(Local=6)))]
        self.functions[1] = fn(1, "p::top", [dict(Aggregate=[dict(Adt=[dict(id=4), None, None]), operands])])
        self.functions.append(fn(5, "p::top::call_once", [call(2)]))
        self.pin()
        row = self.row()
        self.assertEqual(row["status"], "resolved")
        self.assertEqual(row["nodes"][0]["closures"], [5])
        self.assertEqual(row["nodes"][0]["captures"][0]["operands_sha256"], fingerprint(operands))
        operands.clear()
        self.pin()
        self.assertEqual(self.row()["status"], "open")

    def test_scoped_retries_fail_closed_and_preserve_endpoints(self):
        self.pin()
        self.attempt["flags"]["charon"].append("--start-from=p::top")
        self.project["endpoints"].append(dict(name="other"))
        result = helper_graph.graph(self.scan)
        self.assertEqual(set(result), {"p::top", "p::other"})
        self.assertTrue(all(r["status"] == "open" and not r["nodes"] for r in result.values()))

    @unittest.skipUnless(os.environ.get("SRBL_E2E") == "1", "requires installed Charon")
    def test_real_charon_closure_dictionary_and_hidden_helper(self):
        (self.base / "Cargo.toml").write_text('[package]\nname="p"\nversion="0.1.0"\nedition="2021"\n')
        (self.base / "src").mkdir()
        (self.base / "src/lib.rs").write_text("""#![no_std]
fn hidden(x:u32)->u32 { x + 1 }
pub fn top(x:u32)->u32 { Some(x).map(|v| hidden(v + x)).unwrap() }
pub mod __top { pub fn invoke_raw(x:u32)->u32 { super::top(x) } }
""")
        subprocess.run([binaries()[0], "cargo", "--preset=aeneas", "--dest-file", self.path], cwd=self.base,
                       env=dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="1"), check=True, timeout=90)
        self.attempt["artifacts"] = {"contract.llbc": digest(self.path)}
        self.endpoint["generated_roots"][0]["line"] = 3
        row = self.row()
        nodes = {n["id"]: n for n in row["nodes"]}
        self.assertIn(row["root"], nodes, row["unresolved"])
        closure, = nodes[row["root"]]["closures"]
        self.assertIn("p::hidden", [nodes[i]["path"] for i in nodes[closure]["calls"]])
        self.assertEqual(nodes[closure]["via"], "potential")
        self.assertEqual(nodes[row["root"]]["captures"][0]["arity"], 1)
        self.assertEqual(row["status"], "open")  # Option::map is opaque.


if __name__ == "__main__":
    unittest.main()
