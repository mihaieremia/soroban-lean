"""Portable controls for Charon call graphs and exact Rust citations."""
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest

from srbl_core import helper_closure as graph
from srbl_core.evidence import fingerprint


class HelperClosure(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        base = Path(temp.name)
        self.workspace = base / "crate"
        self.workspace.mkdir()
        self.file = self.workspace / "ops.rs"
        self.parent = "pub fn cap() { first(); second() }"
        self.first = "fn first() { second() }"
        self.second = 'fn second() {\r\n    let _ = "☀";\r\n    first();\r\n}'
        self.file.write_bytes(("impl Plan {\r\n  " + self.parent + "\r\n}\r\n" + self.first +
                               "\r\n" + self.second + "\r\ncontractimport!();\r\n").encode())
        self.path = base / "scan" / "native" / "contract.llbc"
        self.path.parent.mkdir(parents=True)
        self.attempt = dict(mode="native", flags=dict(charon=["--dest-file", str(self.path)]),
                            stages=[dict(stage="charon", status="passed"), dict(stage="aeneas", status="failed")])
        self.endpoint = dict(name="cap", generated_roots=[
            dict(path="p::cap", file="ops.rs", line=2, local=True, body_available=True)])
        self.project = dict(endpoints=[self.endpoint], attempts=[self.attempt],
                            wasm=dict(path=str(base / "scan" / "p.wasm")))
        self.scan = dict(workspace=str(self.workspace), packages={"p": self.project})

    def prepare(self, extra_calls=(), file="ops.rs", pinned=True):
        def fn(ident, name, line, end_line, end_col, calls=(), local=True, body=True):
            meta = dict(name=[dict(Ident=[part, 0]) for part in name.split("::")],
                        span=dict(Untagged=dict(data=dict(file_id=1,
                            beg=dict(line=line, col=2 if ident == 1 else 0),
                            end=dict(line=end_line, col=end_col)))),
                        is_local=local, attr_info=dict(public=ident == 1, attributes=[]))
            rows = [dict(Call=dict(call=dict(func={"Regular": dict(kind=dict(Fun=i))} if i else {})))
                    for i in calls]
            return dict(def_id=ident, item_meta=meta, body=dict(Structured=rows) if body else "Opaque")

        functions = [
            fn(0, "p::__cap::invoke_raw", 1, 1, 1, [1]),
            fn(1, "p::cap", 2, 2, len(self.parent)+2, [2, 3]),
            fn(2, "p::ops::first", 4, 4, len(self.first), [3]),
            fn(3, "p::ops::second", 5, 8, 1, [2, 4, *extra_calls]),
            fn(4, "sdk::storage", 1, 1, 1, [5], local=False),
            fn(5, "p::hidden", 1, 1, 1, body=False),
            fn(6, "p::client::get", 9, 9, len("contractimport!();")),
        ]
        data = dict(files=[dict(id=1, name=dict(Local=file))], fun_decls=functions,
                    trait_decls=[], trait_impls=[])
        self.path.write_text(json.dumps(dict(translated=data)))
        self.attempt["artifacts"] = {"contract.llbc": graph.digest(self.path)} if pinned else {}

    def row(self):
        return graph.resolve(self.scan)["p::cap"]

    def test_static_graph_cycles_deduplication_and_source_hashes(self):
        self.prepare()
        result = self.row()
        self.assertEqual(result["status"], "complete")
        first, second = result["helpers"]
        self.assertEqual(first["source"], self.first)
        self.assertEqual(second["source"], self.second)
        self.assertEqual(second["called_by"], ["p::cap", "p::ops::first"])
        self.assertEqual(second["source_sha256"], graph.digest(self.file))
        pin = sha256(self.second.encode()).hexdigest()
        self.assertEqual(second["citation"], f"ops.rs#L5-L8 sha256={pin}")
        self.assertEqual(result["external"], ["sdk::storage"])
        self.assertEqual(result["unresolved"], [])
        receipt = graph.receipt(result)
        self.assertNotIn(self.first, json.dumps(receipt))
        self.assertEqual(receipt.pop("sha256"), fingerprint(receipt))
        self.file.write_bytes(self.file.read_bytes().replace("☀".encode(), "☁".encode()))
        self.assertNotEqual(self.row()["sha256"], result["sha256"])

    def test_macro_sites_unresolved_calls_and_opaque_functions_are_not_helpers(self):
        self.prepare([5, 6, 777, None])
        result = self.row()
        self.assertEqual(result["status"], "partial")
        self.assertEqual(len(result["helpers"]), 2)
        site, = result["generated"]
        self.assertEqual(site["path"], "p::client::get")
        self.assertNotIn("source", site)
        for word in ("opaque local", "unresolved calls", "missing static", "generated"):
            self.assertTrue(any(word in issue for issue in result["unresolved"]))

    def test_pins_and_dispatcher_binding(self):
        self.prepare(pinned=False)
        self.assertEqual(self.row()["status"], "partial")
        self.prepare()
        self.path.write_bytes(self.path.read_bytes() + b"\n")
        self.assertEqual(self.row()["status"], "open")
        self.prepare()
        self.endpoint["generated_roots"][0]["line"] = 4
        self.assertEqual(self.row()["helpers"], [])

    def test_out_of_workspace_files_and_scoped_only_retries(self):
        (self.workspace.parent / "other.rs").write_bytes(self.file.read_bytes())
        self.prepare(file="../other.rs")
        self.endpoint["generated_roots"][0]["file"] = "../other.rs"
        self.assertEqual(self.row()["helpers"], [])
        self.attempt["flags"]["charon"] += ["--start-from", "p::cap"]
        self.assertEqual(self.row()["status"], "open")
