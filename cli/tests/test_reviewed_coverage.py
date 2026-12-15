"""Portable controls for disjoint proof coverage. No live providers or compilers."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from srbl_core import hybrid, obligations, reviewed_coverage as coverage
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, digest, write_json


class Coverage(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.run = self.root / "run"
        out = self.run / "scan/example"
        out.mkdir(parents=True)
        wasm = out / "example.wasm"
        wasm.write_bytes(b"fixture")
        lock = self.root / "Cargo.lock"
        lock.touch()
        self.abi = [dict(name=name, inputs=[], outputs=["u32"]) for name in "abcd"]
        project = dict(wasm=dict(path=str(wasm), sha256=digest(wasm)), status="discovered",
                       endpoints=[dict(name=a["name"], abi=a) for a in self.abi])
        self.scan = dict(status="completed", workspace=str(self.root), packages={"example": project})
        self.index = {}
        self.fresh = dict(resolved={}, closures={})
        records = []
        for abi in self.abi:
            target = "example::" + abi["name"]
            source = dict(status="resolved", source_sha256="abc")
            closure = dict(helpers=[], unresolved=[], status="complete", sha256="def")
            self.fresh["resolved"][target] = source
            self.fresh["closures"][target] = closure
            self.index[target] = dict(source=source, closure=closure, abi_sha256=fingerprint(abi),
                                      translation="translated")
            records.append(obligations._seal(dict(entrypoints=[target], abi={target: abi})))
        self.index["example::d"].update(translation="adapter_required", codec_translation={})
        self.plan = obligations._seal(dict(selected=list(self.index), excluded=[], obligations=records))
        write_json(self.run / "plan.json", self.plan)
        write_json(self.run / "scan/report.json", self.scan)
        repo = dict(inventory=list(self.index), endpoint_index=self.index)
        report = dict(format=hybrid.FORMAT, repository=repo, config=dict(workspace=str(self.root), soroban_lean=str(self.root)),
                      inputs=dict(lock=digest(lock), sources={}),
                      artifacts={f: digest(self.run / f) for f in ("plan.json", "scan/report.json")})
        write_json(self.run / "hybrid.json", dict(report, sha256=fingerprint(report)))
        for module, name, result in ((coverage.automatic, "workspace_inputs", {}),
                                     (coverage.repository, "index_sources", self.fresh),
                                     (coverage.extraction, "inventory", self.abi)):
            mock = patch.object(module, name, return_value=result)
            mock.start()
            self.addCleanup(mock.stop)

    def verify(self, receipts=(), **kwargs):
        return coverage.check(self.run, self.run / "plan.json", receipts, **kwargs)

    def test_inventory_exhaustive_without_proofs(self):
        result = self.verify(expected_count=4, diagnostics={"example::a": ["No local binding."]})
        self.assertEqual((result["source_proved"], result["open"]), (0, 4))
        self.assertIn("No local binding.", result["endpoints"]["example::a"]["reasons"])
        self.assertIn("SDK conversions remain opaque.", result["endpoints"]["example::d"]["reasons"])
        with self.assertRaises(CheckError):
            self.verify(expected_count=3)
        self.abi.pop()
        with self.assertRaisesRegex(CheckError, "Wasm ABI"):
            self.verify()

    def test_changed_source_graph_or_wasm_rejected(self):
        row = self.fresh["closures"]["example::a"]
        row["sha256"] = "changed"
        with self.assertRaisesRegex(CheckError, "helper graph"):
            self.verify()
        row["sha256"] = "def"
        self.fresh["resolved"]["example::a"]["source_sha256"] = "changed"
        with self.assertRaisesRegex(CheckError, "method"):
            self.verify()
        (self.run / "scan/example/example.wasm").write_bytes(b"other")
        with self.assertRaisesRegex(CheckError, "Wasm artifact"):
            self.verify()

    def test_credit_once_and_never_promote_models(self):
        def proof(name, scope, origin="reviewed_hypothesis"):
            return dict(name=name, scope=scope, origin=origin, replay_sha256=name)

        def item(letter, result):
            return dict(frozen=dict(target="example::" + letter), result=result)

        proofs = [item("a", proof("f", "source")), item("a", proof("f", "source")),
                  item("a", proof("g", "model")), item("b", proof("h", "model")),
                  item("c", proof("i", "source", "source_projection")), item("d", proof("j", "conditional"))]
        with patch.object(coverage, "_verify", side_effect=lambda r, *args: r["result"]):
            result = self.verify(proofs)
            self.assertEqual((result["total"], result["source_proved"], result["reviewed_source_proved"],
                              result["model_checked"], result["conditional_checked"], result["open"]),
                             (4, 2, 1, 1, 1, 0))
            self.assertEqual(len(result["endpoints"]["example::a"]["proofs"]), 2)
            self.assertEqual(result["any_scope"], dict(source=2, conditional=1, model=2, any=4, overlap=1))
            mixed = self.verify(proofs + [item("b", proof("k", "conditional"))])
            self.assertEqual(mixed["any_scope"], dict(source=2, conditional=2, model=2, any=4, overlap=2))
            self.assertEqual((mixed["model_checked"], mixed["conditional_checked"]), (0, 2))
            with self.assertRaisesRegex(CheckError, "reused"):
                self.verify(proofs + [item("b", proof("f", "source"))])
            with self.assertRaisesRegex(CheckError, "outside"):
                self.verify([item("x", proof("f", "source"))])

    def test_prevent_unrelated_projection_or_replaced_proof(self):
        inputs = dict(prelude="", proofs={"X": "by rfl"})
        args = dict(statement="f x = x", scope="source", assumptions=[], coverage="Identity.")
        frozen = dict(**args, origin="source_projection", bindings={"prelude_sha256": sha256(b"").hexdigest()})
        item = dict(**args, name="X", prelude="", proof="by rfl", bindings={})
        self.assertTrue(coverage._match(item, frozen, "X", inputs, {}))
        for key in ("statement", "prelude", "proof", "coverage", "name", "scope"):
            with self.subTest(key=key):
                self.assertFalse(coverage._match(dict(item, **{key: "changed"}), frozen, "X", inputs, {}))
        with patch("srbl_core.reviewed_workflow.mapped", return_value=False):
            self.assertFalse(coverage._match(item, dict(frozen, origin="reviewed_hypothesis"), "X", inputs, {}))

    def test_reject_opaque_native_call_without_resolution(self):
        root = dict(file="src/lib.rs", line=10, path="example::a")
        ep = dict(status="translated", generated_roots=[root], evidence=[
            dict(mode="native", rust=root["path"], file=root["file"], line=root["line"],
                 missing_function_ids=[], unresolved_calls=1)])
        endpoint = dict(translation="translated", closure=dict(status="complete", root=root))
        with self.assertRaisesRegex(CheckError, "unresolved helper"):
            coverage._native("example::a", ep, endpoint, self.scan, {})

    def test_native_conditional_law_binds_native_extraction_only(self):
        root = dict(file="src/lib.rs", line=10, path="example::a")
        ep = dict(status="translated", generated_roots=[root], evidence=[
            dict(mode="native", rust=root["path"], file=root["file"], line=root["line"],
                 missing_function_ids=[], unresolved_calls=1)])
        endpoint = dict(translation="translated", closure=dict(status="partial", root=root))
        bindings = dict(funs_sha256="a"*64, llbc_sha256="b"*64)
        with patch.object(coverage, "_native") as native:
            coverage._conditional("example::a", ep, endpoint, self.scan, bindings, self.run, {})
            native.assert_called_once_with("example::a", ep, endpoint, self.scan, bindings, premises=True)
            for key in ("normalized_llbc_sha256", "recovered_llbc_sha256", "codec_llbc_sha256", "modules_sha256"):
                with self.assertRaisesRegex(CheckError, "derivative extraction"):
                    coverage._conditional("example::a", ep, endpoint, self.scan,
                                          dict(bindings, **{key: "c"*64}), self.run, {})
            with self.assertRaisesRegex(CheckError, "derivative extraction"):
                coverage._conditional("example::a", ep, dict(endpoint, boundary_translation={}),
                                      self.scan, bindings, self.run, {})
        # Source credit still refuses the same partial graph.
        with self.assertRaisesRegex(CheckError, "unresolved helper"):
            coverage._native("example::a", ep, endpoint, self.scan, bindings)

    def test_receipt_requires_same_frozen_file_and_lean_dependencies(self):
        folder = self.root / "claim-001/lean"
        folder.mkdir(parents=True)
        args = dict(statement="a = b", assumptions=[], scope="model", coverage="Equality.",
                    bindings={"prelude_sha256": sha256(b"").hexdigest()})
        stmt_pin = sha256(args["statement"].encode()).hexdigest()
        frozen = dict(**args, target="example::a", statement_sha256=stmt_pin, sha256="frozen",
                      origin="reviewed_hypothesis")
        candidate = dict(**args, name="X", prelude="", proof="by rfl")
        check = dict(status="passed", replay="passed", directory=str(folder), statement_text_sha256={"X": stmt_pin},
                     dependencies={"fixture": "original"}, sha256="check")
        receipt = dict(frozen=frozen, name="X", check=check, directory=str(folder))
        write_json(folder.parent / "frozen.json", frozen)
        write_json(folder.parent / "receipt.json", receipt)
        write_json(folder / "inputs.json", dict(prelude="", statements={"X": "a = b"}, proofs={"X": "by rfl"}))
        with (patch("srbl_core.reviewed_claims.validate"), patch("srbl_core.reviewed_replay.validate"),
              patch("srbl_core.reviewed_claims.models", return_value=[candidate]),
              patch("srbl_core.reviewed_replay.dependencies", return_value=check["dependencies"]) as deps):
            self.assertEqual(self.verify([receipt])["model_checked"], 1)
            deps.return_value = {"fixture": "changed"}
            with self.assertRaisesRegex(CheckError, "changed Lean dependencies"):
                self.verify([receipt])
            write_json(folder.parent / "frozen.json", dict(frozen, statement="True"))
            with self.assertRaisesRegex(CheckError, "different frozen proposition"):
                self.verify([receipt])


    def test_extensions_regenerated_once_per_target_and_per_coverage_run(self):
        items, receipts = [], []
        for name in ("X", "Y"):
            folder = self.root / name / "lean"
            folder.mkdir(parents=True)
            args = dict(statement="a = b", assumptions=[], scope="conditional", coverage=name,
                        bindings={"prelude_sha256": sha256(b"").hexdigest()})
            stmt_pin = sha256(args["statement"].encode()).hexdigest()
            frozen = dict(**args, target="example::d", statement_sha256=stmt_pin, sha256="frozen-" + name,
                          origin="source_projection")
            items.append(dict(**args, name=name, prelude="", proof="by rfl"))
            check = dict(status="passed", replay="passed", directory=str(folder), statement_text_sha256={name: stmt_pin},
                         dependencies={}, sha256="check-" + name)
            receipt = dict(frozen=frozen, name=name, check=check, directory=str(folder))
            receipts.append(receipt)
            write_json(folder.parent / "frozen.json", frozen)
            write_json(folder.parent / "receipt.json", receipt)
            write_json(folder / "inputs.json", dict(prelude="", statements={name: "a = b"}, proofs={name: "by rfl"}))
        with (patch("srbl_core.reviewed_claims.validate_source"), patch.object(coverage, "_conditional") as links,
              patch("srbl_core.reviewed_replay.validate") as replay,
              patch("srbl_core.reviewed_replay.dependencies", return_value={}),
              patch("srbl_core.reviewed_extensions.candidates", side_effect=lambda *a: iter(items)) as generate):
            result = self.verify(receipts)
            self.assertEqual(len(result["endpoints"]["example::d"]["proofs"]), 2)
            self.assertEqual(result["conditional_checked"], 1)
            self.assertEqual((generate.call_count, links.call_count, replay.call_count), (1, 2, 2))
            items.pop()
            with self.assertRaisesRegex(CheckError, "cannot regenerate"):
                self.verify(receipts)
            self.assertEqual((generate.call_count, links.call_count, replay.call_count), (2, 4, 4))


class ConditionalArtifact(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.run = Path(temp.name).resolve()
        folder = self.run / "scan/example/codec-1"
        self.lean = folder / "EndpointScan/Funs.lean"
        self.lean.parent.mkdir(parents=True)
        self.lean.write_text("def example.a := 0")
        self.llbc = folder / "contract.llbc"
        self.llbc.write_text("{}")
        self.root = dict(path="example::a", file="src/lib.rs", line=3, local=True, body_available=True)
        self.generated = dict(lean="example.a", status="conditional", proof="open", rust="example::a",
                              file="src/lib.rs", span={"beg": {"line": 3}, "end": {"line": 6}})
        self.endpoint = dict(closure={"root": self.root}, codec_translation=self.generated)
        self.ep = dict(generated_roots=[self.root], codec_translation=self.generated)
        self.attempt = dict(endpoint="a", mode="codec", status="generated", lean=str(self.lean),
                            artifacts={"contract.llbc": digest(self.llbc), "EndpointScan/Funs.lean": digest(self.lean)},
                            flags={"charon": ["--dest-file", str(self.llbc)]})
        self.scan = dict(packages={"example": dict(attempts=[self.attempt])})
        self.bindings = dict(llbc_sha256=digest(self.llbc), funs_sha256=digest(self.lean))
        self.functions = [dict(self.root, span=self.generated["span"], lean_candidates=["example.a"])]

    def verify(self, artifacts=None):
        coverage._conditional("example::a", self.ep, self.endpoint, self.scan,
                              self.bindings, self.run, artifacts or {})

    def test_exact_llbc_lean_and_method_identity(self):
        with patch.object(coverage.extraction, "link_sources", return_value=self.functions):
            self.verify()
            self.functions[0]["lean_candidates"] = ["example.other"]
            with self.assertRaisesRegex(CheckError, "changed conditional method"):
                self.verify()
            self.lean.write_text("def example.a := 1")
            with self.assertRaisesRegex(CheckError, "changed conditional Lean"):
                self.verify()
            self.llbc.write_text("changed")
            with self.assertRaisesRegex(CheckError, "different conditional input LLBC"):
                self.verify()

    def test_derivative_must_start_at_original_failed_method(self):
        self.attempt["status"] = "failed"
        self.bindings.update(normalized_llbc_sha256="b"*64, modules_sha256="c"*64, normalization_sha256="d"*64)
        with patch.object(coverage.extraction, "source_inventory", return_value=self.functions):
            self.verify()
            self.functions[0]["line"] = 4
            with self.assertRaisesRegex(CheckError, "does not contain this method"):
                self.verify()
            self.attempt["endpoint"] = "other"
            with self.assertRaisesRegex(CheckError, "failed LLBC input"):
                self.verify()
            self.bindings["normalized_llbc_sha256"] = self.bindings["llbc_sha256"]
            with self.assertRaisesRegex(CheckError, "normalization"):
                self.verify()

    def test_boundary_report_and_batch_are_pinned(self):
        folder = self.run / "translation-repair/example/boundary"
        folder.mkdir(parents=True)
        batch = folder / "batch-1"
        self.llbc.parent.rename(batch)
        self.attempt.update(mode="boundary", lean=str(batch / "EndpointScan/Funs.lean"),
                            flags={"charon": ["--dest-file", str(batch / "contract.llbc")]})
        self.endpoint.pop("codec_translation")
        self.generated.update(root=self.generated.pop("lean"), batch=1)
        self.endpoint["boundary_translation"] = self.generated
        path = folder / "report.json"
        write_json(path, dict(attempts=[self.attempt], translations={"a": self.generated}))
        with patch.object(coverage.extraction, "link_sources", return_value=self.functions):
            self.verify({str(path.relative_to(self.run)): digest(path)})
            with self.assertRaisesRegex(CheckError, "boundary translation"):
                self.verify()
            self.generated["batch"] = 2
            with self.assertRaisesRegex(CheckError, "boundary translation"):
                self.verify({str(path.relative_to(self.run)): digest(path)})

    def test_derivative_helper_input_and_output_both_pinned(self):
        failed = self.run / "scan/example/codec-original"
        failed.mkdir()
        original = failed / "contract.llbc"
        original.write_text("before")
        self.bindings.update(codec_llbc_sha256=digest(original))
        self.scan["packages"]["example"]["attempts"].append(
            dict(mode="codec", status="failed", endpoint="a", artifacts={"contract.llbc": digest(original)},
                 flags={"charon": ["--dest-file", str(original)]}))
        with (patch.object(coverage.extraction, "link_sources", return_value=self.functions),
              patch.object(coverage.extraction, "source_inventory", return_value=self.functions)):
            with self.assertRaisesRegex(CheckError, "unbound derivative"):
                self.verify()
            self.bindings.update(recovered_llbc_sha256="b"*64, recovered_funs_sha256="c"*64,
                                 normalization_sha256="d"*64)
            self.verify()
            original.write_text("after")
            with self.assertRaisesRegex(CheckError, "different conditional input LLBC"):
                self.verify()
