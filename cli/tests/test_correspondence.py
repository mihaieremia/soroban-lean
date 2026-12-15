import argparse
import unittest
from pathlib import Path
import tempfile

from srbl_core.execution import CheckError, digest, write_json
from srbl_core.evidence import fingerprint

from srbl_core import correspondence, workflow, repository_report


class StrictEvidence(unittest.TestCase):
    def test_strict_preflight_keeps_separate_inputs(self):
        from unittest.mock import patch
        from srbl_core import scan
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            out = root / "preflight"
            native = root / "native"
            native.mkdir()
            (native / "contract.llbc").write_text("scored")
            args = ["--locked", "--package", "fixture", "--lib", "--features", "a"]
            def stage(name, argv, cwd, dest, timeout):
                self.assertEqual((name, cwd, dest, timeout), ("preflight", root, out, 60))
                self.assertEqual(argv, ["charon", "cargo", "--preset=aeneas", "--dest-file",
                                        out / "contract.llbc", "--", *args])
                (out / "contract.llbc").write_text("unscored")
                return dict(status="passed")
            with patch("srbl_core.extraction.binaries", return_value=("charon", "aeneas")), \
                    patch.object(scan, "scan_stage", side_effect=stage) as call:
                result = scan.dependency_preflight(root, out, 60, args)
                self.assertEqual(result["sha256"], digest(out / "contract.llbc"))
                self.assertEqual((native / "contract.llbc").read_text(), "scored")
                with self.assertRaises(FileExistsError):
                    scan.dependency_preflight(root, out, 60, args)
                call.assert_called_once()

    def test_strict_cli(self):
        parser = argparse.ArgumentParser()
        workflow.configure("repo", parser)
        args = parser.parse_args(["--workspace", "./contract", "--spec", "invariants.json", "--strict"])
        self.assertTrue(args.strict and args.require_coverage)
        self.assertIsNone(args.out)
        self.assertEqual(args.mode, "offline")

    def test_whole_inventory_and_assumption_inheritance(self):
        target = "crate::save"
        package = dict(import_inventory="scanned", assumptions=["model"], codec_status="replayed")
        repo = dict(inventory=[target, "crate::read"],
                    endpoint_index={target: dict(closure=dict(status="complete", unresolved=[]))})
        check = dict(endpoint=target, root="crate.save", scope="source", replay="passed",
                     status="proved_under_assumptions", assumptions=["codec"],
                     statement_sha256="a"*64, proof_sha256="b"*64, frozen_sha256="c"*64)
        row = dict(id="save", status="proved", source_report="proof", intent="locked",
                   replay="passed", entrypoints=[target], predicate={"typed": True}, checks=[check])
        report = dict(repository=repo, assumptions=["extraction"], obligations=[row], independent_judge=False)
        storage = dict(endpoints={target: dict(status="checked_under_model", operations=["set"],
                                              assumptions=["live"])})
        result = correspondence.assessment(report, {"crate": package}, storage)
        self.assertEqual(set(result), set(repo["inventory"]))
        self.assertEqual(result[target]["claims"][0]["level"], "L3")
        self.assertEqual(result[target]["claims"][0]["assumptions"], ["codec"])
        self.assertEqual(result[target]["assumptions"], ["extraction", "model", "live"])
        self.assertIn("source", result["crate::read"]["open"])
        for layer in ("SDK correspondence", "production host", "storage correspondence", "compiled execution"):
            self.assertIn(layer, result[target]["open"])
        check["replay"] = "missing"
        changed = correspondence.assessment(report, {"crate": package}, storage)
        self.assertIn("source", changed[target]["open"])


    def test_compare_pinned_codegen_with_only_output_relocation(self):
        def make(root, body, wrong=False):
            rel = "scan/p/native/contract.llbc"
            path = root / rel
            path.parent.mkdir(parents=True)
            write_json(path, dict(translated=dict(options=dict(dest_file="wrong" if wrong else str(path)),
                                                  body=body)))
            graph = dict(llbc_sha256=digest(path), nodes=[1], status="open")
            graph["sha256"] = fingerprint(graph)
            binding = dict(dependency_graph=graph)
            data = dict(endpoints={"p::read": binding})
            write_json(root / "storage.json", data)
            strict = dict(storage_report="storage.json", endpoints={
                "p::read": dict(dependencies=correspondence.dependency_summary(binding))})
            return dict(strict=strict, artifacts={rel: digest(path), "storage.json": digest(root / "storage.json")})

        with tempfile.TemporaryDirectory() as work:
            root = Path(work).resolve()
            first = make(root / "a", 1)
            second = make(root / "b", 1)
            self.assertNotEqual(first, second)
            view = correspondence.replay_view(first, root / "a")
            self.assertEqual(view, correspondence.replay_view(second, root / "b"))
            self.assertNotEqual(view, correspondence.replay_view(make(root / "c", 2), root / "c"))
            self.assertNotEqual(view, correspondence.replay_view(make(root / "d", 1, True), root / "d"))
            (root / "a/scan/p/native/contract.llbc").write_text("{}")
            with self.assertRaises(CheckError):
                correspondence.replay_view(first, root / "a")


    def test_strict_report_detects_workspace_and_library_drift(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            (folder / "correspondence").mkdir()
            (folder / "lib.rs").write_text("v1")
            (folder / "Storage.lean").write_text("v1")
            (folder / "Cargo.lock").write_text("v1")
            strict = dict(format="srbl-correspondence-v1", endpoints={"p::read": {}}, packages={},
                          status="incomplete")
            path = folder / "correspondence/report.json"
            write_json(path, strict)
            source = folder / "proof.json"
            write_json(source, dict(direct_imports={"Storage.lean": digest(folder / "Storage.lean")}))
            report = dict(strict=strict, repository=dict(inventory=["p::read"]), sha256="test",
                          config=dict(workspace=work, soroban_lean=work),
                          artifacts={"correspondence/report.json": digest(path), "proof.json": digest(source)},
                          inputs=dict(sources={"lib.rs": digest(folder / "lib.rs")}, lock=digest(folder / "Cargo.lock"),
                                      spec=None, design=None),
                          obligations=[dict(model_evidence={"replay":"passed"}, model_report="proof.json")],
                          exit_code=3)
            self.assertEqual(correspondence.inspect(folder, report)["exit_code"], 3)
            for name in ("Storage.lean", "lib.rs", "Cargo.lock"):
                (folder / name).write_text("v2")
                result = correspondence.inspect(folder, report)
                self.assertEqual(result["exit_code"], 4)
                self.assertEqual(result["changed"], [str(folder / name)])
                (folder / name).write_text("v1")
            report["repository"]["inventory"].append("p::missing")
            with self.assertRaises(CheckError):
                correspondence.inspect(folder, report)


    def test_strict_junit_and_model_progress(self):
        import xml.etree.ElementTree as ET
        claim = dict(id="supply", status="open", intent="locked", source="invariant",
                     entrypoints=["p::read"], predicate={"kind": "invariant"}, model_report="model.json",
                     model_evidence=dict(replay="passed", statements={"T": "sha"},
                                         obligations=[dict(kind="simulation", status="open")]))
        report = dict(repository=dict(inventory=["p::read"], inferences=[]), assumptions=[], obligations=[claim],
                      independent_judge=False, status="incomplete", exit_code=3, mode="offline", diagnostics=[],
                      require_coverage=True, strict=dict(status="incomplete", packages={}, endpoints={
                          "p::read": dict(storage_status="checked_under_model", open=["production host"],
                                         dependencies=dict(unresolved=2))}))
        with tempfile.TemporaryDirectory() as work:
            report["strict"]["packages"]["p"] = dict(native_codec=dict(status="conditional", slots={
                "read::input:0": dict(status="conditional", dependency="SDKVal.sdk_bool"),
                "read::output:0": dict(status="open", reason="missing dictionary")}))
            _, md, xml = repository_report.render(Path(work), report)
            self.assertIn("read::input:0 · conditional · SDKVal.sdk_bool", md.read_text())
            self.assertIn("read::output:0 · open · missing dictionary", md.read_text())
            self.assertIn("Model replay **passed**", md.read_text())
            self.assertIn("1 open obligation", md.read_text())
            case = ET.parse(xml).find("testcase[@classname='srbl.correspondence']/failure")
            self.assertEqual(case.text, "production host")


if __name__ == "__main__":
    unittest.main()
