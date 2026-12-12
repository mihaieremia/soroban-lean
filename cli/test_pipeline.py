"""Portable workspace coverage tests using synthetic build and proof outputs."""
from argparse import ArgumentParser
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.execution import digest, write_json
from srbl_core.pipeline import configure, pipeline, read


class PipelineTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        env = patch.dict(os.environ)
        env.start()
        self.addCleanup(env.stop)
        self.plan = self.root / "plan.json"
        self.lock = self.root / "Cargo.lock"
        self.lock.write_text("lock")
        self.bindings = {}
        self.members = dict(util=dict(status="non_cdylib", contract="util/Cargo.toml"))
        self.packages = {}
        self.add_package("receipt")
        self.edit = lambda prov: None
        self.sequence = 0
        self.parser = ArgumentParser()
        configure(self.parser)
        for tool, fn in (("pipeline.start", self.start), ("pipeline.qualify", self.qualify),
                         ("stateful.stateful", self.stateful)):
            mock = patch("srbl_core." + tool, side_effect=fn)
            mock.start()
            self.addCleanup(mock.stop)

    def add_package(self, name):
        folder = self.root / name
        folder.mkdir()
        (folder / "Cargo.toml").write_text(name)
        wasm = folder / "test.wasm"
        wasm.write_bytes(b"\0asm\1\0\0\0")
        abi = dict(name="read", inputs=[], outputs=["u32"])
        ep = dict(name="read", abi=abi, evidence=[{}], status="translated", blockers=[])
        self.members[name] = dict(status="selected", contract=f"{name}/Cargo.toml")
        self.packages[name] = dict(status="discovered", endpoints=[ep], blockers=[],
                                   wasm=dict(path=str(wasm), sha256=digest(wasm)))
        manifest = dict(version=1, contract="Cargo.toml", audit="audit/Cargo.toml", lean="lean",
                        proof="Check.lean", wasm="test.wasm", module="Audit", lean_modules=False,
                        wasm_test="smoke", assumptions=["model"], properties=[])
        write_json(folder / "srbl.json", manifest)
        goal = dict(id="read", kind="rule", source="policy", statement="read returns zero", endpoints=["read"],
                    inputs="none", requires=["extracted_source"], observations=["value"], assumptions=[],
                    failure="no failure", witness="empty")
        write_json(folder / "goals.json", dict(format="srbl-goals-v1", package=name, goals=[goal]))
        self.bindings[name] = dict(manifest=f"{name}/srbl.json", goals=f"{name}/goals.json")

    def start(self, args):
        folder = args.out / "scan"
        folder.mkdir(parents=True)
        lock = digest(self.lock)
        complete = all(p["status"] == "discovered" for p in self.packages.values())
        scan = dict(workspace=str(self.root), packages=self.packages, members=self.members,
                    status="completed" if complete else "incomplete_inventory", revision={}, package_counts={},
                    lockfile=dict(path=str(self.lock), before_sha256=lock, after_sha256=lock))
        write_json(folder / "report.json", scan)
        return scan

    def provenance(self, name, folder):
        package = self.packages[name]
        contract = dict(name=name, manifest="Cargo.toml", lock_sha256=digest(self.lock),
                        sha256=digest(self.root / name / "Cargo.toml"))
        prov = dict(package=name, packages=dict(contract=contract), wasm_sha256=package["wasm"]["sha256"],
                    endpoints={ep["name"]: dict(abi=ep["abi"]) for ep in package["endpoints"]})
        self.edit(prov)
        folder.mkdir(parents=True)
        write_json(folder / "provenance.json", prov)

    def qualify(self, args):
        for attempt in ("first", "repeat"):
            self.provenance(args.manifest.parent.name, args.out / attempt)
        return dict(status="qualified", sha256="a" * 64, exit_code=0, diagnostics=[])

    def stateful(self, args):
        self.provenance("receipt", args.out / "verification")
        return dict(package="receipt", wasm_sha256=self.packages["receipt"]["wasm"]["sha256"],
                    endpoints=["read"], sha256="b" * 64, exit_code=0, status="checked", diagnostics=[])

    def run_pipeline(self, code, *, plan=True, expect=None):
        self.sequence += 1
        out = self.root / str(self.sequence)
        argv = ["--workspace", str(self.root), "--out", str(out)]
        if expect is not None:
            argv += ["--expect", expect]
        if plan:
            write_json(self.plan, dict(format="srbl-pipeline-v1", packages=self.bindings))
            argv += ["--plan", str(self.plan)]
        result = pipeline(self.parser.parse_args(argv))
        self.assertEqual(result, read(out / "pipeline.json"))
        self.assertEqual(result["exit_code"], code, result)
        self.assertEqual("sha256" in result, code == 0)
        return result

    def test_aggregate_pin(self):
        pin = self.run_pipeline(0)["sha256"]
        self.run_pipeline(0, expect=pin)
        self.run_pipeline(2, expect="bad hash")
        self.add_package("second")
        self.assertIn("pipeline receipt mismatch", self.run_pipeline(4, expect=pin)["diagnostics"][0])

    def test_inventory_and_multiple_receipts(self):
        self.add_package("counter")
        inventory = self.run_pipeline(3, plan=False)
        self.assertEqual(inventory["coverage"]["known_endpoints"], 2)
        self.assertEqual(inventory["coverage"]["qualified_endpoints"], 0)
        self.assertEqual(inventory["members"]["util"]["status"], "non_cdylib")
        complete = self.run_pipeline(0)
        self.assertEqual(complete["coverage"]["qualified_endpoints"], 2)
        self.assertEqual(self.run_pipeline(0)["sha256"], complete["sha256"])
        del self.bindings["counter"]
        self.assertEqual(self.run_pipeline(3)["coverage"]["qualified_endpoints"], 1)
        self.packages["counter"].update(status="build_failed", endpoints=[], error="no build")
        failed = self.run_pipeline(3)
        self.assertEqual(failed["coverage"]["unknown_packages"], 1)
        self.assertIn("no build", failed["packages"]["counter"]["diagnostics"])

    def test_subject_mismatch(self):
        for edit in (lambda p: p.update(wasm_sha256="b" * 64),
                     lambda p: p["endpoints"]["read"]["abi"].update(outputs=["u64"]),
                     lambda p: p["packages"]["contract"].update(manifest="other/Cargo.toml"),
                     lambda p: p["packages"]["contract"].update(lock_sha256="other")):
            self.edit = edit
            self.assertEqual(self.run_pipeline(4)["coverage"]["qualified_endpoints"], 0)

    def test_malformed_binding_or_wrong_contract(self):
        self.add_package("counter")
        for entry in (None, {}, dict(manifest="counter/srbl.json", goals="receipt/goals.json"),
                      dict(self.bindings["receipt"], unknown="ignored"), dict(self.bindings["receipt"], expect=9)):
            self.bindings["receipt"] = entry
            self.assertEqual(self.run_pipeline(2)["coverage"]["qualified_endpoints"], 1)

    def test_unknown_import_blocks_receipt(self):
        wasm = self.packages["receipt"]["wasm"]
        file = Path(wasm["path"])
        file.write_bytes(b"\0asm\1\0\0\0\1\4\1\x60\0\0\2\7\1\1!\1?\0\0")
        wasm["sha256"] = digest(file)
        row = self.run_pipeline(3)["packages"]["receipt"]
        self.assertEqual(row["host"]["imports"][0]["status"], "unknown")

    def test_coverage_requires_formal_scope_per_endpoint(self):
        goals = self.root / "receipt/goals.json"
        doc = read(goals)
        doc["goals"][0]["requires"] = ["wasm_test"]
        write_json(goals, doc)
        self.run_pipeline(3)
        self.bindings["receipt"]["require"] = ["extracted_source"]
        self.run_pipeline(0)
        self.packages["receipt"]["endpoints"].append(dict(
            name="write", abi=dict(name="write"), status="adapter_required", blockers=[], evidence=[]))
        row = self.run_pipeline(3)["packages"]["receipt"]
        self.assertIn("write: missing goal", row["diagnostics"])

    def test_counterexample_is_preserved(self):
        with patch("srbl_core.pipeline.qualify", return_value=dict(exit_code=1, diagnostics=["refuted"])):
            self.assertEqual(self.run_pipeline(1)["packages"]["receipt"]["diagnostics"], ["refuted"])

    def test_adapter_result_distinct_from_source_qualification(self):
        entry = self.bindings["receipt"]
        entry["bridge"] = entry.pop("goals")
        result = self.run_pipeline(0)
        self.assertEqual(result["status"], "qualified_under_adapter")
        self.assertEqual(result["coverage"]["adapter_endpoints"], 1)
        self.assertEqual(result["coverage"]["qualified_endpoints"], 0)
        self.assertEqual(len(result["packages"]["receipt"]["stateful"]), 2)
        self.edit = lambda p: p.update(wasm_sha256="other")
        self.run_pipeline(4)
