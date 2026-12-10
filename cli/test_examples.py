"""Opt-in end-to-end checks for the installed srbl command."""

from contextlib import contextmanager, nullcontext
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


@unittest.skipUnless(os.environ.get("SRBL_E2E") == "1", "requires Stellar, Aeneas, and Lean")
class ExampleVerificationTests(unittest.TestCase):
    def cli(self, *args, expected=0):
        executable = os.environ.get("SRBL_BIN", "srbl")
        result = subprocess.run([executable, *map(str, args), "--json"], cwd=ROOT,
                                capture_output=True, text=True, timeout=600)
        if result.returncode != expected:
            details = result.stdout + result.stderr
            if args[0] == "verify" and "--out" in args:
                output = Path(args[args.index("--out") + 1])
                report_path = output / "report.json"
                if report_path.is_file():
                    stages = json.loads(report_path.read_text())["stages"]
                    if stages:
                        log = output / f"{stages[-1]['name']}.log"
                        if log.is_file():
                            details += "\n" + "\n".join(log.read_text().splitlines()[-25:])
            self.fail(f"Expected exit {expected}, got {result.returncode}\n{details}")
        return json.loads(result.stdout)

    def test_examples(self):
        cases = {
            "fee-split": {"split"},
            "storage-contract": {"get_limit", "set_limit", "announce_limit"},
        }
        retained = os.environ.get("SRBL_E2E_ARTIFACTS")
        if retained:
            output_root = Path(retained).resolve()
            output_root.mkdir(parents=True, exist_ok=False)
            artifacts = nullcontext(output_root)
        else:
            artifacts = tempfile.TemporaryDirectory()
        with artifacts as output:
            for name, endpoints in cases.items():
                with self.subTest(example=name):
                    root = ROOT / "examples" / name
                    manifest = root / "srbl.json"
                    project = json.loads(manifest.read_text())
                    dest = Path(output) / name
                    result = self.cli("verify", "--manifest", manifest, "--require-coverage", "--out", dest)
                    report = json.loads(Path(result["report"]).read_text())
                    self.assertEqual(report["status"], "passed")
                    self.assertEqual(set(report["endpoints"]), endpoints)
                    self.assertTrue(all(p["status"] == "lean_checked" for p in report["properties"]))
                    self.assertEqual(report["unmapped_endpoints"], [])
                    self.assertIn("lake-manifest.json", report["lean_inputs_sha256"])
                    lock = json.loads((root / project["statement_lock"]).read_text())
                    self.assertEqual(report["theorem_type_sha256"], lock["sha256"])
                    discovery = self.cli("discover", "--wasm", root / project["wasm"],
                                         "--rust-inventory", dest / "rust-inventory.json")
                    for endpoint in endpoints:
                        static = discovery["static_calls"][endpoint]
                        self.assertTrue(static["source_candidates"][0]["lean"])
                    if name == "storage-contract":
                        trace = json.loads((dest / report["wasm_trace"]["path"]).read_text())
                        self.assertEqual([x["result"] for x in trace if x["endpoint"] == "get_limit"],
                                         [None, 10, 20])
                        self.assertTrue(all(not inv["unclassified_endpoints"]
                                            for inv in report["invariants"].values()))

    def test_proof_retry_in_installed_cli(self):
        example = ROOT / "examples/fee-split"
        proof = (example / "lean/FeeSplitProof.lean").read_text()
        prefix, marker, suffix = proof.rpartition("    omega\n")
        self.assertTrue(marker)
        with tempfile.TemporaryDirectory() as output:
            out = Path(output)
            template = out / "Template.lean"
            template.write_text(prefix + "    srbl_hole\n" + suffix)
            bad = out / "bad.json"
            bad.write_text('["rfl"]\n')
            good = out / "good.json"
            good.write_text('["omega"]\n')
            result = self.cli("prove", "--manifest", example / "srbl.json", "--property", "conservation",
                              "--template", template, "--candidate", bad, "--candidate", good,
                              "--out", out / "attempts")
            self.assertEqual([attempt["status"] for attempt in result["attempts"]],
                             ["rejected", "candidate_checked"])
            self.assertTrue(Path(result["candidate"]).is_file())
            self.assertEqual(template.read_text(), prefix + "    srbl_hole\n" + suffix)

    def test_scan_discovers_storage_contract_without_an_audit_manifest(self):
        workspace = ROOT / "examples/storage-contract/contract"
        with tempfile.TemporaryDirectory() as output:
            result = self.cli("scan", "--workspace", workspace, "--out", Path(output) / "scan")
            self.assertEqual(result["status"], "completed")
            self.assertEqual(json.loads(Path(result["report"]).read_text()), result)
            endpoints = {row["name"]: row for row in result["packages"]["storage-contract"]["endpoints"]}
            self.assertEqual(set(endpoints), {"get_limit", "set_limit", "announce_limit"})
            for name, row in endpoints.items():
                self.assertEqual(row["status"], "translated")
                self.assertIn(f"storage_contract.LimitContract.{name}", row["evidence"][0]["lean"])

    @unittest.skipUnless(os.environ.get("SRBL_LIVE_PROVIDER"), "requires an authenticated provider")
    def test_live_provider(self):
        provider = os.environ["SRBL_LIVE_PROVIDER"]
        model = os.environ.get("SRBL_LIVE_MODEL")
        example = ROOT / "examples/fee-split"
        proof = (example / "lean/FeeSplitProof.lean").read_text()
        prefix, marker, suffix = proof.rpartition("    omega\n")
        self.assertTrue(marker)
        with tempfile.TemporaryDirectory() as output:
            out = Path(output)
            template = out / "Template.lean"
            template.write_text(prefix + "    srbl_hole\n" + suffix)
            result = self.cli("prove", "--manifest", example / "srbl.json", "--property", "conservation",
                              "--template", template, "--provider", provider, "--attempts", "1",
                              "--out", out / "attempt", *(("--model", model) if model else ()))
            self.assertEqual(result["status"], "candidate_checked")
            self.assertEqual(result["provider"], provider)

    def test_extraction_drift_and_missing_theorem_fail_closed(self):
        project = ROOT / "examples/fee-split"
        baseline = json.loads((project / "srbl.json").read_text())
        with tempfile.TemporaryDirectory(dir=project, prefix=".srbl-e2e-") as work, \
                tempfile.NamedTemporaryFile(mode="w", dir=project, suffix=".json") as manifest:
            root = Path(work)
            lean = root / "lean"
            module = baseline["module"]
            shutil.copytree(project / "lean" / module, lean / module)
            shutil.copy(project / "lean/lean-toolchain", lean)
            generated = lean / module / "Funs.lean"
            generated.write_text(generated.read_text() + "\n-- changed after extraction\n")
            for kind in ("drift", "missing-theorem"):
                with self.subTest(kind=kind):
                    m = json.loads(json.dumps(baseline))
                    if kind == "drift":
                        m["lean"] = str(lean.relative_to(project))
                    else:
                        m.pop("statement_lock")
                        m["properties"][0]["theorem"] = "FeeSplitProof.nonexistent"
                    manifest.seek(0)
                    json.dump(m, manifest)
                    manifest.truncate()
                    manifest.flush()
                    out = root / kind
                    result = self.cli("verify", "--manifest", manifest.name, "--out", out, expected=1)
                    report = json.loads(Path(result["report"]).read_text())
                    last_stage = "compare" if kind == "drift" else "lean-proof"
                    self.assertEqual(report["stages"][-1], {"name": last_stage, "status": "failed"})
                    self.assertEqual(report["properties"][0]["status"], "unchecked")

    def test_statement_lock_rejects_valid_proof_of_changed_type(self):
        project = ROOT / "examples/fee-split"
        baseline = json.loads((project / "srbl.json").read_text())
        with tempfile.TemporaryDirectory(dir=project, prefix=".srbl-e2e-") as work, \
                tempfile.NamedTemporaryFile(mode="w", dir=project, suffix=".json") as manifest:
            root = Path(work)
            proof = root / "Proof.lean"
            proof.write_text(
                "import SorobanLean.ProofAudit\nnamespace FeeSplitProof\n"
                "theorem split_conserves : True := True.intro\nend FeeSplitProof\n"
            )
            baseline["proof"] = str(proof.relative_to(project))
            self.assertIn("statement_lock", baseline)
            json.dump(baseline, manifest)
            manifest.flush()
            result = self.cli("verify", "--manifest", manifest.name, "--out", root / "result", expected=1)
            report = json.loads(Path(result["report"]).read_text())
            self.assertEqual(report["stages"][-2:], [
                {"name": "lean-proof", "status": "passed"}, {"name": "statement-lock", "status": "failed"}
            ])
            self.assertIn("reviewed theorem type changed: FeeSplitProof.split_conserves", report["error"])
            self.assertEqual(report["properties"][0]["status"], "unchecked")

    @contextmanager
    def mutation_project(self, example):
        project = ROOT / "examples" / example
        scratch = ROOT / ".srbl"
        scratch.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch, prefix=f"{example}-mutant-") as work:
            root = Path(work)
            for name in ("contract", "aeneas", "lean"):
                shutil.copytree(project / name, root / name,
                                ignore=shutil.ignore_patterns("target", ".lake", "test_snapshots"))
            for name in ("srbl.json", "theorems.lock.json"):
                shutil.copyfile(project / name, root / name)
            packages = project / "lean/.lake/packages"
            if packages.is_dir():
                cache = root / "lean/.lake/packages"
                cache.parent.mkdir()
                cache.symlink_to(packages, target_is_directory=True)
            yield root

    def verify_mutation(self, root, case, theorem):
        manifest = root / "srbl.json"
        module = json.loads(manifest.read_text())["module"]
        extraction = self.cli("extract", "--manifest", manifest, "--out", root / f"extract-{case}")
        for name in ("Funs.lean", "Types.lean"):
            shutil.copyfile(Path(extraction["directory"]) / name, root / "lean" / module / name)

        artifacts = os.environ.get("SRBL_E2E_ARTIFACTS")
        out = Path(artifacts) / "mutations" / case if artifacts else root / f"result-{case}"
        result = self.cli("verify", "--manifest", manifest, "--require-coverage", "--out", out, expected=1)
        report = json.loads(Path(result["report"]).read_text())
        statuses = {stage["name"]: stage["status"] for stage in report["stages"]}
        for gate in ("native", "wasm-test", "compare", "lake-build", "lean-imports"):
            self.assertEqual(statuses.get(gate), "passed", report)
        self.assertEqual(report["stages"][-1], {"name": "lean-proof", "status": "failed"})
        diagnostic = (out / "lean-proof.log").read_text()
        self.assertIn(f"{theorem} depends on unsupported axioms [sorryAx]", diagnostic)
        return out

    def check_counterexample(self, root, witness, out):
        lean = root / "lean"
        proof = lean / "Counterexample.lean"
        proof.write_text(witness)
        checked = subprocess.run(["lake", "lean", proof.name], cwd=lean,
                                 capture_output=True, text=True, timeout=90)
        (out / "counterexample.log").write_text(checked.stdout + checked.stderr)
        shutil.copyfile(proof, out / proof.name)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_fee_arithmetic_mutation_survives_samples_but_fails_lean(self):
        with self.mutation_project("fee-split") as root:
            source = root / "contract/src/lib.rs"
            body = source.read_text()
            split = "        (amount - fee, fee)"
            self.assertEqual(body.count(split), 1)
            source.write_text(body.replace(split, "        if amount == 42 { (amount, fee) } else { (amount - fee, fee) }"))
            out = self.verify_mutation(root, "fee-conservation", "FeeSplitProof.split_conserves")
            self.check_counterexample(root,
                "import FeeSplitAeneas\nopen Aeneas Aeneas.Std Result\n"
                "example : fee_split_aeneas.FeeSplitContract.split () 42#u32 5#u32 = ok (42#u32, 5#u32) := by\n"
                "  simp [fee_split_aeneas.FeeSplitContract.split, bind_ok]\n"
                "example : (42 : Nat) + 5 ≠ 42 := by decide\n", out)

    def test_host_effect_mutations_survive_samples_but_fail_lean(self):
        cases = {
            "storage": ("    write_limit(env, value);",
                        "    write_limit(env, if value == 42 { 0 } else { value });",
                        "atomic_set_commits_and_next_reads"),
            "event": ("    publish_announcement(env, value);",
                      "    publish_announcement(env, if value == 42 { 0 } else { value });",
                      "announcement_appends_exact_event"),
            "authorization": ("    authorize_announcement(env, author);",
                              "    if value != 42 { authorize_announcement(env, author); }",
                              "denied_announcement_rolls_back"),
        }
        with self.mutation_project("storage-contract") as root:
            source = root / "contract/src/lib.rs"
            original = source.read_text()
            for case, (before, after, theorem) in cases.items():
                with self.subTest(case=case):
                    self.assertEqual(original.count(before), 1)
                    source.write_text(original.replace(before, after))
                    out = self.verify_mutation(root, case, f"StorageContractProof.{theorem}")
                    witness = ROOT / "cli/evals" / f"{case}.lean"
                    self.check_counterexample(root, witness.read_text(), out)


if __name__ == "__main__":
    unittest.main()
