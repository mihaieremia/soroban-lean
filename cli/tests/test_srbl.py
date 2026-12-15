import json
from argparse import Namespace
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import MagicMock, patch

import srbl
from srbl_core import agents, execution, extraction, manifest as manifests, providers, scan, suite, verify


ROOT = Path(__file__).resolve().parents[2]
FEE = ROOT / "examples/fee-split/srbl.json"


class CliTests(unittest.TestCase):
    def cli(self, *args):
        return subprocess.run([sys.executable, srbl.__file__, *map(str, args)],
                              capture_output=True, text=True)

    def test_programming_errors_report_type_and_location(self):
        def unbound(_lean):
            effect = dict(op="get", field="units")
            return effect["bind"]  # the old state_candidates mistake
        for argv in (["srbl", "doctor"], ["srbl", "doctor", "--json"]):
            with self.subTest(argv=argv), patch.object(sys, "argv", argv), patch("srbl.doctor", unbound), \
                    patch("sys.stdout") as out, patch("sys.stderr") as err:
                self.assertEqual(srbl.main(), 2)
            text = "".join(str(c.args[0]) for c in (out.write.call_args_list + err.write.call_args_list))
            self.assertIn("internal error: KeyError: 'bind' at tests/test_srbl.py:", text)
            self.assertIn("in unbound", text)
        # Expected check failures keep their one-line message.
        with patch.object(sys, "argv", ["srbl", "doctor"]), \
                patch("srbl.doctor", side_effect=execution.CheckError("lean is missing")), \
                patch("sys.stderr") as err:
            self.assertEqual(srbl.main(), 2)
        self.assertEqual("".join(c.args[0] for c in err.write.call_args_list), "srbl: lean is missing\n")

    def test_init_creates_editable_manifest_without_overwriting(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "srbl.json"
            self.assertEqual(self.cli("init", "--manifest", path).returncode, 0)
            self.assertEqual(manifests.load(path)[1]["properties"], [])
            self.assertEqual(self.cli("init", "--manifest", path).returncode, 2)

    def test_scaffold_selects_contract_in_workspace(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "srbl.json"
            (root / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["a", "b"]\n')
            for name in ("a", "b"):
                package = root / name
                (package / "src").mkdir(parents=True)
                (package / "src/lib.rs").write_text("pub fn identity(n: u32) -> u32 { n }\n")
                (package / "Cargo.toml").write_text(
                    f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2021"\n'
                    '[lib]\ncrate-type = ["cdylib"]\n[dependencies]\nsoroban-sdk = "28"\n'
                )
            args = ("init", "--manifest", path, "--soroban-lean", ROOT, "--json")
            failure = self.cli(*args)
            self.assertEqual(failure.returncode, 2)
            self.assertIn("select exactly one", json.loads(failure.stdout)["error"])
            self.assertFalse((root / "aeneas").exists())
            result = self.cli(*args, "--package", "b")
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertIn("wasm-regression", " ".join(json.loads(result.stdout)["setup_required"]))
            m = manifests.load(path)[1]
            self.assertEqual(m["package"], "b")
            self.assertEqual(m["wasm"], "target/wasm32v1-none/release/b.wasm")
            self.assertIn('path = "../b/src/lib.rs"', (root / m["audit"]).read_text())

    def test_scan_requires_a_generated_body_linked_to_the_export(self):
        root = {"id": 1, "name": "set_limit", "local": True, "public": True,
                "path": "test::set_limit", "file": "src/lib.rs", "line": 12,
                "body_available": True, "lean_candidates": ["test.Limit.set_limit"],
                "calls": [], "unresolved_calls": 0, "contract_method": True}
        dispatcher = {**root, "id": 2, "name": "invoke_raw",
                      "path": "test::__set_limit::invoke_raw", "calls": [1]}
        helper = {**root, "id": 3, "path": "test::other::set_limit", "contract_method": False}
        for mode, functions in (("native", [root, dispatcher, helper]), ("shim", [root, helper])):
            with self.subTest(mode=mode):
                evidence, _ = scan.scan_endpoint("set_limit", functions, mode)
                self.assertEqual(evidence["rust"], root["path"])
                root["body_available"] = False
                self.assertIsNone(scan.scan_endpoint("set_limit", functions, mode)[0])
                root["body_available"] = True
        self.assertIsNone(scan.scan_endpoint("set_limit", [helper], "native")[0])
        dependency = {**root, "local": False, "path": "dependency::Limit::set_limit"}
        self.assertEqual(scan.scan_endpoint("set_limit", [dispatcher, dependency], "native")[0]["origin"],
                         "dependency")
        dependency["body_available"] = False
        self.assertIsNone(scan.scan_endpoint("set_limit", [dispatcher, dependency], "native")[0])

    def test_scan_ethnum_override_copies_only_the_resolved_dependency(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Cargo.lock").write_text("original lock\n")
            source = root / "registry/ethnum-1.5.0"
            (source / "src").mkdir(parents=True)
            error_file = source / "src/error.rs"
            original = "pub const fn tfie() -> TryFromIntError {\n    unsafe { mem::transmute(()) }\n}\n"
            error_file.write_text(original)
            metadata = {"packages": [{"name": "ethnum", "version": "1.5.0",
                                     "source": "registry+https://github.com/rust-lang/crates.io-index",
                                     "manifest_path": str(source / "Cargo.toml")}]}
            with patch.object(scan, "run", return_value=json.dumps(metadata)) as command:
                flags, evidence = scan.scan_ethnum_compatibility(root, root / "output", 30)
            self.assertIn("--locked", command.call_args.args[0])
            self.assertEqual(flags[0], "--config")
            self.assertIn("u8::try_from(-1i8).unwrap_err()", (Path(evidence["path"]) / evidence["file"]).read_text())
            self.assertNotEqual(evidence["original_sha256"], evidence["patched_sha256"])
            self.assertEqual(error_file.read_text(), original)
            self.assertEqual((root / "Cargo.lock").read_text(), "original lock\n")

    def test_invalid_theorem_cannot_inject_commands(self):
        with tempfile.TemporaryDirectory() as tmp:
            manifest = json.loads(FEE.read_text())
            manifest["properties"][0]["theorem"] += "\n#eval 1"
            path = Path(tmp) / "srbl.json"
            path.write_text(json.dumps(manifest))
            with self.assertRaisesRegex(execution.CheckError, "invalid theorem"):
                manifests.load(path)

    def test_failed_stage_leaves_properties_unchecked(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp)
            with patch.object(verify, "doctor", return_value={"lake": {"ok": True}}), \
                    patch.object(execution, "run", side_effect=execution.CheckError("build failed")):
                report = verify.verify(FEE, output)
            self.assertEqual(report["status"], "failed")
            self.assertEqual(report["stages"], [{"name": "native", "status": "failed"}])
            self.assertEqual(report["properties"][0]["status"], "unchecked")
            self.assertEqual(json.loads((output / "report.json").read_text()), report)

    def test_offline_prompt_contains_only_the_selected_property(self):
        result = self.cli("propose", "--manifest", FEE, "--property", "conservation", "--json")
        self.assertEqual(result.returncode, 0, result.stderr)
        draft = json.loads(result.stdout)
        self.assertEqual(draft["status"], "draft")
        self.assertIn("FeeSplitProof.split_conserves", draft["prompt"])

    def test_proof_tactics_accept_only_the_supported_grammar(self):
        self.assertEqual(agents.proof_tactics('["intro h", "exact h"]'), ["intro h", "exact h"])
        for tactic in ("sorry", "exact by run_tac", "rfl\n  #eval 0", "omega; omega"):
            with self.subTest(tactic=tactic), self.assertRaisesRegex(execution.CheckError, "unsupported tactic"):
                agents.proof_tactics(json.dumps([tactic]))

    def test_suite_rejects_a_regression_command_that_runs_zero_tests(self):
        fixture = json.loads((ROOT / "cli/tests/fixtures/net-settlement.json").read_text())
        fixture.pop("extraction")
        fixture.pop("statement_lock")
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            manifest = root / "suite.json"
            manifest.write_text(json.dumps(fixture))
            lean = root / "verification/aeneas/lean/SorobanBridge"
            lean.mkdir(parents=True)
            (lean / "NetSettlement.lean").touch()
            (root / "verification/aeneas/check_standins.py").touch()

            def simulated_run(argv, cwd, log=None, env=None, timeout=None):
                if log is None:
                    return "test-commit"
                if argv[0] == sys.executable:
                    self.assertEqual(argv[1].name, "check_standins.py")
                elif argv[0] == "stellar":
                    dest = argv[argv.index("--out-dir") + 1]
                    name = argv[argv.index("--package") + 1].replace("-", "_")
                    (dest / f"{name}.wasm").write_bytes(b"fixture")
                elif argv[0] == "cargo":
                    self.assertTrue(Path(env["CONTROLLER_WASM_PATH"]).is_file())
                    log.write_text("test result: ok. 0 passed; 0 failed\n")
                else:
                    self.fail("failed regression must stop the suite before the Lean stage")

            with patch.object(execution, "run", side_effect=simulated_run), patch.object(
                suite, "inventory", return_value=[
                    {"name": "repay_debt_with_collateral"}, {"name": "net_settle"}
                ]
            ):
                result = suite.run_suite(manifest, root, root / "result")
            self.assertEqual(result["status"], "failed")
            self.assertIn("exact test did not pass", result["error"])
            report = json.loads(Path(result["report"]).read_text())
            self.assertEqual(report["properties"]["committed_positions_and_totals"]["status"], "unchecked")

    def test_suite_validates_compiled_replay_pins(self):
        fixture = json.loads((ROOT / "cli/tests/fixtures/net-settlement.json").read_text())
        fixture.pop("extraction")
        fixture.pop("statement_lock")
        fixture.pop("standins")
        fixture["compiled_replay"] = {
            "driver": "replay.sh",
            "contract": "pool",
            "wasm_sha256": "a" * 64,
            "talos_revision": "b" * 40,
            "host_version": "28.0.2",
            "protocol": 28,
            "decoder": "pinned tool",
            "talos_cases": 3,
            "production_host_cases": 2,
        }
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / fixture["lean"]).mkdir(parents=True)
            (root / fixture["lean"] / "SorobanBridge").mkdir()
            (root / fixture["lean"] / "SorobanBridge/NetSettlement.lean").touch()
            (root / "replay.sh").touch()
            manifest = root / "suite.json"
            manifest.write_text(json.dumps(fixture))
            self.assertEqual(manifests.suite_manifest(manifest, root)["compiled_replay"], fixture["compiled_replay"])
            fixture["compiled_replay"]["production_host_cases"] = 4
            manifest.write_text(json.dumps(fixture))
            with self.assertRaisesRegex(execution.CheckError, "must fit"):
                manifests.suite_manifest(manifest, root)

    def test_suite_extraction_requires_fresh_matching_files(self):
        with tempfile.TemporaryDirectory() as work:
            physical = Path(work) / "physical"
            physical.mkdir()
            root = Path(work) / "checkout"
            root.symlink_to(physical, target_is_directory=True)
            with self.assertRaisesRegex(execution.CheckError, "escapes the project"):
                manifests.project_path(root, "../outside.lean")
            subprocess.run(["git", "init", "-q", root], check=True)
            out = root / "result"
            out.mkdir()
            original = root / "Generated.lean"
            original.write_text("def exampleValue := 1\n")
            driver = root / "driver.sh"
            config = {"driver": driver.name, "generated": [original.name]}

            def stage(name, argv, cwd, check, env):
                log = out / f"{name}.log"
                execution.run(argv, cwd, log, env)
                check(log)

            for command, error in [
                (":", "did not regenerate"),
                ("printf '%s\\n' 'def exampleValue := 2' > Generated.lean", "generated Lean drift"),
                ("printf '%s\\n' 'def exampleValue := 1' > Generated.lean", None),
            ]:
                with self.subTest(command=command):
                    driver.write_text(command + "\n")
                    with patch.object(suite, "binaries", return_value=("/opt/aeneas/charon", "/opt/aeneas/aeneas")), \
                            patch.object(suite, "doctor", return_value={tool: {"ok": True} for tool in ("charon", "aeneas")}):
                        if error:
                            with self.assertRaisesRegex(execution.CheckError, error):
                                suite.compare_suite_extraction(config, root / "suite.json", root, root, out, stage)
                        else:
                            snapshot, report = suite.compare_suite_extraction(
                                config, root / "suite.json", root, root, out, stage)
                            self.assertEqual(report["generated_sha256"][original.name], execution.digest(original))
                    self.assertEqual(original.read_text(), "def exampleValue := 1\n")
            suite.check_workspace_snapshot(root, out, snapshot)
            original.write_text("def exampleValue := 3\n")
            with self.assertRaisesRegex(execution.CheckError, "workspace changed"):
                suite.check_workspace_snapshot(root, out, snapshot)

    def test_inventory_follows_dependency_bodies_and_links_multiline_lean_def(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            llbc = root / "dependencies.llbc"
            funs = root / "Funs.lean"

            def function(ident, name, body):
                return {"def_id": ident, "item_meta": {
                    "name": [{"Ident": ["dependency", 0]}, {"Ident": [name, 0]}],
                    "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": 10}}}},
                    "is_local": False, "attr_info": {"public": True},
                }, "body": body}

            call = {"Call": {"call": {"func": {"Regular": {"kind": {"Fun": 2}}}}}}
            llbc.write_text(json.dumps({"translated": {
                "files": [{"id": 0, "name": {"Local": "src/lib.rs"}}],
                "fun_decls": [function(1, "settle", {"Structured": call}), function(2, "host", "Opaque")],
            }}))
            funs.write_text("namespace Inv\n/-- [dependency::settle]:\n"
                            "    Source: 'src/lib.rs', lines 10:0-11:0 -/\n"
                            "def\n  dependency.settle\n  := ()\nend Inv\n")
            rows = extraction.link_sources(llbc, funs)
            self.assertEqual(rows[0]["lean_candidates"], ["Inv.dependency.settle"])
            graph = extraction.call_graph(rows, [rows[0]])
            self.assertEqual([f["name"] for f in graph["reachable_static_functions"]], ["settle", "host"])
            self.assertEqual(graph["body_unavailable"], [2])

    def test_cli_providers_return_drafts(self):
        for provider in ("codex", "claude", "agy", "grok-cli"):
            with self.subTest(provider=provider):
                def simulate(argv, **kwargs):
                    self.assertEqual(argv[0], "grok" if provider == "grok-cli" else provider)
                    stdout = "lean draft"
                    if provider == "codex":
                        Path(argv[argv.index("--output-last-message") + 1]).write_text(stdout)
                    elif provider == "agy":
                        stdout = json.dumps({"status": "SUCCESS", "response": stdout})
                    elif provider == "grok-cli":
                        stdout = json.dumps({"stopReason": "end_turn", "text": stdout})
                    submitted = kwargs["input"] or argv[argv.index("-p") + 1]
                    self.assertIn("FeeSplitProof.split_conserves", submitted)
                    return subprocess.CompletedProcess(argv, 0, stdout, "")

                config = Namespace(provider=provider, manifest=FEE, model=None,
                                   context=None, property="conservation")
                with patch.object(providers.subprocess, "run", side_effect=simulate):
                    self.assertEqual(agents.propose(config)["draft"], "lean draft")

    def test_antigravity_login_url_is_not_recorded_as_a_proof_error(self):
        error = "Authentication required. https://accounts.google.com/oauth?state=temporary"
        with patch.object(providers.subprocess, "run",
                          return_value=subprocess.CompletedProcess(["agy"], 1, "", error)):
            with self.assertRaisesRegex(execution.CheckError, "^Antigravity requires sign-in.*retry\\.$"):
                providers.provider_complete("agy", None, "public example")

    def test_grok_returns_draft_without_a_tool_configuration(self):
        config = Namespace(provider="grok", manifest=FEE, model="test-model",
                           context=None, property="conservation")
        response = MagicMock()
        response.__enter__.return_value.read.return_value = json.dumps({
            "status": "completed",
            "output": [{"type": "message", "content": [{"type": "output_text", "text": "lean draft"}]}],
        })
        with patch.dict(providers.os.environ, {"XAI_API_KEY": "test-key"}), \
                patch("urllib.request.urlopen", return_value=response) as http:
            draft = agents.propose(config)
        request = http.call_args.args[0]
        self.assertEqual(request.full_url, "https://api.x.ai/v1/responses")
        self.assertNotIn("tools", json.loads(request.data))
        self.assertEqual(draft["status"], "draft")


if __name__ == "__main__":
    unittest.main()
