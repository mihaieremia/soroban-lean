"""Portable runner tests. Synthetic replay artifacts exercise the score readers only."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import run
else:
    import run


class Runner(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name)

    def test_command_unavailable_keeps_both_suites(self):
        suites = [run.bench(name, self.out, ["unavailable-benchmark-tool"], 1, 2, 15) for name in run.SUITES]
        summary = run.aggregate(suites)
        self.assertEqual(summary["unique_cases"], 14)
        self.assertEqual(summary["missing"], 28)
        self.assertEqual(summary["failed_runs"], 4)
        self.assertEqual(summary["lusterna_executed"], 0)
        self.assertFalse(summary["passed"])

    def test_cli_writes_failure_report_once(self):
        target = self.out / "failed"
        command = [sys.executable, str(run.HERE / "run.py"), "--suite", "additional",
                   "--repetitions", "1", "--out", str(target)]
        env = dict(os.environ, SRBL_BIN=str(self.out / "not-installed"))
        first = subprocess.run(command, env=env, capture_output=True)
        self.assertEqual(first.returncode, 1, first.stderr)
        path = target / "summary.json"
        report = run.score.read(path)
        self.assertFalse(report["summary"]["passed"])
        self.assertEqual(report["summary"]["missing"], 6)
        self.assertEqual(subprocess.run(command, env=env, capture_output=True).returncode, 2)
        self.assertEqual(run.score.read(path), report)

    def test_failed_prepare_counts_as_missing(self):
        with patch.object(run, "_execute", return_value=2):
            suite = run.bench("additional", self.out, ["unused"], 1, 1, 5)
        self.assertTrue(suite["diagnostics"])
        summary = run.aggregate([suite])
        self.assertEqual(summary["missing"], 6)
        self.assertIsNone(summary["reproducible"])
        self.assertFalse(summary["passed"])

    def simulate(self, command, folder, timeout):
        path = folder / "proofs"
        manifest = folder.parent / "manifest.json"
        cases, pins, _ = run.score.corpus(manifest)
        project = dict(source_sha256=pins["source"], endpoints={})
        for case in cases.values():
            refuted = case["expected"] == "Refuted"
            prop = dict(id=case["id"], locked=True, description=case["description"])
            replay = path / case["id"] / "replay"
            replay.mkdir(parents=True)
            model = replay / "EndpointScan/Funs.lean"
            model.parent.mkdir()
            model.write_text("model")
            proof = replay / "SrblProof.lean"
            proof.write_text("proof")
            statement = sha256(b"statement").hexdigest()
            item = dict(property=prop, directory=case["id"], replay="passed", theorem="claim",
                        origin="supplied", proof_sha256=run.digest(proof), statement_sha256=statement,
                        model={"Funs.lean": run.digest(model)}, status="proved_under_assumptions")
            payload = dict(name="claim", type="statement")
            if refuted:
                item.update(status="refuted", counterexample=dict(
                    theorem="negation", negation_sha256=sha256(b"negated").hexdigest()))
                run.save(replay.parent / "types.json", {"claim": statement})
                payload = dict(name="negation", type="negated")
            (replay / "proof.log").write_text("SRBL_THEOREM_TYPE " + json.dumps(payload))
            project["endpoints"][case["endpoint"]] = item
        data = dict(format="srbl-source-v1", exit_code=1, status="failed", tools={}, assumptions=[],
                    sources={"src/lib.rs": pins["source"]}, spec_sha256=pins["spec"], directory=str(path),
                    lock_sha256=run.digest(folder.parent / "contract/Cargo.lock"),
                    packages={"ticket-contract": project})
        run.save(path / "source.json", data)
        return 1

    def test_expected_refutation_requires_repeated_negation_evidence(self):
        with patch.object(run, "invoke", self.simulate):
            suite = run.bench("additional", self.out, ["unused"], 1, 2, 15)
        result = run.aggregate([suite])
        self.assertTrue(result["passed"])
        self.assertEqual(result["reproducible"], 6)
        self.assertEqual(result["outcomes"], {"Refuted": 2, "Proven": 10})
        folder = self.out / "additional"
        first, repeat = (folder / index / "proofs/source.json" for index in ("1", "2"))
        scored = run.score.score(folder / "manifest.json", first, repeat)
        self.assertTrue(scored["comparison"]["evidence_match"])
        self.assertIsNone(scored["comparison"]["receipt_match"])
        (repeat.parent / "allocate/types.json").write_text("{}")
        damaged = run.score.score(folder / "manifest.json", repeat)
        self.assertEqual(damaged["summary"]["srbl"]["invalid_credits"], ["allocate"])

    def test_verifier_status_disagreement_is_rejected(self):
        def wrong_status(command, folder, timeout):
            self.simulate(command, folder, timeout)
            return 0

        with patch.object(run, "invoke", wrong_status):
            suite = run.bench("additional", self.out, ["unused"], 1, 1, 15)
        self.assertFalse(suite["passed"])
        self.assertEqual(suite["runs"][0]["summary"]["missing"], 6)
        self.assertIn("disagree", suite["runs"][0]["diagnostic"])

    def test_refutation_with_changed_context_fails_repeat(self):
        def modify(command, folder, timeout):
            rc = self.simulate(command, folder, timeout)
            if folder.name == "2":
                path = folder / "proofs/source.json"
                payload = run.score.read(path)
                payload["assumptions"] = ["different context"]
                path.write_text(json.dumps(payload))
            return rc

        with patch.object(run, "invoke", modify):
            suite = run.bench("additional", self.out, ["unused"], 1, 2, 15)
        self.assertFalse(suite["evidence_match"])
        self.assertFalse(suite["passed"])


if __name__ == "__main__":
    unittest.main()
