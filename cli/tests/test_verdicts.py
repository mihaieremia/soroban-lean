"""Fresh proof and policy fixtures. No project approval is generated."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from srbl_core.check import result, save
from srbl_core.execution import digest, write_json
from srbl_core.goals import policy

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "tests/fixtures/verdicts"


class VerdictTests(unittest.TestCase):
    def setUp(self):
        target = os.environ.get("SRBL_VERDICTS_OUT")
        if target:
            self.out = Path(target).resolve() / self._testMethodName
            self.out.mkdir(parents=True)
        else:
            work = tempfile.TemporaryDirectory()
            self.addCleanup(work.cleanup)
            self.out = Path(work.name)

    def reports(self, run, data, expected):
        self.assertEqual(data["exit_code"], expected)
        self.assertEqual(json.loads((run / "result.json").read_text()), data)
        lines = (run / "result.md").read_text().splitlines()
        self.assertIn(f"**{data['status']}**", lines)
        self.assertIn(data["next_action"], lines)
        for claim in data["claims"]:
            self.assertIn(f"## {claim['package']} / {claim['id']}", lines)
            self.assertIn(claim["goal"]["statement"], lines)
            self.assertIn(f"Review {claim['review']}", lines)
            self.assertIn("Requested " + ", ".join(claim["requested"]), lines)
            start, end = lines.index("### Missing"), lines.index("### Assumptions")
            self.assertEqual(lines[start + 1:end], ["- " + m for m in claim["missing"]])
            self.assertEqual([line for line in lines if " — " in line],
                             [f"- {s} — {v}" for s, v in claim["evidence"].items()])
            for assumption in claim["assumptions"]:
                self.assertIn("- " + assumption, lines[end + 1:])
        for name, sha in data["artifacts"].items():
            self.assertEqual(digest(run / name), sha)

    @unittest.skipUnless(os.environ.get("SRBL_BIN"), "set SRBL_BIN to the installed wheel command")
    def test_installed_policy(self):
        goals = ROOT / "examples/verification/fee.goals.json"
        dropped = json.loads(goals.read_text())
        dropped["goals"][0]["requires"].remove("wasm_test")
        write_json(self.out / "dropped.json", dropped)
        (self.out / "other.wasm").write_bytes(b"other artifact")
        for label, code, options in [
            ("technical", 0, ["--technical"]),
            ("unreviewed", 3, []),
            ("changed", 4, ["--technical", "--artifact", "other.wasm"]),
            ("dropped", 3, ["--technical"]),
            ("export", 3, ["--technical", "--require", "wasm_export"]),
        ]:
            with self.subTest(case=label):
                run = self.out / label
                cmd = [os.environ["SRBL_BIN"], "check", "--manifest", ROOT / "examples/fee-split/exact-fee.json",
                       "--goals", "dropped.json" if label == "dropped" else goals, "--offline",
                       "--out", run, "--json", *options]
                p = subprocess.run(cmd, cwd=self.out, text=True, capture_output=True, timeout=600)
                (self.out / f"{label}.log").write_text(p.stderr)
                self.assertEqual(p.returncode, code, (p.stderr[-500:], p.stdout[:500]))
                data = json.loads(p.stdout)
                self.reports(run, data, code)
                claim, = data["claims"]
                self.assertEqual(claim["review"], "required")
                if label == "changed":
                    self.assertIn("artifact_digest_mismatch", data["diagnostics"])
                if label == "dropped":
                    self.assertEqual(claim["evidence"]["extracted_source"], "open")
                if label == "export":
                    self.assertIn("whole_export_correspondence", claim["missing"])
        self.assertEqual(json.loads((self.out / "technical/result.json").read_text())["exit_code"], 0)

    def test_incomplete_coverage_cannot_pass(self):
        claim = {"id": "addition", "package": "fixture", "endpoints": ["add"],
                 "requested": ["model", "wasm_export"], "missing": [],
                 "evidence": {"model": "proved_under_assumptions"}}
        self.assertEqual(policy([claim]), 3)
        self.assertEqual(policy([]), 3)
        self.assertEqual(policy([{**claim, "requested": ["model"], "missing": ["witness"]}]), 3)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_checked_negation_cold_and_warm(self):
        cache = self.out / "imports"
        cache.mkdir()
        (cache / "SorobanLean").mkdir()
        env = dict(os.environ, LEAN_PATH=str(cache))

        def lean(*args):
            return subprocess.run(["lean", *args], cwd=ROOT, env=env, text=True, timeout=120,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

        refutation = (FIXTURES / "Refutation.lean").read_text()
        cases = [
            ("addition", "Exercise.addition", "by intro n; rfl", 0),
            ("failed", "Exercise.unchanged", "by intro n; rfl", 3),
            ("admitted", "Exercise.unchanged", "by sorry", 3),
            ("candidate", "Exercise.unchanged", None, 3),
            ("unrelated", "Exercise.unchanged", "by exact Nat.zero_ne_one", 3),
            ("negation", "Exercise.unchanged", "counterexample", 1),
        ]
        for temperature in ("cold", "warm"):
            if temperature == "cold":
                for src in ("SorobanLean/ProofAudit.lean", "Exercise.lean"):
                    source = (ROOT if src.startswith("SorobanLean") else FIXTURES) / src
                    p = lean("--root", source.parents[len(Path(src).parts) - 1],
                             "-o", (cache / src).with_suffix(".olean"), source)
                    self.assertEqual(p.returncode, 0, p.stdout)
            for label, subject, term, expected in cases:
                with self.subTest(cache=temperature, case=label):
                    run = self.out / temperature / label
                    run.mkdir(parents=True)
                    shutil.copy(FIXTURES / "candidate.json", run)
                    level = "open"
                    if term:
                        negative = label in ("unrelated", "negation")
                        source = run / "Check.lean"
                        source.write_text("import SorobanLean.ProofAudit\n"
                                          + (refutation if label == "negation" else "import Exercise\n")
                                          + f"\ntheorem checked : {'¬ ' if negative else ''}{subject} := {term}\n"
                                          + "#audit_local_soroban_theorem checked\n#assert_module_standard_axioms\n")
                        p = lean("--root", run, source)
                        (run / "lean.log").write_text(p.stdout)
                        if p.returncode == 0:
                            self.assertIn("declarations audited", p.stdout)
                            level = "refuted" if negative else "proved_under_assumptions"
                        elif label == "admitted":
                            self.assertIn("sorryAx", p.stdout)
                        else:
                            self.assertIn("error:", p.stdout)
                    claim = dict(id=subject, package="fixture", endpoints=["add"], requested=["model"],
                                 evidence={"model": level}, missing=["proof"] if level == "open" else [],
                                 goal={"statement": subject}, assumptions=[], review="required")
                    data = save(run, result(policy([claim]), [claim], [], technical=True))
                    self.reports(run, data, expected)


if __name__ == "__main__":
    unittest.main()
