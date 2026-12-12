"""Check the installed srbl wheel against the baseline without provider calls."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
BASE = json.loads((ROOT / "baseline/cli.json").read_text())
BIN = os.environ.get("SRBL_BIN", "srbl")


class WheelCompatibility(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name).resolve()
        self.env = dict(os.environ, CARGO_NET_OFFLINE="true", COLUMNS="160", NO_COLOR="1")
        self.env.pop("CARGO_TARGET_DIR", None)

    def cli(self, *args, code=0):
        proc = subprocess.run([BIN, *args], cwd=self.root, env=self.env,
                              text=True, capture_output=True, timeout=30)
        self.assertEqual(proc.returncode, code, (args, proc.stdout, proc.stderr))
        return proc.stdout

    def test_public_flags(self):
        for command, options in BASE["commands"].items():
            with self.subTest(command=command):
                help_text = self.cli(command, "--help")
                flags = set(re.findall(r"^  --([a-z-]+)\b", help_text, re.M))
                self.assertFalse({"json", *options.split()} - flags, help_text)
                if command in ("propose", "prove"):
                    choices = re.search(r"--provider \{([^}]+)\}", help_text)[1].split(",")
                    self.assertLessEqual(set(BASE["providers"]), set(choices))

    def test_generated_layout_and_errors(self):
        contract = ROOT / "examples/fee-split/contract"
        for path in ("Cargo.toml", "src/lib.rs", "tests/wasm_endpoint.rs"):
            (self.root / path).parent.mkdir(exist_ok=True)
            shutil.copyfile(contract / path, self.root / path)
        result = json.loads(self.cli("init", "--soroban-lean", ROOT, "--json"))
        self.assertEqual(result["setup_required"], [])
        files = [Path(p).relative_to(self.root).as_posix() for p in result["created"]]
        self.assertEqual(sorted(files), BASE["scaffold"])
        for name in files:
            self.assertTrue((self.root / name).is_file(), name)
        manifest = self.root / "srbl.json"
        original = manifest.read_bytes()
        m = json.loads(original)
        self.assertEqual((m["version"], m["module"], m["lean_modules"], m["properties"]),
                         (1, "ContractAeneas", False, []))
        for args, message in BASE["errors"]:
            with self.subTest(args=args):
                error = json.loads(self.cli(*args, "--json", code=2))
                self.assertEqual(error["status"], "error")
                self.assertIn(message, error["error"])
        self.assertEqual(manifest.read_bytes(), original)
        result = json.loads(self.cli("verify", "--require-coverage", "--out", "failed", "--json", code=1))
        report = json.loads((self.root / "failed/report.json").read_text())
        self.assertEqual(Path(result["report"]), self.root / "failed/report.json")
        self.assertEqual(result["status"], "failed")
        self.assertIn("no properties registered", result["error"])
        self.assertEqual(report["error"], result["error"])
        self.assertEqual(report["manifest_sha256"], hashlib.sha256(original).hexdigest())
        self.assertEqual(report["assumptions"], m["assumptions"])
        self.assertEqual((report["version"], report["status"], report["stages"], report["properties"]),
                         (1, "failed", [], []))

    def test_model_starters(self):
        for template in ("minimal", "oz-token", "oz-vault"):
            target = self.root / template
            args = ("init", "--template", template, "--contract-name", "example",
                    "--target-dir", target, "--json")
            result = json.loads(self.cli(*args))
            self.assertEqual(len(result["created"]), 7)
            proof = target / "lean/ExampleProofs.lean"
            self.assertIn("#assert_module_standard_axioms", proof.read_text())
            proof.write_text("local edits")
            self.assertIn("overwrite", self.cli(*args, code=2))
            self.assertEqual(proof.read_text(), "local edits")

    def test_offline_proposal(self):
        result = json.loads(self.cli("propose", "--manifest", ROOT / "examples/fee-split/srbl.json",
                                     "--property", "conservation", "--json"))
        self.assertEqual((result["status"], result["provider"]), ("draft", "prompt"))
        self.assertIn("FeeSplitProof.split_conserves", result["prompt"])


if __name__ == "__main__":
    unittest.main()
