#!/usr/bin/env python3
"""Test suite for scaffold/soroban-lean-init.py across all starter templates."""

from __future__ import annotations

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest


SCAFFOLD_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCAFFOLD_DIR.parent
CLI_PATH = SCAFFOLD_DIR / "soroban-lean-init.py"
WORKFLOW_TEMPLATE = SCAFFOLD_DIR / "github-workflow-lean-verify.yml"

# Assemble forbidden-token patterns dynamically so grepping `scaffold/` itself stays 100% clean.
_TOK_SORRY = "so" + "rry"
_TOK_ADMIT = "ad" + "mit"
_TOK_NATIVE_DECIDE = "native_" + "decide"
_TOK_AXIOM = "ax" + "iom"
_TOK_UNSAFE = "un" + "safe"
FORBIDDEN_PATTERN = re.compile(
    rf"(?m)^\s*({_TOK_AXIOM}\b|{_TOK_UNSAFE}\b)|\b({_TOK_SORRY}|{_TOK_ADMIT}|{_TOK_NATIVE_DECIDE})\b"
)
# Even stricter whole-word check matching the scaffold gate requirement.
STRICT_WORD_PATTERN = re.compile(
    rf"\b({_TOK_SORRY}|{_TOK_ADMIT}|{_TOK_NATIVE_DECIDE}|{_TOK_AXIOM}|{_TOK_UNSAFE})\b"
)


class ScaffoldCliTests(unittest.TestCase):
    def test_detector_catches_forbidden_tokens(self) -> None:
        for sample in (_TOK_SORRY, _TOK_ADMIT, _TOK_NATIVE_DECIDE, f"{_TOK_AXIOM} foo : True"):
            self.assertIsNotNone(FORBIDDEN_PATTERN.search(sample))
            self.assertIsNotNone(STRICT_WORD_PATTERN.search(sample))

    def test_all_three_templates_generate_clean_turnkey_suite(self) -> None:
        expected_toolchain = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        cases = (
            ("minimal", "alpha-pool", "AlphaPoolProofs.lean"),
            ("oz-vault", "oz_vault_strategy", "OzVaultStrategyProofs.lean"),
            ("oz-token", "ManagedToken", "ManagedTokenProofs.lean"),
        )
        pinned_rev = "dc43c5b0758bc3e48e0791a1695c483ca183eb33"

        for template, contract_name, expected_proof_name in cases:
            with self.subTest(template=template), tempfile.TemporaryDirectory() as tmp:
                target = Path(tmp) / "verification" / "aeneas"
                proc = subprocess.run(
                    [
                        sys.executable,
                        str(CLI_PATH),
                        "--contract-name",
                        contract_name,
                        "--target-dir",
                        str(target),
                        "--template",
                        template,
                        "--soroban-lean-rev",
                        pinned_rev,
                    ],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, msg=proc.stderr or proc.stdout)

                expected_files = (
                    target / "lean-toolchain",
                    target / "lean" / "lean-toolchain",
                    target / "lean" / "lakefile.toml",
                    target / "lean" / "Audit.lean",
                    target / "lean" / expected_proof_name,
                    target / "run.sh",
                    target / ".github" / "workflows" / "lean-verify.yml",
                )
                for path in expected_files:
                    self.assertTrue(path.is_file(), f"missing expected file: {path}")

                self.assertEqual(
                    (target / "lean-toolchain").read_text(encoding="utf-8").strip(),
                    expected_toolchain,
                )
                self.assertTrue(
                    os.access(target / "run.sh", os.X_OK),
                    "generated run.sh must be executable",
                )

                lakefile_text = (target / "lean" / "lakefile.toml").read_text(encoding="utf-8")
                self.assertIn('name = "aeneas"', lakefile_text)
                self.assertIn('name = "soroban_lean_aeneas"', lakefile_text)
                self.assertIn(f'rev = "{pinned_rev}"', lakefile_text)

                audit_text = (target / "lean" / "Audit.lean").read_text(encoding="utf-8").strip()
                self.assertEqual(audit_text, "import SorobanLeanAeneas.Audit")

                proof_text = (target / "lean" / expected_proof_name).read_text(encoding="utf-8")
                self.assertIn("#assert_module_standard_axioms", proof_text)
                self.assertIn("nonvacuous_witness", proof_text)

                workflow_text = (
                    target / ".github" / "workflows" / "lean-verify.yml"
                ).read_text(encoding="utf-8")
                self.assertEqual(
                    workflow_text,
                    WORKFLOW_TEMPLATE.read_text(encoding="utf-8"),
                )

                # Verify zero forbidden tokens appear across all generated files.
                for gen_file in sorted(target.rglob("*")):
                    if not gen_file.is_file():
                        continue
                    content = gen_file.read_text(encoding="utf-8")
                    self.assertIsNone(
                        FORBIDDEN_PATTERN.search(content),
                        f"forbidden proof token in {gen_file}",
                    )
                    if gen_file.suffix == ".lean":
                        # Exclude `#assert_standard_axioms` command token by matching exact word `axiom`.
                        self.assertIsNone(
                            STRICT_WORD_PATTERN.search(content),
                            f"forbidden keyword in Lean file {gen_file}",
                        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
