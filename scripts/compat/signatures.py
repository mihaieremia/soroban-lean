"""Run the exact-fee signature checks with the Python that installed the srbl wheel."""
import json
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError
from srbl_core.lean import signature_hashes, write_statement_candidate


FEE = Path(__file__).resolve().parents[2] / "examples/fee-split"
SIGNATURES = FEE / "additional/Signatures.lean"
SUBJECT = "FeeSplitProof.split_exact_fee"


class SignatureChecks(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="fee signatures ")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_exact_fee(self):
        output = self.root / "review"
        write_statement_candidate(FEE / "exact-fee.json", output, signatures=SIGNATURES)
        self.assertEqual((output / "theorems.lock.json").read_bytes(),
                         (FEE / "additional/theorems.lock.json").read_bytes())
        log = (output / "signatures.log").read_text()
        audits = [json.loads(line.split("SRBL_SIGNATURE_AUDIT ", 1)[1])
                  for line in log.splitlines() if "SRBL_SIGNATURE_AUDIT " in line]
        self.assertEqual(len(audits), 1)
        audit = audits[0]
        self.assertEqual(audit["name"], SUBJECT)
        self.assertEqual(audit["shape"], "exact_fee_v1")
        self.assertEqual(audit["computation"], "fee_split_aeneas.FeeSplitContract.split")
        self.assertEqual(audit["inputs"], ["env", "amount", "requested_fee"])
        self.assertEqual(audit["observations"], ["net", "charged"])
        self.assertEqual((audit["success"], audit["failure"]), ("required", "excluded"))
        self.assertEqual((audit["state"], audit["premises"], audit["witness"]), ([], [], "unconditional"))
        self.assertEqual(set(audit["axioms"]), {"propext", "Quot.sound", "Classical.choice"})

    def test_other_well_typed_propositions_need_review(self):
        # Keep the independent checker unchanged. Every altered declaration still elaborates.
        source = SIGNATURES.read_text()
        begin = source.index("∀")
        end = source.index("⦄", begin) + 1
        prop = source[begin:end]
        for label, other in {
            "identity": "∀ amount : Std.U32, amount = amount",
            "different binder": prop.replace("soroban_sdk_aeneas_shim.Env", "Unit"),
            "impossible premise": prop.replace("Std.U32),", "Std.U32), False →"),
            "ignored outputs": prop.split("⦃")[0] + "⦃ _net _charged => True ⦄",
            "weaker fee": prop.replace("charged.val = min", "charged.val ≤ min"),
        }.items():
            with self.subTest(case=label):
                out = self.root / label
                out.mkdir()
                path = out / "Signatures.lean"
                path.write_text(source[:begin] + other + source[end:])
                with self.assertRaises(CheckError):
                    signature_hashes(path, [SUBJECT], FEE / "lean", out)
                log = (out / "signatures.log").read_text()
                self.assertIn("unsupported exact fee signature, review required", log)
                self.assertIn("SRBL_THEOREM_TYPE ", log)
                self.assertNotIn("SRBL_SIGNATURE_AUDIT ", log)

    def test_module_axiom_audit(self):
        path = self.root / "Signatures.lean"
        path.write_text(SIGNATURES.read_text() + "\naxiom unreviewed : False\n")
        with self.assertRaises(CheckError):
            signature_hashes(path, [SUBJECT], FEE / "lean", self.root)
        self.assertIn("non-standard axioms [unreviewed]", (self.root / "signatures.log").read_text())


if __name__ == "__main__":
    unittest.main()
