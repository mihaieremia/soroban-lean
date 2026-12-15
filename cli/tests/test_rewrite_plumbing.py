"""Every reader of a contract.llbc must see the diverging-call rewrite.

scan_extract rewrites contract.llbc after Charon. A module that pins, binds
or reports evidence from a contract.llbc must read it through
diverging_calls (recorded, pins, evidence or merge), so the rewrite
assumption and Charon's original digest can never be dropped on a new path.
"""
from pathlib import Path
import re
import unittest

CORE = Path(__file__).resolve().parents[1] / "srbl_core"

# Modules that name contract.llbc without deriving evidence from it.
EXEMPT = {
    "diverging_calls.py": "the rewrite itself",
    "extraction.py": "names Charon's destination and reads call inventories, no evidence",
    "manifest.py": "validates manifest paths only",
    "correspondence.py": "archives every artifact file as is, contract.charon.llbc included",
    "provenance.py": "pipeline extraction that never runs the rewrite",
    "transition_report.py": "runs its own Charon pipeline, which never runs the rewrite",
}


class RewritePlumbing(unittest.TestCase):
    def test_llbc_readers_go_through_diverging_calls(self):
        missing = []
        for path in sorted(CORE.glob("*.py")):
            text = path.read_text()
            if path.name in EXEMPT or "contract.llbc" not in text:
                continue
            if not re.search(r"\bdiverging_calls\.(recorded|pins|evidence|merge|summarize|bind|attach)\(", text):
                missing.append(path.name)
        self.assertEqual(missing, [], "read contract.llbc through diverging_calls in these modules")

    def test_exemptions_still_apply(self):
        for name in EXEMPT:
            self.assertTrue((CORE / name).is_file(), name)


if __name__ == "__main__":
    unittest.main()
