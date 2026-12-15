"""Portable strategy controls. Direct execution adds an offline Lean replay."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import tempfile
import unittest

from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, digest
from srbl_core.proof_repair import render
from srbl_core.strategies import candidates, publish


COMPAT = dict(domain_sha256=fingerprint(["Nat"]), predicate_sha256=fingerprint("successor"))
ORIGIN = dict(statement_sha256="a" * 64, proof_sha256="b" * 64, candidate_key="c" * 64,
              replay="passed")
CLAIM = {"eq": [{"add": ["x", 1]}, {"add": ["x", 1]}]}
HELPER = {"have": "identity", "claim": CLAIM, "proof": ["rfl"]}
PROPOSAL = {"steps": ["intro x", "unfold_root", HELPER, "exact identity"]}
ROOT = "New.increment"


class IndexTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.store = Path(temp.name) / "strategies"

    def test_scoped_lemma_lookup(self):
        self.assertEqual(candidates(self.store, COMPAT, ROOT), [])
        self.assertFalse(self.store.exists())
        key = publish(self.store, COMPAT, PROPOSAL, ORIGIN)
        row, = candidates(self.store, COMPAT, ROOT, lemma=CLAIM)
        self.assertEqual(row, dict(id=key, proposal=PROPOSAL, provenance=ORIGIN, lemmas=[HELPER]))
        self.assertIn("unfold «New».«increment»", render(row["proposal"], ROOT))
        self.assertEqual(candidates(self.store, COMPAT, ROOT, lemma={"eq": [0, 0]}), [])
        for field in COMPAT:
            stale = dict(COMPAT, **{field: "f" * 64})
            self.assertEqual(candidates(self.store, stale, ROOT), [])

    def test_named_lemma_lookup(self):
        proposal = {"steps": ["intros", "unfold_root", "lemma_partition"]}
        publish(self.store, COMPAT, proposal, ORIGIN)
        row, = candidates(self.store, COMPAT, ROOT, lemma="lemma_partition")
        self.assertEqual(row["lemmas"], ["lemma_partition"])
        self.assertEqual(row["proposal"], proposal)
        self.assertEqual(candidates(self.store, COMPAT, ROOT, lemma="lemma_quotient"), [])

    def test_concurrent_publication_deduplicates_distinct_origins(self):
        def write(number):
            origin = dict(ORIGIN, candidate_key=fingerprint(number % 3))
            return publish(self.store, COMPAT, PROPOSAL, origin)

        with ThreadPoolExecutor(max_workers=4) as pool:
            keys = set(pool.map(write, range(16)))
        self.assertEqual(len(keys), 3)
        self.assertEqual(len(list(self.store.rglob("*.json"))), 3)
        row, = candidates(self.store, COMPAT, ROOT)
        self.assertEqual(row["id"], min(keys))
        simple = publish(self.store, COMPAT, {"steps": ["rfl"]}, ORIGIN)
        self.assertEqual(candidates(self.store, COMPAT, ROOT, limit=1)[0]["id"], simple)

    def test_forbidden_entries(self):
        for origin in ({}, dict(ORIGIN, replay="pending"), dict(ORIGIN, proof_sha256=None)):
            with self.assertRaises(CheckError):
                publish(self.store, COMPAT, PROPOSAL, origin)
        with self.assertRaises(CheckError):
            publish(self.store, COMPAT, {"steps": ["sorry"]}, ORIGIN)
        for limit in (False, 0, 13):
            with self.assertRaises(CheckError):
                candidates(self.store, COMPAT, ROOT, limit=limit)
        self.assertFalse(self.store.exists())

    def test_reject_modified_entries_even_with_recomputed_hash(self):
        key = publish(self.store, COMPAT, PROPOSAL, ORIGIN)
        path = self.store / fingerprint(COMPAT) / (key + ".json")
        entry = json.loads(path.read_text())
        entry["proposal"]["steps"] = ["admit"]
        entry["lemmas"] = []
        path.write_text(json.dumps(entry))
        with self.assertRaisesRegex(CheckError, "identity"):
            candidates(self.store, COMPAT, ROOT)
        path.rename(path.with_name(fingerprint(entry) + ".json"))
        with self.assertRaisesRegex(CheckError, "unsupported tactic"):
            candidates(self.store, COMPAT, ROOT)

    def test_no_bucket_redirect(self):
        self.store.mkdir()
        (self.store / fingerprint(COMPAT)).symlink_to(self.store.parent, target_is_directory=True)
        with self.assertRaises(CheckError):
            publish(self.store, COMPAT, PROPOSAL, ORIGIN)
        with self.assertRaises(CheckError):
            candidates(self.store, COMPAT, ROOT)


if __name__ == "__main__":
    from unittest.mock import Mock
    from srbl_core.execution import run
    from srbl_core.lean import PROOF_FILE, compare_statements, signature_hashes, theorem_commands
    from srbl_core.proof_repair import repair

    class OfflineLeanTests(unittest.TestCase):
        def test_cross_contract_helper_rechecked_by_lean(self):
            library = Path(__file__).resolve().parents[2]
            run(["lake", "build", "SorobanLean.ProofAudit"], library, timeout=120)
            with tempfile.TemporaryDirectory() as work:
                home = Path(work)
                store = home / "strategies"
                audit = "\n" + theorem_commands(["claim"], True) + "\n#assert_module_standard_axioms\n"

                def check(name, increment, recorded=None):
                    folder = home / f"{name}{increment}"
                    lean = folder / "lean"
                    root = name + ".increment"
                    source = lean / "EndpointScan" / "Funs.lean"
                    source.parent.mkdir(parents=True)
                    source.write_text(f"def {root} (x : Nat) := x + {increment}\n")
                    path = folder / "Signatures.lean"
                    path.write_text("import SorobanLean.ProofAudit\n" + source.read_text()
                                    + f"def claim : Prop := ∀ x : Nat, {root} x = x + 1\n")
                    expected = signature_hashes(path, ["claim"], library, folder)

                    def validate(text):
                        (lean / PROOF_FILE).write_text(text + audit)
                        run(["lake", "env", "lean", "--root", lean, lean / PROOF_FILE],
                            library, folder / "proof.log", timeout=60)

                    rows = candidates(store, COMPAT, root, lemma=CLAIM)
                    result = repair(lean, folder, {"theorem": "claim"}, path, expected, root,
                                    recorded, validate, attempts=1, local=recorded is None, strategies=rows)
                    replay = folder / "replay"
                    replay.mkdir()
                    (replay / PROOF_FILE).write_bytes((lean / PROOF_FILE).read_bytes())
                    run(["lake", "env", "lean", "--root", replay, replay / PROOF_FILE],
                        library, replay / "proof.log", timeout=60)
                    compare_statements(replay / "proof.log", ["claim"], expected)
                    origin = dict(statement_sha256=expected["claim"], proof_sha256=digest(lean / PROOF_FILE),
                                  candidate_key=fingerprint([digest(path), digest(source)]), replay="passed")
                    return publish(store, COMPAT, result["winning_proposal"], origin), result

                recorded = Mock()
                recorded.request.return_value = PROPOSAL
                key, _ = check("Origin", 1, recorded)
                new_key, result = check("New", 1)
                self.assertNotEqual(key, new_key)
                self.assertEqual(result["strategy_id"], key)
                with self.assertRaisesRegex(CheckError, "exhausted"):
                    check("Changed", 2)
                self.assertEqual(len(list(store.rglob("*.json"))), 2)

    unittest.main()
