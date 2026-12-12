"""Explicit Lean specification checks, using synthetic inputs and a stubbed build."""
from argparse import Namespace
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import direct
from srbl_core.check import check
from srbl_core.execution import CheckError, digest, write_json


class FormalTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        home = self.home = Path(temp.name)
        self.args = Namespace(manifest=home / "manifest.json", goals=home / "goals.json",
                              formal_spec=home / "formal.json", signatures=home / "Signatures.lean",
                              technical=True, artifact=None, certificate=None, review=None,
                              require=[], out=home / "run")
        self.roots = {"credit": "escrow.Contract.credit", "refund": "escrow.Contract.refund"}
        self.prop = dict(id="balance", kind="rule", statement="Refund reverses a credit.",
                         endpoints=["credit", "refund"], theorem="Balance.refund")
        self.manifest = dict(version=1, contract="Cargo.toml", audit="audit/Cargo.toml",
                             lean="lean", module="Escrow", lean_modules=True, wasm="escrow.wasm",
                             proof="Proof.lean", statement_lock="lock.json", wasm_test="public",
                             assumptions=["Fresh account"], properties=[self.prop])
        self.goal = dict(id="balance", kind="rule", statement=self.prop["statement"],
                         endpoints=["credit", "refund"], source="Synthetic rule", requires=["extracted_source"],
                         assumptions=[], observations=["balance"], failure="no failures",
                         inputs="all amounts", witness="zero")
        self.goals = dict(format="srbl-goals-v1", goals=[self.goal], package="escrow")
        self.args.signatures.write_text("import Escrow\n")
        (home / "Proof.lean").write_text("-- synthetic\n")
        write_json(self.args.manifest, self.manifest)
        write_json(self.args.goals, self.goals)
        self.lock = {"Balance.refund": "a" * 64}
        write_json(home / "lock.json", dict(format="lean-expr-repr-v1", sha256=self.lock))
        self.spec = direct.specification(self.manifest, self.args.goals, self.args.signatures, self.roots)
        write_json(self.args.formal_spec, self.spec)
        self.provenance = dict(package="escrow", packages={}, obligations=[], fingerprint="implementation",
                               endpoints={ep: dict(root=root, kind="original", abi={"name": ep}, obligations=[])
                                          for ep, root in self.roots.items()})
        self.links = {ep: [name] for ep, name in self.roots.items()}
        self.helpers = []

    def build(self, manifest, out, *args, **kwargs):
        write_json(out / "provenance.json", self.provenance)
        write_json(out / "evidence.json", dict(properties={"balance": dict(links=self.links)},
                                              theorems={"Balance.refund": dict(helpers=self.helpers)}))
        return dict(status="passed", theorem_type_sha256=self.lock, assumptions=[], generated_sha256={},
                    manifest_sha256=digest(manifest), proof_sha256=digest(self.home / "Proof.lean"),
                    lean_inputs_sha256={}, wasm_sha256="hash", endpoints=list(self.roots), tools={}, source={})

    def trial(self, code, error=None):
        def signature(path, names, lean, out):
            (out / "signatures.log").write_text("")
            if error:
                raise CheckError(error)
            return self.lock

        with patch("srbl_core.check.offline"), patch("srbl_core.check.verify", side_effect=self.build), \
                patch("srbl_core.check.signature_hashes", side_effect=signature), \
                patch("srbl_core.check.build_review", return_value=dict(inputs={}, subject={}, missing=[])):
            data = check(self.args)
        self.assertEqual(data["exit_code"], code, data)
        return data

    def test_explicit_exact_binding(self):
        claim, = self.trial(0)["claims"]
        self.assertEqual(claim["evidence"]["extracted_source"], "proved_under_assumptions")
        self.assertEqual(claim["evidence"]["wasm_export"], "open")
        self.assertEqual(claim["audit"]["intent"], "unassessed")
        draft = json.loads((self.args.out / "review-draft.json").read_text())
        self.assertEqual(draft["inputs"]["formal_spec"], digest(self.args.formal_spec))
        self.assertEqual(draft["subject"]["formal_spec"], self.spec)
        source = (self.args.out / "FormalSignatures.lean").read_text()
        self.assertIn("`Escrow.Funs", source)
        self.assertIn("[`escrow.Contract.credit, `escrow.Contract.refund]", source)

    def test_invariant_roots_are_assigned_to_preservation_only(self):
        row = dict(initialization="B.initial", preservation={"credit": "B.in", "refund": "B.out"},
                   roots=self.roots)
        path = direct.audited_signatures(dict(properties={"inv": row}), self.manifest,
                                         self.args.signatures, self.home)
        sections = path.read_text().split("run_cmd do")[1:]
        self.assertIn("([] : List Name)", sections[0])
        self.assertIn("[`escrow.Contract.credit]", sections[1])
        self.assertIn("[`escrow.Contract.refund]", sections[2])

    def test_no_opt_in_no_credit(self):
        self.args.formal_spec = None
        self.assertIn("unsupported_requirement_or_signature", self.trial(3)["claims"][0]["missing"])

    def test_formal_scope_cannot_cover_compiled_code(self):
        self.args.require = ["wasm_export"]
        self.assertIn("whole_export_correspondence", self.trial(3)["claims"][0]["missing"])

    def test_signature_audit_failure_cannot_fall_back(self):
        self.assertIn("independent formal signature audit required",
                      self.trial(3, "missing root")["claims"][0]["missing"])

    def test_direct_and_complete_provenance(self):
        self.provenance["endpoints"]["credit"]["kind"] = "adapted"
        self.provenance["obligations"].append("missing source")
        self.links["refund"] = ["escrow.helper"]
        self.helpers.append("Proof.local")
        missing = self.trial(3)["claims"][0]["missing"]
        self.assertIn("credit: expected original ABI entry", missing)
        self.assertIn("refund: no direct generated root reference", missing)
        self.assertIn("missing source", missing)
        self.assertIn("Balance.refund: statement depends on local declarations", missing)

    def test_swapped_roots(self):
        self.spec["properties"]["balance"]["roots"]["refund"] = self.roots["credit"]
        write_json(self.args.formal_spec, self.spec)
        self.assertIn("refund: generated root mismatch", self.trial(4)["diagnostics"])

    def test_exact_inputs(self):
        for edit in (lambda s: s.update(goals_sha256="0" * 64),
                     lambda s: s.update(signatures_sha256="0" * 64),
                     lambda s: s["properties"]["balance"].update(theorem="Another.rule"),
                     lambda s: s["properties"]["balance"]["roots"].pop("refund"),
                     lambda s: s["properties"]["balance"].update(extra=True)):
            spec = deepcopy(self.spec)
            edit(spec)
            self.assertFalse(direct.validate(spec, self.manifest, self.goals, self.args.goals,
                                             self.args.signatures))
        self.args.signatures.write_text("changed")
        self.assertIn("formal_spec_mismatch", self.trial(4)["diagnostics"])

    def test_duplicate_keys_are_invalid(self):
        self.args.formal_spec.write_text('{"format":"first","format":"second"}')
        with self.assertRaisesRegex(CheckError, "duplicate JSON key"):
            self.trial(2)
