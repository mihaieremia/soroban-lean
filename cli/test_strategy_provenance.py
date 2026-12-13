"""Portable controls for strategy discovery and post-replay publication."""
from argparse import Namespace
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, digest
from srbl_core.hybrid import Orchestration
from srbl_core.lean import PROOF_FILE
from srbl_core.strategy_provenance import validate_directory


class StrategyProvenance(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.cache = self.base / "index"
        self.model = self.base / "SorobanLean/ProofAudit.lean"
        self.model.parent.mkdir()
        self.model.write_text("model")
        self.proposal = dict(steps=["rfl"])
        self.subject("alpha")

    def subject(self, name):
        folder = self.base / name
        self.lean = folder / "lean"
        self.replay = folder / "replay"
        for project in (self.lean, self.replay):
            (project / "EndpointScan").mkdir(parents=True)
            (project / "EndpointScan/Funs.lean").write_text(f"def {name}.method := 1")
            (project / "lean-toolchain").write_text("toolchain")
            (project / PROOF_FILE).write_text(f"theorem claim : {name}.method = 1 := by rfl")
        lock = folder / "Cargo.lock"
        lock.write_text(f'[[package]]\nname = "{name}"\nversion = "1"\n[[package]]\nname = "sdk"\n')
        scan = dict(lockfile=dict(path=str(lock), after_sha256=digest(lock)), members={name: {}})
        args = Namespace(auto_repair=True, mode="offline", attempts=2, knowledge=self.cache)
        self.ctx = Orchestration(scan, args, None, None)
        self.ctx.runtime = dict(tools={"lake": "1"})
        self.path = folder / "Signatures.lean"
        self.path.write_text(f"def claim : Prop := {name}.method = 1")
        self.statement = hashlib.sha256(name.encode()).hexdigest()
        self.row = dict(abi=dict(inputs=[], outputs=["u32"]), goal={}, theorem="claim",
                        root=f"{name}.method", imported_models={"SorobanLean.ProofAudit": digest(self.model)})
        self.ctx.candidate(self.row, self.lean, self.statement, None)
        olean = self.base / ".lake/build/lib/lean/SorobanLean/ProofAudit.olean"
        (folder / "signature-imports.log").write_text(json.dumps(
            {"importArts": {"SorobanLean.ProofAudit": [[str(olean)]]}}))
        (self.replay / "proof.log").write_text("SRBL_THEOREM_TYPE " + json.dumps(dict(name="claim", type=name)))

    def discover(self):
        return self.ctx.knowledge_candidates(self.row, self.lean, self.statement, None, self.path)

    def complete(self, strategy=None):
        proof = digest(self.lean / PROOF_FILE)
        record = dict(status="candidate_checked", winning_proposal=self.proposal, strategy_id=strategy,
                      attempts=[dict(status="candidate_checked", proposal_sha256=fingerprint(self.proposal),
                                     candidate_sha256=proof, strategy_id=strategy)])
        self.row.update(replay="passed", statement_sha256=self.statement, status="proved_under_assumptions",
                        proof_sha256=proof, proof_repair=record,
                        model={"Funs.lean": digest(self.lean / "EndpointScan/Funs.lean")})

    def publish(self):
        self.ctx.publish_knowledge(self.row, self.lean, self.statement, None, self.path, self.proposal)

    def test_reuse_distinct_contract_and_recheck(self):
        self.assertEqual(self.discover(), [])
        self.complete()
        self.publish()
        source = self.row["knowledge"]["published"]
        first = self.statement
        self.subject("beta")
        candidate, = self.discover()
        self.assertEqual(candidate["id"], source)
        self.assertEqual(candidate["provenance"]["statement_sha256"], first)
        self.assertNotEqual(first, self.statement)
        self.assertNotIn("replay", self.row)
        self.complete(source)
        self.publish()
        self.assertEqual(self.row["knowledge"]["rechecked"], source)
        self.assertNotEqual(source, self.row["knowledge"]["published"])

    def test_dependency_changes_exclude_recipe(self):
        self.discover()
        self.complete()
        self.publish()
        for change in ("abi", "tool", "model", "predicate", "adapter", "assumption", "cargo"):
            self.subject(change)
            if change == "abi":
                self.row["abi"]["outputs"] = ["u64"]
            elif change == "tool":
                self.ctx.runtime["tools"]["lake"] = "2"
            elif change == "model":
                self.row["imported_models"]["SorobanLean.ProofAudit"] = "1"*64
            elif change == "predicate":
                self.path.write_text(self.path.read_text().replace("= 1", "= 0"))
            elif change == "adapter":
                self.row["adapter"] = dict(assumptions=["extra"])
            elif change == "assumption":
                self.row["goal"]["assumptions"] = ["extra"]
            else:
                lock = self.ctx.scan["lockfile"]
                path = Path(lock["path"])
                path.write_text(path.read_text().replace("sdk", "sdk2"))
                lock["after_sha256"] = digest(path)
            self.assertEqual(self.discover(), [], change)

    def test_no_publication_on_mutation(self):
        for name in ("proof", "log", "model", "nested", "statement", "unreplayed", "unbound", "source"):
            self.subject(name)
            self.discover()
            self.complete()
            if name == "proof":
                (self.replay / PROOF_FILE).write_text("changed")
            elif name == "log":
                (self.replay / "proof.log").write_text("")
            elif name == "model":
                (self.replay / "EndpointScan/Funs.lean").write_text("changed")
            elif name == "nested":
                nested = self.replay / "EndpointScan/Helpers/Funs.lean"
                nested.parent.mkdir()
                nested.write_text("def extra := 1")
            elif name == "statement":
                self.path.write_text("changed")
            elif name == "unreplayed":
                self.row.pop("replay")
            elif name == "unbound":
                self.row["proof_repair"]["attempts"][0]["proposal_sha256"] = "a"*64
            else:
                self.model.write_text("changed")
            with self.assertRaises(CheckError, msg=name):
                self.publish()
            self.assertFalse(self.cache.exists())

    def test_require_explicit_repair_outside_inputs(self):
        args = Namespace(workspace=self.base / "contract", synthetic_root=self.base,
                         knowledge=self.cache, auto_repair=True)
        with self.assertRaises(CheckError):
            validate_directory(args)
        args.synthetic_root = None
        validate_directory(args)
        args.auto_repair = False
        with self.assertRaises(CheckError):
            validate_directory(args)
