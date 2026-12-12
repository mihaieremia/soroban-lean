"""Portable controls for the stateful proof runner. The storage fixture separately exercises real Lean."""
from argparse import Namespace
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.execution import CheckError
from srbl_core.stateful import audit, bind, configuration, stateful


class StatefulTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.args = Namespace(manifest=self.root / "example.json", bridge=self.root / "bridge.json",
                              out=self.root / "fresh")
        self.config = dict(format="srbl-stateful-bridge-v1", module="GeneratedTransfer",
                           requirements="goals.json", proof="Proof.lean", drafts=[
                               dict(template="storage-persistence", alias="Transfer", theorem="Movement.committed",
                                    adapters={"write": "Movement.commit"})])
        self.abi = dict(name="save")
        self.planned = dict(requirements=[dict(property=dict(theorem="Movement.committed"))], typed_drafts=[
            dict(template="storage-persistence", requirement=dict(theorem="Movement.committed"),
                 source={"write": dict(abi=self.abi, lean=["native.Book.save"])}, endpoints=["save"],
                 binders=["State Key Error : Type", "key : Key", "write : State → State"],
                 obligations={"success": "...", "witness": "..."}, assumptions=["no expiry"])])
        self.provenance = dict(endpoints={"save": dict(abi=self.abi, root="audit.Book.save", kind="adapted",
                               obligations=["audit: opaque dependency sdk::store", "adapted call graph"])})

    def test_positions_and_adapter_scope(self):
        self.args.bridge.write_text(json.dumps(self.config))
        rows = bind(configuration(self.args.bridge), self.planned, self.provenance)
        item = rows[0]["bindings"]["write"]
        self.assertEqual(item["position"], 4)
        self.assertEqual(item["native"], ["native.Book.save"])
        self.assertEqual(item["correspondence_gaps"], self.provenance["endpoints"]["save"]["obligations"])
        commands = audit(rows, "MovementAeneas", self.config["module"])
        self.assertIn("args[4]!.getAppFn.isConstOf `Movement.commit", commands)
        self.assertIn("body.value.getUsedConstants.contains `audit.Book.save", commands)
        self.assertIn("target.isAppOf `Transfer", commands)
        self.assertIn("#audit_local_soroban_theorem Movement.committed", commands)

    def test_invalid_configuration(self):
        for edit in (lambda c: c.update(module="Another.Module"),
                     lambda c: c["drafts"][0].update(alias="Thing\n#check Bool"),
                     lambda c: c["drafts"][0].update(theorem="T, other"),
                     lambda c: c["drafts"][0].update(adapters={"write": False}),
                     lambda c: c["drafts"].extend(c["drafts"]),
                     lambda c: c.update(unknown="ignored")):
            config = deepcopy(self.config)
            edit(config)
            self.args.bridge.write_text(json.dumps(config))
            with self.assertRaises(CheckError):
                configuration(self.args.bridge)
        self.args.bridge.write_text('{"format":"v1","format":"other"}')
        with self.assertRaisesRegex(CheckError, "duplicate JSON"):
            configuration(self.args.bridge)

    def test_incomplete_or_ambiguous_evidence(self):
        for edit in (lambda c, p, e: p.update(typed_drafts=[]),
                     lambda c, p, e: p["requirements"].append(dict(property=dict(theorem="Extra.result"))),
                     lambda c, p, e: c.update(theorem="Other.proof"),
                     lambda c, p, e: c.update(adapters={"read": "Movement.commit"}),
                     lambda c, p, e: e.update(root=None),
                     lambda c, p, e: e.update(abi=dict(name="read")),
                     lambda c, p, e: e.update(obligations=["stale or independent adapter root"])):
            config, plan, prov = map(deepcopy, (self.config, self.planned, self.provenance))
            edit(config["drafts"][0], plan, prov["endpoints"]["save"])
            with self.assertRaises(CheckError):
                bind(config, plan, prov)

    def test_receipt_tracks_subject_and_preserves_failure(self):
        rows = bind(self.config, self.planned, self.provenance)
        subject = dict(theorem_types={"Movement.committed": "pin"}, drafts=rows)
        with patch("srbl_core.stateful.offline"), patch("srbl_core.stateful.check_bridge") as check:
            check.return_value = subject
            first = stateful(self.args)
            self.assertEqual(first["exit_code"], 0)
            self.args.out = self.root / "second"
            self.assertEqual(first["sha256"], stateful(self.args)["sha256"])
            self.args.out = self.root / "changed"
            subject["theorem_types"]["Movement.committed"] = "changed"
            self.assertNotEqual(first["sha256"], stateful(self.args)["sha256"])
            self.args.out = self.root / "incomplete"
            check.side_effect = CheckError("incomplete adapter")
            result = stateful(self.args)
            self.assertEqual(result["exit_code"], 3)
            self.assertNotIn("sha256", result)
            self.assertEqual(result, json.loads((self.args.out / "stateful.json").read_text()))
