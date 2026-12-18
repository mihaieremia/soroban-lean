"""Portable controls for repository diagnostics and CI evidence."""
from argparse import ArgumentParser, Namespace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from xml.etree import ElementTree as ET

from srbl_core import hybrid, hybrid_session, repository_report as views, workflow
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, digest, write_json
from srbl_core.pipeline import read


class RepositoryViews(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name).resolve()
        self.row = dict(id="min", entrypoints=["p::cap"], source="design", intent="locked",
                        citation="design#L2", predicate={"operation": "min"}, status="proved",
                        replay="passed", correspondence="open")
        self.report = dict(format=hybrid.FORMAT, exit_code=0, status="satisfied", mode="offline",
                           repository=dict(inventory=["p::cap"], inferences=[]),
                           assumptions=[], diagnostics=[], independent_judge=False,
                           require_coverage=True, obligations=[self.row])

    def render(self):
        data, md, xml = views.render(self.out, self.report)
        return read(data), md.read_text(), ET.parse(xml).getroot()

    def test_assurance_requires_claim_specific_replay_and_keeps_scopes_separate(self):
        pin = "a" * 64
        check = dict(endpoint="p::cap", root="cap", replay="passed", scope="source",
                     statement_sha256=pin, proof_sha256=pin, frozen_sha256=pin,
                     status="proved_under_assumptions")
        self.row.update(checks=[check], source_report="source/source.json")
        self.report["repository"]["inventory"].extend(["p::view", "p::other"])
        self.report["obligations"].extend([
            dict(self.row, id="second"),
            dict(self.row, id="third", checks=[dict(check, status="checked_under_adapter")]),
            dict(self.row, id="storage", status="checked_under_model", model_report="model.json",
                 theorem_types={"cap": pin}, receipt=pin, entrypoints=["p::view"], checks=[]),
            dict(self.row, id="missing", checks=[dict(check, frozen_sha256=None)]),
            dict(self.row, id="different", entrypoints=["p::other"]),
        ])
        data, md, _ = self.render()
        view = data["assurance"]
        self.assertEqual(view["counts"], dict(source=1, adapter=1, model=1, unresolved=2))
        self.assertEqual(view["without_source"], ["p::other", "p::view"])
        self.assertEqual(view["endpoints"]["p::cap"]["source"], ["min", "second"])
        self.assertIn("**1/3**", md)
        self.assertEqual(view["production_host"], "open")
        self.assertEqual(view["production_differential"], "not_assessed")
        check["replay"] = "missing"
        self.assertEqual(views.assurance(self.report)["counts"]["source"], 0)

    def test_record_premises_remain_visible(self):
        policy = dict(status="open", writers=[dict(endpoint="p::erase", operation="remove",
                                                 premise="exclude_matching_removal")], premises=["initial"])
        entry = dict(transition=dict(status="checked_under_model", record_policy=policy),
                     storage_status="open", dependencies=dict(unresolved=0), open=["production host"])
        self.report["strict"] = dict(status="incomplete", packages={}, endpoints={"p::cap": entry})
        _, md, xml = self.render()
        self.assertIn("Exclude successful removals of this key", md)
        self.assertIn("exclude_matching_removal", ET.tostring(xml, encoding="unicode"))

    def test_snapshot_condition_is_not_a_checked_ledger(self):
        policy = dict(status="open", writers=[], premises=["snapshot_changes"],
                      snapshots=dict(status="conditional_under_model", concrete_receipts_checked=False))
        entry = dict(transition=dict(status="checked_under_model", record_policy=policy),
                     storage_status="open", dependencies=dict(unresolved=0), open=["production host"])
        self.report["strict"] = dict(status="incomplete", packages={}, endpoints={"p::cap": entry})
        _, md, xml = self.render()
        self.assertIn("No concrete ledger receipts were checked", md)
        self.assertIn("snapshot_changes", ET.tostring(xml, encoding="unicode"))

    def test_source_gate_requires_every_selected_endpoint_and_claim(self):
        pin = "b" * 64
        self.row.update(source_report="source/source.json", checks=[
            dict(endpoint="p::cap", root="cap", replay="passed", scope="source",
                 statement_sha256=pin, proof_sha256=pin, frozen_sha256=pin,
                 status="proved_under_assumptions")])
        self.report["sha256"] = pin
        (self.out / "hybrid-session.json").touch()
        args = Namespace(command="report", directory=self.out, previous=None, require_source=True)
        with patch.object(hybrid_session, "current", return_value=self.out), \
                patch.object(hybrid, "_receipt", return_value=self.report):
            self.assertEqual(workflow.execute(args)["exit_code"], 0)
            args.require_accounting = True
            self.assertEqual(workflow.execute(args)["exit_code"], 3)
            args.require_accounting = False
            self.report["repository"]["inventory"].append("p::uncovered")
            self.assertEqual(workflow.execute(args)["exit_code"], 3)
            self.report["repository"]["inventory"].pop()
            self.report["obligations"].append(dict(self.row, id="weak", checks=[]))
            self.assertEqual(workflow.execute(args)["source_status"], "incomplete")
            self.report["exit_code"] = 1
            self.assertEqual(workflow.execute(args)["exit_code"], 1)

    def test_history_evidence_keeps_unresolved_fields_visible(self):
        history = {
            "units": dict(status="checked_under_model", theorem="SlotModel.history_net_units",
                          changes={"deposit": [dict(result=0, coefficient=1)]}, failed_delta=0),
            "other": dict(status="open", unsupported_transitions=["reset"]),
        }
        self.row.update(source="storage", status="checked_under_model", history_accounting=history)
        data, md, _ = self.render()
        self.assertEqual(data["requirements"][0]["history_accounting"], history)
        self.assertIn("SlotModel.history_net_units", md)
        self.assertIn("other | open | — | reset", md)
        self.assertEqual(data["assurance"]["counts"]["source"], 0)
        self.assertEqual(data["accounting"]["counts"], {"conditional": 1})

    def test_interruption_preserves_repository_mode_and_new_receipt(self):
        workspace = self.out / "project"
        workspace.mkdir()
        (workspace / "Cargo.toml").write_text("")
        (workspace / "Cargo.lock").write_text("")
        base = self.out / "run"
        parser = ArgumentParser()
        workflow.configure("repo", parser)
        args = parser.parse_args(["--workspace", str(workspace), "--out", str(base)],
                                 namespace=Namespace(command="repo"))
        options = Namespace(command="continue", directory=base, attempts=3, jobs=None, timeout=None,
                            budget=None, stop_after=None)

        def finish(config, target):
            self.assertTrue(config.repository and config.require_coverage and config.auto_repair)
            self.assertEqual(config.attempts, 3)
            self.assertEqual(config.provider, "offline")
            self.report["artifacts"] = {p.name: digest(p) for p in views.render(target, self.report)}
            self.report["sha256"] = fingerprint(self.report)
            write_json(target / "hybrid.json", self.report)
            return self.report

        with patch.object(hybrid, "_inputs", return_value={"spec": None}), \
                patch("srbl_core.routing._claude", side_effect=AssertionError):
            with patch.object(hybrid, "_execute", side_effect=CheckError("interrupted")):
                with self.assertRaises(CheckError):
                    workflow.execute(args)
            self.assertEqual(hybrid_session.load(base)["status"], "interrupted")
            with patch.object(hybrid, "_execute", side_effect=finish):
                workflow.execute(options)
            self.assertEqual(hybrid_session.current(base), base / "restart-1")
            self.assertEqual(hybrid._receipt(hybrid_session.current(base)), self.report)
            self.assertEqual(workflow.execute(Namespace(command="report", directory=base, previous=None)),
                             self.report)

    def test_views_are_repeatable_and_checked_on_read(self):
        paths = views.render(self.out, self.report)
        pins = {p.name: digest(p) for p in paths}
        self.report.update(artifacts=pins)
        self.report["sha256"] = fingerprint(self.report)
        write_json(self.out / "hybrid.json", self.report)
        self.assertEqual(read(paths[0])["counts"], {"proved": 1})
        self.assertEqual({p.name: digest(p) for p in views.render(self.out, self.report)}, pins)
        self.assertEqual(hybrid._receipt(self.out), self.report)
        paths[2].write_text("different")
        with self.assertRaises(CheckError):
            hybrid._receipt(self.out)

    def test_advisory_cannot_cover_or_fail_requirements(self):
        suggestion = dict(self.row, source="inferred", intent="inferred", status="open",
                          entrypoints=["p::read"], id="badge", assumptions=["Live entry"],
                          checks=[dict(assumptions=["Faithful codecs"])])
        self.report["repository"]["inferences"].append(suggestion)
        data, md, suite = self.render()
        self.assertIn("Live entry", md)
        self.assertIn("Faithful codecs", md)
        self.assertEqual(data["counts"], {"proved": 1})
        self.assertEqual(data["advisory"][0]["disposition"], "proof_open")
        self.assertEqual(suite.get("skipped"), "1")
        self.assertEqual(suite.get("failures"), "0")
        self.report["repository"]["inventory"].append("p::read")
        self.report.update(exit_code=3, status="incomplete")
        data, _, suite = self.render()
        self.assertEqual(data["uncovered"], ["p::read"])
        self.assertEqual(suite.get("failures"), "1")

    def test_open_reasons_and_refutations(self):
        variants = [
            (dict(entrypoints=[]), "endpoint_unresolved"),
            (dict(predicate=None), "predicate_missing"),
            (dict(intent="open"), "intent_open"),
            (dict(replay=None), "replay_missing"),
            (dict(status="open"), "proof_open"),
            (dict(status="refuted"), "refuted"),
            (dict(status="refuted_under_model"), "refuted_under_model"),
            (dict(status="refuted_lean_only"), "refuted_lean_only")]
        self.report.update(exit_code=1, status="failed", obligations=[
            dict(self.row, id=reason, **fields) for fields, reason in variants])
        data, _, suite = self.render()
        self.assertEqual(data["counts"], {"endpoint_unresolved": 1, "predicate_missing": 1,
                         "intent_open": 1, "replay_missing": 1, "proof_open": 1,
                         "refuted": 1, "refuted_under_model": 1, "refuted_lean_only": 1})
        self.assertEqual(suite.get("failures"), str(len(variants)))

    def test_review_issues_and_xml_escaping(self):
        self.row.update(id="alpha & beta | <bad>", review={"issues": ["<details>\x01"]},
                        checks=[{"diagnostics": ["problem"]}])
        self.report.update(exit_code=3, status="incomplete", independent_judge=True)
        data, md, suite = self.render()
        self.assertEqual(data["requirements"][0]["diagnostics"], ["<details>\x01", "problem"])
        self.assertIn("&#124; &lt;bad&gt;", md)
        self.assertEqual(suite.find("testcase").get("name"), self.row["id"])
        self.assertEqual(suite.find("testcase/failure").text, "<details>?\nproblem")

    def test_model_scope_and_global_error(self):
        self.row.update(source="transfer", status="checked_under_model")
        self.report.update(exit_code=4, status="changed", diagnostics=["inputs changed"])
        data, _, suite = self.render()
        self.assertEqual(data["counts"], {"checked_under_model": 1})
        self.assertEqual(suite.find("testcase/failure").text, "inputs changed")

    def test_unified_v1_report_sections(self):
        pin = "c" * 64
        self.row.update(checks=[dict(
            endpoint="p::cap", root="cap", replay="passed", scope="source",
            statement_sha256=pin, proof_sha256=pin, frozen_sha256=pin,
            status="proved_under_assumptions",
        )])
        self.report["repository"].update(
            endpoint_index={
                "p::cap": dict(
                    source=dict(status="resolved", file="src/lib.rs", line=10),
                    closure=dict(status="resolved", helpers=[]),
                    translation="translated",
                ),
            },
            storage_inference={
                "p::cap": dict(outputs=1, status="drafted", drafts=1, diagnostics=[]),
            },
            llbc_effects=dict(endpoints={"p::cap": dict(comparison="same")}),
            inferences=[
                dict(
                    id="acct-round", kind="accounting", entrypoints=["p::cap"],
                    source="inferred", intent="inferred", status="proved",
                    predicate=dict(operation="rounding"),
                    lean_checks=[dict(
                        method="fixed_div_floor", actual="floor", required="floor",
                        ok=True, axioms=["propext", "Quot.sound"],
                    )],
                ),
                dict(
                    id="draft-bridge", kind="storage", entrypoints=["p::cap"],
                    source="storage", intent="inferred", status="bridged_to_extraction",
                    replay="passed",
                    bridge=dict(status="bridged_to_extraction", theorem="Bridge0.claim", receipt=pin),
                    theorem_types={"Bridge0.claim": pin},
                ),
                dict(
                    id="hyp-1", entrypoints=["p::cap"], source="provider", intent="inferred",
                    status="open", hypothesis=True, description="check fee cap",
                    ai_review=dict(status="flagged"),
                ),
            ],
        )
        data, md, _ = self.render()
        self.assertEqual(data["accounting"]["counts"], {"proved": 1, "conditional": 1})
        self.assertEqual(len(data["lean_receipts"]), 3)
        for heading in (
            "Translation status: translated 1",
            "LLBC differential: same 1",
            "### Accounting math proofs & refutations",
            "fixed_div_floor: floor vs floor",
            "## Bridged extraction drafts",
            "Bridge0.claim",
            "## Provider hypotheses",
            "check fee cap",
            "## Lean standard-axiom receipts",
            "propext, Quot.sound",
        ):
            self.assertIn(heading, md)
