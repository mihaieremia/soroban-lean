"""Synthetic forwarding paths, open scopes and accounting verdict separation."""
from hashlib import sha256
import unittest

from srbl_core import repository_report, storage_helpers
from srbl_core.execution import CheckError


ROOT = "pub fn save(env: Env, qty: u32) -> u32 { helpers::forward(&env, qty) }"


def helper(name, parent, body):
    source = f"fn {name}(e: &Env, n: u32) -> u32 {{ {body} }}"
    return dict(path="p::helpers::" + name, source=source, sha256=sha256(source.encode()).hexdigest(),
                called_by=[parent], file="helpers.rs", line=3, citation="helpers.rs#L3")


def graph():
    return dict(status="complete", root=dict(path="p::save"), helpers=[
        helper("forward", "p::save", "commit(e, n)"),
        helper("commit", "p::helpers::forward",
               "let store = e.storage().persistent(); store.set(&Key::Units, &n); n")])


class ForwardTests(unittest.TestCase):
    def test_typed_forwarding(self):
        closure = graph()
        effects, chain = storage_helpers.forwarded(ROOT, "save", closure)
        row = effects["endpoints"]["save"]
        self.assertEqual(row["effects"], [dict(op="set", field="units", value="qty")])
        self.assertEqual(row["result_expressions"], ["qty"])
        self.assertEqual(chain[-1]["arguments"], {"e": "env", "n": "qty"})
        site, = storage_helpers.observations(closure)
        self.assertEqual(site["path"], ["p::helpers::forward", "p::helpers::commit"])
        self.assertEqual(site["scope"], "reachable_site")
        self.assertEqual(site["effect"]["operation"], "set")

    def test_declines_ambiguous_or_unbound_calls(self):
        for text in [ROOT.replace("qty)", "qty + 1)"), ROOT.replace("u32", "u64"),
                     ROOT.replace("helpers::", "log(); helpers::")]:
            self.assertIsNone(storage_helpers.forwarded(text, "save", graph()))
        closure = graph()
        closure["status"] = "partial"
        self.assertIsNone(storage_helpers.forwarded(ROOT, "save", closure))
        self.assertEqual(len(storage_helpers.observations(closure)), 1)
        closure = graph()
        closure["helpers"].append(closure["helpers"][-1])
        self.assertIsNone(storage_helpers.forwarded(ROOT, "save", closure))
        closure = graph()
        closure["helpers"][0]["called_by"] = ["p::other"]
        self.assertFalse(storage_helpers.observations(closure))
        self.assertIsNone(storage_helpers.forwarded(ROOT, "save", closure))

    def test_content_binding(self):
        closure = graph()
        closure["helpers"][-1]["source"] += " "
        with self.assertRaises(CheckError):
            storage_helpers.forwarded(ROOT, "save", closure)
        with self.assertRaises(CheckError):
            storage_helpers.observations(closure)


class AccountingCoverageTests(unittest.TestCase):
    def test_model_and_missing_coverage(self):
        report = dict(independent_judge=False, status="satisfied",
                      repository=dict(inventory=["p::save", "p::other"], inferences=[],
                                      storage_inference={"p::save": dict(status="drafted", drafts=1)}),
                      obligations=[dict(id="save", source="storage", entrypoints=["p::save"],
                                        status="checked_under_model", replay="passed")])
        result = repository_report.accounting(report)
        self.assertEqual(result["status"], "incomplete")
        self.assertEqual(result["counts"], {"conditional": 1})
        self.assertEqual(result["missing"], {"p::other": "not_assessed"})
        report["obligations"][0]["status"] = "refuted_under_model"
        self.assertEqual(repository_report.accounting(report)["status"], "refuted")

    def test_unrelated_success_never_covers_drafts(self):
        goal = dict(id="read", source="design", status="proved", replay="passed",
                    predicate={"operation": "read"}, intent="locked", entrypoints=["p::save"])
        draft = dict(goal, id="conservation", kind="accounting", source="inferred", intent="inferred")
        report = dict(independent_judge=False, status="satisfied", obligations=[goal],
                      repository=dict(inventory=["p::save"], inferences=[draft],
                                      storage_inference={"p::save": dict(status="drafted", drafts=1)}))
        result = repository_report.accounting(report)
        self.assertEqual(result["status"], "incomplete")
        self.assertEqual(result["counts"], {"open": 1})
