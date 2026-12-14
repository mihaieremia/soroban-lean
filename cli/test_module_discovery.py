"""Recorded helper-aware source discovery. No live provider or workspace required."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from srbl_core import discover_rules, helper_closure, obligations, source_resolution
from srbl_core.evidence import fingerprint
from srbl_core.routing import Router
from srbl_core.spec_input import compile_spec


def pin(text):
    return sha256(text.encode()).hexdigest()


TARGET = "p::pick"
RULE = dict(predicate={"operation": "min"}, domain="all", assumptions=[])
HYPOTHESIS = dict(hypothesis="Return the lesser of x and y.", references=[0, 1])
MATCH = dict(status="matched", issues=[])
DISSENT = dict(status="open", issues=["The return condition is unclear."])


class ModuleDiscovery(unittest.TestCase):
    def setUp(self):
        session = TemporaryDirectory()
        self.addCleanup(session.cleanup)
        self.root = Path(session.name).resolve()
        src = self.root / "src"
        src.mkdir()
        (src / "lib.rs").write_text("mod methods; mod helpers;")
        self.module = src / "methods.rs"
        self.module.write_text("""
#[contractimpl]
impl Policy for Example {
    fn pick(env: Env, x: u32, y: u32) -> u32 {
        // private method comment
        helpers::less(x,y)
    }
}
fn unrelated_private() {}
""")
        self.helper = src / "helpers.rs"
        snippet = 'pub(crate) fn less(x:u32,y:u32)->u32 { /* private */ log!("private"); x.min(y) }'
        self.helper.write_text(snippet + "\nfn unrelated_private() {}")
        row = dict(file="src/helpers.rs", line=1, end_line=1, source=snippet,
                   source_sha256=pin(self.helper.read_text()), sha256=pin(snippet))
        self.closures = {TARGET: dict(status="complete", helpers=[row], sha256=pin("closure"))}
        abi = dict(name="pick", inputs=[dict(name=n, type="u32", doc="private") for n in ("x", "y")],
                   outputs=["u32"], doc="private")
        package = dict(project=dict(source="src/lib.rs"), endpoints=[dict(name="pick", abi=abi)],
                       status="discovered")
        self.scan = dict(status="completed", workspace=str(self.root), packages={"p": package})
        self.resolved = source_resolution.resolve(self.scan)
        self.assertEqual(self.resolved[TARGET]["status"], "resolved")
        self.sources = {"p": self.module.read_text()}
        self.plan = obligations.collect(self.scan, sources=self.sources)

    def router(self, *answers):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        return Router(temp.name, provider="recorded", responses=list(answers), attempts=1)

    def discover(self, router):
        return discover_rules.discover(self.plan, self.scan, self.sources, router,
                                       resolved=self.resolved, closures=self.closures)

    def test_typed_packet_and_replay(self):
        before = deepcopy(self.plan)
        router = self.router(RULE, MATCH)
        with patch.object(router, "request", wraps=router.request) as calls:
            draft = self.discover(router)
        self.assertEqual(self.plan, before)
        self.assertEqual([c.args[0] for c in calls.call_args_list], ["discover", "review"])
        first, second = [c.args[1] for c in calls.call_args_list]
        self.assertIn("fn pick", first["rust"])
        self.assertIn("fn less", first["helpers"][0]["rust"])
        self.assertIn(pin(self.helper.read_text()), first["helpers"][0]["citation"])
        self.assertNotIn("private", str(first) + str(second))
        self.assertNotIn(str(self.root), str(first))
        self.assertEqual(first["context_sha256"], second["context_sha256"])
        self.assertNotIn("claim", first)
        self.assertIn("{root}", second["claim"]["statement"])
        entry, = draft["obligations"]
        self.assertEqual(entry["source"], "inferred")
        self.assertEqual(entry["intent"], "inferred")
        self.assertEqual(entry["ai_review"], MATCH)
        self.assertEqual(entry["proof"], "open")
        self.assertEqual(entry["dependencies"]["discovery"]["sources"][1]["file"], "src/helpers.rs")
        rules, _ = compile_spec(obligations.to_spec(draft), self.scan)
        self.assertEqual(rules["p", "pick"][0]["operation"], "min")
        self.assertEqual(draft, self.discover(Router(router.directory)))

    def test_reviewed_hypothesis_never_becomes_a_proof(self):
        for review in (MATCH, DISSENT, {"_error": "timeout"}):
            with self.subTest(review=review):
                router = self.router(HYPOTHESIS, review)
                draft = self.discover(router)
                entry, = draft["obligations"]
                self.assertEqual(entry["hypothesis"], HYPOTHESIS)
                self.assertEqual(entry["intent"], "inferred")
                self.assertEqual((entry["proof"], entry["status"]), ("open", "open"))
                self.assertIsNone(entry["predicate"])
                self.assertEqual(entry["ai_review"]["status"], review.get("status", "open"))
                prop, = obligations.to_spec(draft)["properties"]
                self.assertEqual(prop["operation"], "unresolved")
                self.assertEqual(self.discover(Router(router.directory)), draft)

    def test_dissent_and_invalid_reviews_cannot_promote_a_rule(self):
        for review in (DISSENT, dict(MATCH, issues=["unresolved"]), dict(MATCH, proof="passed"),
                       {"_error": "timeout"}):
            with self.subTest(review=review):
                entry, = self.discover(self.router(RULE, review))["obligations"]
                self.assertEqual(entry["status"], "open")
                self.assertIsNone(entry["predicate"])

    def test_no_out_of_scope_or_invalid_hypotheses(self):
        for bad in (dict(HYPOTHESIS, references=[]), dict(HYPOTHESIS, references=[1]),
                    dict(HYPOTHESIS, references=[0, 2]), dict(HYPOTHESIS, references=[False]),
                    dict(HYPOTHESIS, hypothesis="\n"), dict(HYPOTHESIS, predicate=RULE["predicate"])):
            router = self.router(bad)
            entry, = self.discover(router)["obligations"]
            self.assertEqual(entry["status"], "open")
            self.assertNotIn("hypothesis", entry)
            self.assertEqual(router.summary()["requests"], 1)

    def test_observed_counter_scenario_is_never_matched(self):
        # Recorded shape of a live run: the hypothesis spells out an aliasing overwrite and the
        # source review answers matched. The scenario must be attached and the claim flagged.
        alias = dict(hypothesis="Return the lesser of x and y. If x == y, the second argument is ignored.",
                     references=[0, 1])
        listed = dict(HYPOTHESIS, scenarios=["x and y name one slot, so one update is lost"])
        reviewed = dict(status="flagged", issues=[], scenarios=["equal x and y overwrite one result"])
        cases = ((alias, MATCH, "x == y: If x == y, the second argument is ignored."),
                 (listed, MATCH, "x and y name one slot, so one update is lost"),
                 (HYPOTHESIS, reviewed, "equal x and y overwrite one result"),
                 (listed, DISSENT, "x and y name one slot, so one update is lost"))
        for answer, review, scenario in cases:
            with self.subTest(answer=answer, review=review):
                router = self.router(answer, review)
                draft = self.discover(router)
                entry, = draft["obligations"]
                self.assertEqual(entry["ai_review"]["status"], "flagged")
                self.assertIn(scenario, entry["ai_review"]["scenarios"])
                self.assertIn("Counter-scenario: " + scenario, entry["diagnostics"])
                self.assertIn("Source review: flagged", entry["diagnostics"])
                self.assertEqual((entry["status"], entry["intent"]), ("open", "inferred"))
                self.assertEqual(self.discover(Router(router.directory)), draft)
                from srbl_core.repository_report import _disposition
                self.assertEqual(_disposition(entry, False), "flagged_hypothesis")
        self.assertEqual(self.discover(self.router(HYPOTHESIS, MATCH))["obligations"][0]["ai_review"], MATCH)
        for bad in (dict(status="flagged", issues=[]), dict(status="flagged", issues=[], scenarios=[]),
                    dict(MATCH, scenarios=["x"]), dict(status="flagged", issues=[], scenarios=["\n"])):
            with self.subTest(review=bad):
                entry, = self.discover(self.router(HYPOTHESIS, bad))["obligations"]
                self.assertEqual(entry["ai_review"]["status"], "open")
        entry, = self.discover(self.router(RULE, reviewed))["obligations"]
        self.assertIsNone(entry["predicate"])
        self.assertIn("Source review flagged.", entry["diagnostics"])

    def test_argument_alias_sentences(self):
        names = ["credit_to", "credit", "debit_from", "debit"]
        text = ("If credit_to == debit_from, the second write overwrites the first, so credit has no effect. "
                "Otherwise credit_to gains credit.")
        self.assertEqual(discover_rules.argument_aliases(text, names),
                         ["credit_to == debit_from: If credit_to == debit_from, the second write overwrites "
                          "the first, so credit has no effect."])
        self.assertEqual(discover_rules.argument_aliases("credit_to gains credit and debit_from loses debit.", names), [])
        self.assertEqual(discover_rules.argument_aliases("If credit_to is the same as debit_from, it nets out.", names),
                         ["credit_to == debit_from: If credit_to is the same as debit_from, it nets out."])

    def test_hypothesis_retry_preserves_advisory_scope(self):
        with TemporaryDirectory() as queue:
            invalid = dict(HYPOTHESIS, references=[0, "h1"])
            router = Router(queue, provider="recorded", responses=[invalid, HYPOTHESIS, MATCH], attempts=2)
            result = self.discover(router)
            entry, = result["obligations"]
            self.assertEqual(entry["hypothesis"], HYPOTHESIS)
            self.assertIsNone(entry["predicate"])
            self.assertEqual(entry["intent"], "inferred")
            self.assertEqual(router.summary()["events"][0]["feedback"]["code"], "hypothesis_shape")
            self.assertEqual(result, self.discover(Router(queue, provider="offline", attempts=2)))

    def test_source_pins_and_resolution_fail_closed(self):
        router = self.router(RULE, MATCH)
        for path in (self.module, self.helper):
            original = path.read_text()
            path.write_text(original + " ")
            entry, = self.discover(router)["obligations"]
            self.assertEqual(entry["status"], "open")
            path.write_text(original)
        self.resolved[TARGET]["status"] = "open"
        self.discover(router)
        self.assertEqual(router.summary()["requests"], 0)

    def test_known_effects_are_advisory_only(self):
        record, = self.plan["obligations"]
        record["effects"] = {TARGET: {"writes": ["persistent"]}}
        self.plan["obligations"] = [obligations._seal(record)]
        self.plan = obligations._seal(self.plan)
        rule, = self.discover(self.router(RULE))["obligations"]
        self.assertIsNone(rule["predicate"])
        advice, = self.discover(self.router(HYPOTHESIS, MATCH))["obligations"]
        self.assertEqual(advice["hypothesis"], HYPOTHESIS)
        self.assertIsNone(advice["predicate"])

    def test_helper_limit_and_incomplete_context(self):
        self.closures[TARGET]["helpers"] *= 13
        router = self.router(HYPOTHESIS, MATCH)
        with patch.object(router, "request", wraps=router.request) as calls:
            self.discover(router)
        packet = calls.call_args_list[0].args[1]
        self.assertTrue(packet["incomplete"])
        self.assertEqual(len(packet["helpers"]), 12)

    def test_indexed_dependencies_bind_call_edges_and_root(self):
        closure = self.closures[TARGET]
        closure.pop("sha256")
        closure["sha256"] = fingerprint(helper_closure.receipt(closure))
        index = dict(resolved=self.resolved, closures=self.closures)
        self.plan = obligations.collect(self.scan, index=index,
                                        sources={"p": (self.root / "src/lib.rs").read_text()})
        draft = self.discover(self.router(RULE, MATCH))
        self.assertEqual(draft["obligations"][0]["status"], "ready")
        router = self.router(RULE, MATCH)
        closure["helpers"][0]["called_by"] = ["different"]
        row, = self.discover(router)["obligations"]
        self.assertEqual(row["status"], "open")
        closure["helpers"][0].pop("called_by")
        self.resolved[TARGET]["line"] += 1
        self.discover(router)
        self.assertEqual(router.summary()["requests"], 0)
