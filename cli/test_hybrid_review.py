"""Recorded responses exercise proposal and review without any live provider."""
from copy import deepcopy
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError
from srbl_core.hybrid_review import propose, review
from srbl_core.routing import Router


def abi(*names, ty="u32"):
    return dict(name="cap", doc="internal ABI documentation",
                inputs=[dict(name=n, type=ty, doc="internal argument documentation") for n in names],
                outputs=[ty])


def requirement(signature, **changes):
    target = "quota::cap"
    record = dict(id="design-L3", kind="rule", source="design", entrypoints=[target],
                  description="cap: deliver whichever quantity is lower.",
                  citation="design#L3 sha256=" + "a" * 64, locked=True, status="open",
                  predicate=None, resolvable=True, abi={target: signature}, assumptions=[],
                  diagnostics=["internal compiler feedback"], effects={}, dependencies={"build": 1})
    record.update(changes)
    return dict(record, sha256=fingerprint(record))


MIN = {"operation": "min"}
DRAFT = dict(predicate=MIN, domain="all", assumptions=[])
MATCH = dict(status="matched", domain="all", assumptions=[], issues=[])


class HybridReview(unittest.TestCase):
    def setUp(self):
        self.abi = abi("requested", "limit")
        self.record = requirement(self.abi)

    def router(self, *answers):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        return Router(temp.name, provider="recorded", responses=list(answers), attempts=1)

    def test_blind_packets_and_cached_replay(self):
        router = self.router(DRAFT, MATCH)
        original = deepcopy(self.record)
        with patch.object(router, "request", wraps=router.request) as calls:
            rule = propose(self.record, self.abi, router)
            report = review(self.record, self.abi, rule, router)
        self.assertEqual(MIN, rule)
        self.assertEqual(original, self.record)
        self.assertEqual("matched", report["status"])
        self.assertEqual(fingerprint(MIN), report["predicate_sha256"])
        self.assertEqual(["propose", "review"], [call.args[0] for call in calls.call_args_list])
        author, judge = [call.args[1] for call in calls.call_args_list]
        for packet in (author, judge):
            self.assertEqual(self.record["citation"], packet["citation"])
            self.assertNotIn("internal", str(packet))
            self.assertNotIn("dependencies", packet)
            self.assertNotIn("proof", packet.keys())
            self.assertNotIn("predicate", packet.keys())
        self.assertNotIn("claim", author)
        self.assertIn("min x.val y.val", judge["claim"]["statement"])
        self.assertIn("{root} env x y", judge["claim"]["statement"])
        self.assertNotIn("example", judge["claim"]["statement"])
        self.assertTrue(judge["claim"]["model_assumptions"])
        cached = Router(router.directory)
        self.assertEqual(rule, propose(self.record, self.abi, cached))
        self.assertEqual(report, review(self.record, self.abi, rule, cached))
        changed = requirement(self.abi, citation="design#L3 sha256=" + "b" * 64)
        self.assertEqual("open", review(changed, self.abi, rule, cached)["status"])
        self.assertEqual(2, cached.summary()["requests"])

    def test_never_replaces_predicate(self):
        router = self.router(DRAFT, MATCH)
        for locked in (True, False):
            record = requirement(self.abi, locked=locked, predicate={"operation": "max"},
                                 status="ready", resolvable=False)
            with self.assertRaises(CheckError):
                propose(record, self.abi, router)
            self.assertEqual("open", review(record, self.abi, MIN, router)["status"])
        self.assertEqual(0, router.summary()["requests"])

    def test_invalid_scope_never_reaches_provider(self):
        router = self.router(DRAFT, MATCH)
        for record in (dict(self.record, description="changed"),
                       requirement(self.abi, citation=""),
                       requirement(self.abi, source="inferred"),
                       requirement(self.abi, entrypoints=[]),
                       requirement(self.abi, entrypoints=["quota::cap", "quota::floor"]),
                       requirement(abi("different", "arguments")),
                       requirement(self.abi, assumptions=["one input is zero"]),
                       requirement(self.abi, effects={"quota::cap": {"writes": ["balance"]}})):
            with self.subTest(record=record), self.assertRaises(CheckError):
                propose(record, self.abi, router)
            self.assertEqual("open", review(record, self.abi, MIN, router)["status"])
        self.assertEqual(0, router.summary()["requests"])

    def test_no_implicit_precondition_or_output_code(self):
        for draft in (dict(DRAFT, predicate={"operation": "sub"}),
                      dict(DRAFT, predicate={"operation": "expr", "formula": "add(x,y)"}),
                      dict(DRAFT, predicate={"proposition": "{root} = {root}"}),
                      dict(DRAFT, predicate=dict(MIN, description="weaker rule")),
                      dict(DRAFT, assumptions=["x <= y"]), dict(DRAFT, claimed_proof=True)):
            with self.subTest(draft=draft), self.assertRaises(CheckError):
                propose(self.record, self.abi, self.router(draft))

    def test_dissent_abstention_and_invalid_review_remain_open(self):
        for decision in (dict(MATCH, issues=["missing condition"], status="open"),
                         dict(MATCH, domain="representable"), dict(MATCH, assumptions=["x > 0"]),
                         dict(MATCH, issues=["possible disagreement"]), dict(MATCH, status="proved"),
                         dict(MATCH, predicate={"operation": "max"}), {"_error": "refused"}):
            router = self.router(decision, MATCH)
            router.limits["attempts"] = 2
            result = review(self.record, self.abi, MIN, router)
            self.assertEqual("open", result["status"])
            self.assertTrue(result["issues"])
            self.assertEqual(1, router.summary()["requests"])

    def test_exact_grammar_veto(self):
        router = self.router(MATCH)
        record = requirement(self.abi, description="cap: Return the larger input.")
        self.assertEqual("open", review(record, self.abi, MIN, router)["status"])
        self.assertEqual(0, router.summary()["requests"])

    def test_typed_statement_and_nonempty_domain(self):
        signature = abi("total", ty="u64")
        record = requirement(signature, description="cap: Keep a positive total unchanged.",
                             source="json", citation="spec#/properties/0 sha256=" + "2" * 64)
        arg = {"arg": "total"}
        typed = dict(requires=[{"gt": [arg, 0]}], ensures=[{"eq": [{"result": True}, arg]}])
        predicate = dict(typed=typed)
        router = self.router(dict(DRAFT, predicate=predicate, domain="requires"),
                             dict(MATCH, domain="requires"))
        self.assertEqual(predicate, propose(record, signature, router))
        report = review(record, signature, predicate, router)
        self.assertEqual("matched", report["status"])
        self.assertIn("Std.U64", report["claim"]["statement"])
        self.assertIn("→", report["claim"]["statement"])
        for requires in ([{"lt": [arg, 0]}], [{"gt": [{"arg": "unknown"}, 0]}]):
            invalid = {"typed": dict(typed, requires=requires)}
            result = review(record, signature, invalid, router)
            self.assertEqual("open", result["status"])
        self.assertEqual(2, router.summary()["requests"])

    def test_fee_abi_rounding_and_domain(self):
        signature = dict(abi("amount", "rate"), outputs=[{"tuple": {"value_types": ["u32", "u32"]}}])
        record = requirement(signature, description="cap: Round fees upwards at scale 100.")
        fee = dict(operation="fee-ceiling", denominator=100)
        router = self.router(dict(DRAFT, predicate=fee, domain="rate<=100"), dict(MATCH, domain="rate<=100"))
        self.assertEqual(fee, propose(record, signature, router))
        report = review(record, signature, fee, router)
        self.assertEqual("matched", report["status"])
        self.assertIn("rate.val ≤ 100", report["claim"]["statement"])
        self.assertIn("+ 99", report["claim"]["statement"])

    def test_existing_proposition_review_only(self):
        proposition = {"proposition": "∀ env a b, {root} env a b ⦃ r => r.val = min a.val b.val ⦄"}
        record = requirement(self.abi, predicate=proposition, status="ready", resolvable=False)
        router = self.router(dict(MATCH, domain="statement"))
        with self.assertRaises(CheckError):
            propose(record, self.abi, router)
        report = review(record, self.abi, proposition, router)
        self.assertEqual("matched", report["status"])
        self.assertEqual(proposition["proposition"], report["claim"]["statement"])

    def test_combined_obligation_lifecycle(self):
        from srbl_core.obligations import collect, resolve, to_spec
        scan = dict(status="completed", packages={"quota": dict(status="discovered",
                    endpoints=[dict(name="cap", abi=self.abi)])})
        spec = dict(format="srbl-spec-v1", properties=[dict(id="fixed", operation="max",
                    description="Return the larger input.", locked=True)])
        document = "cap: deliver whichever quantity is lower."
        drafts = collect(scan, spec=spec, design=document)
        fixed, open_item = drafts["obligations"]
        router = self.router(DRAFT, MATCH)
        predicate = propose(open_item, self.abi, router)
        resolved = resolve(drafts, scan, open_item["id"], predicate)
        self.assertEqual("matched", review(open_item, self.abi, predicate, router)["status"])
        self.assertEqual(fixed, resolved["obligations"][0])
        self.assertEqual(["max", "min"], [p["operation"] for p in to_spec(resolved)["properties"]])
        self.assertIsNone(open_item["predicate"])
