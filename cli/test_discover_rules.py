"""Recorded discovery is distinct from intent review and remains provider-free."""
from copy import deepcopy
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from srbl_core.discover_rules import discover
from srbl_core.execution import CheckError
from srbl_core.obligations import collect, to_spec
from srbl_core.routing import Router
from srbl_core.spec_input import compile_spec


def inventory(*names):
    args = [dict(name=name, type="u32", doc="private argument") for name in ("x", "y")]
    endpoints = [dict(name=name, abi=dict(name=name, inputs=args, outputs=["u32"], doc="private method"))
                 for name in names]
    return dict(status="completed", packages={"p": dict(status="discovered", endpoints=endpoints)})


SCAN = inventory("cap")
METHOD = "pub fn cap(env: Env, x: u32, y: u32) -> u32 { match x < y { true => x, false => y } }"
SOURCES = {"p": "// private comment\n" + METHOD + "\nfn unrelated_private() {}"}
ANSWER = dict(predicate={"operation": "min"}, domain="all", assumptions=[])


class Discovery(unittest.TestCase):
    def router(self, *answers, attempts=1):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        return Router(temp.name, provider="recorded", responses=list(answers), attempts=attempts)

    def test_scoped_packet_and_offline_replay(self):
        plan = collect(SCAN, sources=SOURCES)
        before = deepcopy(plan)
        router = self.router(ANSWER)
        with patch.object(router, "request", wraps=router.request) as request:
            drafts = discover(plan, SCAN, SOURCES, router)
        stage, packet = request.call_args.args
        self.assertEqual(stage, "discover")
        self.assertIn("pub fn cap", packet["rust"])
        self.assertNotIn("private", str(packet))
        self.assertEqual(plan, before)
        original, = plan["obligations"]
        record, = drafts["obligations"]
        self.assertEqual(record["id"], original["id"])
        self.assertEqual(record["citation"], packet["citation"])
        self.assertEqual(record["source"], "inferred")
        self.assertEqual(record["intent"], "inferred")
        self.assertEqual(record["proof"], "open")
        self.assertEqual(record["correspondence"], "open")
        self.assertFalse(record["locked"])
        self.assertEqual(record["resolution"]["citation"], original["citation"])
        self.assertEqual(record["resolution"]["previous_sha256"], original["sha256"])
        self.assertEqual(record["predicate"], ANSWER["predicate"])
        rules, _ = compile_spec(to_spec(drafts), SCAN)
        self.assertEqual(rules["p", "cap"][0]["operation"], "min")
        self.assertEqual(drafts, discover(plan, SCAN, SOURCES, Router(router.directory)))
        self.assertEqual(drafts, discover(drafts, SCAN, SOURCES, router))
        self.assertEqual(router.summary()["requests"], 1)

    def test_typed(self):
        predicate = {"typed": {"ensures": [{"le": [{"result": True}, {"arg": "x"}]}]}}
        router = self.router(dict(ANSWER, predicate=predicate))
        drafts = discover(collect(SCAN, sources=SOURCES), SCAN, SOURCES, router)
        choices, _ = compile_spec(to_spec(drafts), SCAN)
        self.assertIn("{root}", choices["p", "cap"][0]["proposition"])

    def test_refusal_and_invalid_output(self):
        plan = collect(SCAN, sources=SOURCES)
        for candidate in ({"_error": "refused"}, {"_error": "timeout"}, dict(ANSWER, domain="representable"),
                          dict(ANSWER, assumptions=["x < y"]), dict(ANSWER, intent="matched"),
                          dict(ANSWER, predicate={"proposition": "{root} = {root}"}),
                          dict(ANSWER, predicate={"typed": {"ensures": [{"eq": [1, 1]}]}})):
            with self.subTest(candidate=candidate):
                router = self.router(candidate)
                drafts = discover(plan, SCAN, SOURCES, router)
                row, = drafts["obligations"]
                self.assertEqual(row["status"], "open")
                self.assertIsNone(row["predicate"])
                self.assertTrue(any("source discovery" in d for d in drafts["diagnostics"]))
                self.assertEqual(drafts, discover(plan, SCAN, SOURCES, Router(router.directory)))

    def test_no_independent_requirement_replacement(self):
        router = self.router(ANSWER)
        spec = dict(format="srbl-spec-v1", infer=True, properties=[
            dict(id="policy", description="Return the larger input.", operation="max")])
        for plan in (collect(SCAN, spec, sources=SOURCES),
                     collect(SCAN, design="cap: do something", sources=SOURCES),
                     collect(SCAN, design="unspecified", sources=SOURCES)):
            self.assertEqual(plan, discover(plan, SCAN, SOURCES, router))
        self.assertEqual(router.summary()["requests"], 0)

    def test_disable_inference(self):
        scan = inventory("cap", "other")
        spec = dict(format="srbl-spec-v1", infer=False, properties=[
            dict(id="policy", description="Return the larger input.", entrypoints=["other"])])
        plan = collect(scan, spec, sources=SOURCES)
        router = self.router(ANSWER)
        self.assertEqual(plan, discover(plan, scan, SOURCES, router))
        self.assertEqual(router.summary()["requests"], 0)

    def test_missing_ambiguous_stale_or_tampered(self):
        router = self.router(ANSWER)
        for source in ("", METHOD * 2, "pub fn cap() { let x = \"private\"; }"):
            src = {"p": source}
            row, = discover(collect(SCAN, sources=src), SCAN, src, router)["obligations"]
            self.assertEqual(row["status"], "open")
        plan = collect(SCAN, sources=SOURCES)
        changed = {"p": METHOD}
        row, = discover(plan, SCAN, changed, router)["obligations"]
        self.assertEqual(row["status"], "open")
        plan["obligations"][0]["locked"] = True
        with self.assertRaises(CheckError):
            discover(plan, SCAN, SOURCES, router)
        self.assertEqual(router.summary()["requests"], 0)

    def test_continue_after_error(self):
        scan = inventory("cap", "limit")
        sources = {"p": METHOD + METHOD.replace("cap", "limit")}
        plan = collect(scan, sources=sources)
        router = self.router({"_error": "refused"}, ANSWER)
        drafts = discover(plan, scan, sources, router)
        self.assertEqual([r["status"] for r in drafts["obligations"]], ["open", "ready"])
        self.assertEqual(router.summary()["requests"], 2)

    def test_redraft_remains_inference(self):
        plan = collect(SCAN, sources=SOURCES)
        router = self.router(dict(ANSWER, domain="representable"), ANSWER, attempts=2)
        with patch.object(router, "_response", wraps=router._response) as calls:
            result = discover(plan, SCAN, SOURCES, router)
        first, retry = [c.args[0]["packet"] for c in calls.call_args_list]
        self.assertEqual(retry["rejection"]["code"], "domain")
        self.assertEqual(first, {k: v for k, v in retry.items() if k != "rejection"})
        row, = result["obligations"]
        self.assertEqual(row["intent"], "inferred")
        self.assertEqual(row["proof"], "open")
        self.assertEqual(result, discover(plan, SCAN, SOURCES, Router(router.directory)))
