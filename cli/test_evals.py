"""The eval runner validates cases, materializes pinned sources and scores verdicts offline."""
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("run_evals", HERE / "evals" / "run_evals.py")
run_evals = importlib.util.module_from_spec(spec)
spec.loader.exec_module(run_evals)

ROW = dict(id="state-storage_reconciliation-1", group="advisory", operation="storage_reconciliation",
           status="refuted_under_model", disposition="refuted", entrypoints=["p::m"], diagnostics=[],
           counterexample=dict(arguments=dict(a=1, b=1, n=3), key=1, aliases=[["a", "b"]]),
           predicate=dict(observations=[dict(key="a", sign=1), dict(key="b", sign=-1)]))
OPEN = dict(id="abi:p::m", group="requirement", operation=None, status="open", disposition="predicate_missing",
            entrypoints=["p::m"], diagnostics=["no matching source pattern"])


SECURITY = {"rounding-redeem-ceil", "rounding-redeem-floor", "auth-missing-spender", "auth-spender-required",
            "owner-missing-fee-check", "owner-checked-fee", "received-nominal-credit", "received-measured-credit",
            "approval-residual", "approval-revoked"}


class Cases(unittest.TestCase):
    def test_public_cases_load_and_pin_every_row(self):
        cases = run_evals.discover("public", set())
        self.assertEqual({c["id"] for c in cases}, {"map-alias-stale-read", "map-alias-fresh-read",
                                                     "map-mutant-sign-flip", "map-mutant-dropped-write",
                                                     "sdk20-map-ledger", "sdk22-map-ledger", "sdk30-map-ledger",
                                                     *SECURITY})
        for case in cases:
            self.assertTrue(case["expect"]["exhaustive"])
            self.assertEqual(case["expect"]["exit_code"], 3)
            self.assertTrue(case["goal"]["obligations"])

    def test_security_twins_differ_and_gate_offline(self):
        cases = {c["id"]: c for c in run_evals.discover("public", set())}
        pairs = [("rounding-redeem-ceil", "rounding-redeem-floor"), ("auth-missing-spender", "auth-spender-required"),
                 ("owner-missing-fee-check", "owner-checked-fee"), ("received-nominal-credit", "received-measured-credit"),
                 ("approval-residual", "approval-revoked")]
        for bug, fixed in pairs:
            self.assertEqual(len(cases[bug]["source"]["patches"]), 1)
            self.assertNotIn("patches", cases[fixed]["source"])
            ids = [{o["select"]["id"] for o in cases[c]["expect"]["obligations"]} for c in (bug, fixed)]
            self.assertNotEqual(*ids)  # Offline evidence already tells the twins apart.
            for name, want in ((bug, ["flagged_hypothesis"]), (fixed, ["advisory_hypothesis", "predicate_missing"])):
                for arm, goal in cases[name]["arm_goal"].items():
                    self.assertEqual(goal["obligations"][0]["reason"]["disposition"], want, (name, arm))

    def test_materialize_applies_lock_and_patches(self):
        cases = {c["id"]: c for c in run_evals.discover("public", set())}
        with tempfile.TemporaryDirectory() as tmp:
            fixed = run_evals.materialize(cases["map-alias-fresh-read"], Path(tmp, "fixed"))
            stale = run_evals.materialize(cases["map-alias-stale-read"], Path(tmp, "stale"))
            source = Path(tmp, "stale/src/lib.rs").read_text()
            self.assertLess(source.index("let debited"), source.index("balances.set(credit_to"))
            self.assertIn('name = "map-ledger"', Path(tmp, "fixed/Cargo.lock").read_text())
            self.assertNotEqual(fixed["sha256"], stale["sha256"])
            self.assertEqual(fixed, run_evals.materialize(cases["map-alias-fresh-read"], Path(tmp, "again")))

    def test_rejects_runner_flags_and_reserved_env(self):
        base = json.loads((HERE / "evals/cases/map-alias-fresh-read.json").read_text())
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp, "c.json")
            for change in (dict(command=["repo", "--out", "x"]), dict(toolchain=dict(env=dict(PATH="/x"))),
                           dict(arms=["gpt"]), dict(extra=1), dict(source=dict(kind="git", commit="abc"))):
                path.write_text(json.dumps(dict(base, **change)))
                with self.assertRaises(run_evals.EvalError):
                    run_evals.load_case(path, "public")

    def test_patch_must_match_once(self):
        cases = {c["id"]: c for c in run_evals.discover("public", set())}
        case = json.loads(json.dumps(cases["map-mutant-sign-flip"], default=str))
        case.update(_file=cases["map-mutant-sign-flip"]["_file"], _suite="public")
        case["source"]["patches"][0]["old"] = "not present"
        with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(run_evals.EvalError, "exactly once"):
            run_evals.materialize(case, Path(tmp, "ws"))


class Scoring(unittest.TestCase):
    def outcome(self, *rows):
        return dict(exit_code=3, status="incomplete", rows=list(rows))

    def test_witness_reason_and_exhaustive(self):
        expect = dict(exit_code=3, status="incomplete", exhaustive=True, obligations=[
            dict(select=dict(operation="storage_reconciliation"), status="refuted_under_model",
                 witness=[dict(eq=["arguments.a", "arguments.b"]), dict(eq=["key", "arguments.a"]),
                          dict(equals=["aliases", [["a", "b"]]])],
                 predicate=[dict(equals=["observations.1.sign", -1])]),
            dict(select=dict(id_prefix="abi:"), status="open",
                 reason=dict(disposition="predicate_missing", diagnostic="source pattern"))])
        self.assertEqual(run_evals.evaluate(expect, self.outcome(ROW, OPEN))[0], [])
        failures = run_evals.evaluate(expect, self.outcome(ROW, OPEN, dict(OPEN, id="abi:q")))[0]
        self.assertEqual(len(failures), 2)  # ambiguous selector, then both rows are unexpected
        either = dict(obligations=[dict(select=dict(id_prefix="abi:"), status="open",
                                        reason=dict(disposition=["advisory_hypothesis", "predicate_missing"]))])
        self.assertEqual(run_evals.evaluate(either, self.outcome(ROW, OPEN))[0], [])
        self.assertTrue(run_evals.evaluate(either, self.outcome(ROW, dict(OPEN, disposition="proof_open")))[0])
        by_endpoint = dict(obligations=[dict(select=dict(entrypoint="p::m", operation="storage_reconciliation"),
                                             status="refuted_under_model")])
        self.assertEqual(run_evals.evaluate(by_endpoint, self.outcome(ROW, OPEN))[0], [])
        self.assertTrue(run_evals.evaluate(by_endpoint, self.outcome(dict(ROW, entrypoints=["p::n"]), OPEN))[0])
        self.assertEqual(run_evals.evaluate(expect, self.outcome(ROW, OPEN, dict(OPEN, id="abi:q")),
                                            exhaustive_default=False)[0][0][:2], '{"')
        broken = dict(ROW, counterexample=dict(ROW["counterexample"], arguments=dict(a=1, b=2, n=3)))
        failures = run_evals.evaluate(expect, self.outcome(broken, OPEN))[0]
        self.assertTrue(any("witness constraint failed" in f for f in failures))
        checked = dict(ROW, status="checked_under_model")
        del checked["counterexample"]
        failures = run_evals.evaluate(expect, dict(self.outcome(checked, OPEN), exit_code=0))[0]
        self.assertIn("exit code 0, expected 3", failures)
        self.assertTrue(any("witness missing" in f for f in failures))

    def test_sdk_disposition_must_reach_every_affected_row(self):
        note = "SDK 20.5.0 semantics not modeled; claims use SDK 30.0.0 / host 30.0.1 models"
        packages = {"p": dict(sdk=["20.5.0"], host=["20.3.0"], semantics="substituted", toolchain="1.86.0",
                              assumption=note)}
        tagged = dict(ROW, sdk_semantics=[dict(package="p", sdk=["20.5.0"], semantics="substituted")],
                      sdk_assumptions=[note])
        expect = dict(sdk={"p": dict(sdk=["20.5.0"], semantics="substituted", toolchain="1.86.0")})
        outcome = dict(self.outcome(tagged), sdk=packages)
        self.assertEqual(run_evals.evaluate(expect, outcome)[0], [])
        bare = dict(self.outcome(ROW), sdk=packages)
        failures = run_evals.evaluate(expect, bare)[0]
        self.assertTrue(any("lacks the substituted disposition" in f for f in failures))
        self.assertTrue(any("lacks the SDK assumption" in f for f in failures))
        wrong = dict(sdk={"p": dict(sdk=["20.5.0"], semantics="modeled")})
        self.assertTrue(run_evals.evaluate(wrong, outcome)[0])
        self.assertTrue(run_evals.evaluate(expect, dict(outcome, sdk={}))[0])
        with self.assertRaises(run_evals.EvalError):
            run_evals.check_expect("x", dict(sdk={"p": dict(semantics="assumed")}))

    def test_recorded_refutation_row_selectors_and_aliases(self):
        # Shape recorded from a refuted helper-backed draft: entrypoints is a list, status is
        # scoped and the disposition is the short form.
        row = dict(id="state-storage_reconciliation-0", group="advisory", operation="storage_reconciliation",
                   status="refuted_under_model", disposition="refuted", entrypoints=["p::move"], diagnostics=[],
                   counterexample=dict(aliases=[["a", "b"]], arguments=dict(a=1, b=1, n=3), key=1,
                                       opaque=["m"], post=[90, 1007], pre={"1": [101, 1007]}))
        witness = [dict(eq=["arguments.a", "arguments.b"]), dict(equals=["aliases", [["a", "b"]]])]
        for select in (dict(entrypoint="p::move", operation="storage_reconciliation"),
                       dict(entrypoints=["p::move"], operation="storage_reconciliation"),
                       dict(entrypoint="p::move", disposition="refuted"),
                       dict(entrypoint="p::move", status="refuted")):
            for status in ("refuted_under_model", "refuted"):
                with self.subTest(select=select, status=status):
                    goal = dict(obligations=[dict(select=select, status=status, witness=witness)])
                    self.assertEqual(run_evals.evaluate(goal, self.outcome(row, OPEN))[0], [])
        missed = dict(obligations=[dict(select=dict(entrypoint="p::other"), status="refuted")])
        self.assertIn("matched 0 rows", run_evals.evaluate(missed, self.outcome(row))[0][0])
        checked = dict(obligations=[dict(select=dict(entrypoint="p::move"), status="checked")])
        self.assertIn("expected checked", run_evals.evaluate(checked, self.outcome(row))[0][0])
        with self.assertRaises(run_evals.EvalError):
            run_evals.check_expect("c", dict(obligations=[dict(select=dict(endpoint="p::move"), status="refuted")]))

    def test_arm_overrides_merge_by_selector(self):
        case = dict(expect=dict(exit_code=3, obligations=[dict(select=dict(id="a"), status="open"),
                                                          dict(select=dict(id="b"), status="open")]),
                    arm_expect=dict(codex=dict(exit_code=0, obligations=[dict(select=dict(id="b"), status="proved"),
                                                                       dict(select=dict(id="c"), status="open")])))
        merged = run_evals.arm_expectation(case, "codex")
        self.assertEqual(merged["exit_code"], 0)
        self.assertEqual([(w["select"]["id"], w["status"]) for w in merged["obligations"]],
                         [("a", "open"), ("b", "proved"), ("c", "open")])
        self.assertEqual(run_evals.arm_expectation(case, "offline"), case["expect"])
        self.assertEqual(len(case["expect"]["obligations"]), 2)

    def test_normalizer_and_reports_are_deterministic(self):
        norm = run_evals.Normalizer({Path("/w/x"): "<work>", "/w": "<out>"})
        self.assertEqual(norm({"/w/x/a": ["/w/b"]}), {"<work>/a": ["<out>/b"]})
        receipt = dict(case="c", arm="offline", exit_code=3, status="incomplete", rows=[ROW],
                       expect=dict(passed=True, failures=[]), goal=dict(met=False, failures=["no"]),
                       provider=dict(requests=0, estimated_usd=0, events=[]))
        live = dict(receipt, arm="codex", rows=[dict(ROW, status="checked_under_model")], goal=dict(met=True, failures=[]),
                    provider=dict(requests=2, estimated_usd=None, events=[dict(tokens=dict(input_tokens=5))]))
        env = dict(wheel_sha256="0" * 64, source=dict(commit="1" * 40, dirty=False))
        summary = run_evals.summarize([receipt, live], env)
        self.assertEqual(summary["provider_delta"]["codex/c"]["goal_arm"], True)
        self.assertEqual(summary["cases"][1]["tokens"], 5)
        self.assertEqual(run_evals.canonical(summary), run_evals.canonical(run_evals.summarize([receipt, live], env)))
        xml = run_evals.junit([receipt, live])
        self.assertIn('tests="4" failures="0" skipped="1"', xml)
        self.assertNotIn("time=", xml)
        self.assertIn("unmet 1", run_evals.markdown(summary))


class Privacy(unittest.TestCase):
    def test_private_cases_and_results_stay_outside_repository(self):
        self.assertTrue(run_evals.inside_repo(HERE / "evals"))
        with patch.dict(os.environ, SRBL_PRIVATE_EVALS=str(HERE / "evals")):
            with self.assertRaisesRegex(run_evals.EvalError, "outside the repository"):
                run_evals.discover("private", set())
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, SRBL_PRIVATE_EVALS=tmp):
            Path(tmp, "cases").mkdir()
            case = json.loads((HERE / "evals/cases/map-alias-fresh-read.json").read_text())
            case["id"] = "private-one"
            Path(tmp, "cases/one.json").write_text(json.dumps(case))
            Path(tmp, "cases/two").mkdir()
            Path(tmp, "cases/two/case.json").write_text(json.dumps(dict(case, id="private-two")))
            self.assertEqual([c["id"] for c in run_evals.discover("private", set())], ["private-one", "private-two"])
            Path(tmp, "cases/two/case.json").unlink()
            loaded, = run_evals.discover("private", set())
            with self.assertRaisesRegex(run_evals.EvalError, "outside its suite"):
                run_evals.materialize(loaded, Path(tmp, "ws"))  # repository fixtures are not private sources
            with self.assertRaisesRegex(run_evals.EvalError, "outside the repository"):
                run_evals.main(["--suite", "private", "--out", str(HERE / "evals" / "results-x")])
        self.assertIn("/cli/evals/results/", (HERE.parent / ".gitignore").read_text().splitlines())


if __name__ == "__main__":
    unittest.main()
