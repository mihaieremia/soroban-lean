"""The eval runner validates cases, materializes pinned sources and scores verdicts offline."""
import importlib.util
from contextlib import redirect_stderr
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parents[1]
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
MATH_TWINS = {"math-trunc-cast-buggy", "math-trunc-cast-fixed", "math-div-before-mul-buggy", "math-div-before-mul-fixed"}
ARG_TWINS = {"arg-unbounded-fee-buggy", "arg-unbounded-fee-fixed", "arg-zero-neg-amount-buggy",
             "arg-zero-neg-amount-fixed", "arg-aliased-addr-buggy", "arg-aliased-addr-fixed"}
CROSS_TWINS = {"cross-call-unchecked-try-buggy", "cross-call-unchecked-try-fixed",
               "cross-call-unvalidated-callee-buggy", "cross-call-unvalidated-callee-fixed"}


class Cases(unittest.TestCase):
    def test_public_cases_load_and_pin_every_row(self):
        cases = run_evals.discover("public", set())
        shapes = ("stale-read", "fresh-read", "sign-flip", "dropped-write")
        self.assertEqual({c["id"] for c in cases},
                         {"map-alias-stale-read", "map-alias-fresh-read", "map-mutant-sign-flip",
                          "map-mutant-dropped-write", "sdk20-map-ledger", "sdk22-map-ledger", "sdk30-map-ledger",
                          "self-custody-deposit", "keyed-cash-bridge",
                          *SECURITY, *MATH_TWINS, *ARG_TWINS, *CROSS_TWINS} | {"map-intent-" + s for s in shapes})
        for case in cases:
            if case["id"] == "keyed-cash-bridge":
                continue
            self.assertTrue(case["goal"]["obligations"])
            if not case["id"].startswith(("math-", "arg-", "cross-")):
                self.assertTrue(case["expect"]["exhaustive"])
            declared = case["id"].startswith("map-intent-")
            self.assertEqual("_spec" in case, declared)
            if case["id"].startswith("map-"):
                expected = (0 if case["id"].endswith("fresh-read") else 1) if declared else 3
                self.assertEqual(case["expect"]["exit_code"], expected)

    def test_security_twins_differ_and_gate_offline(self):
        cases = {c["id"]: c for c in run_evals.discover("public", set())}
        pairs = [("rounding-redeem-ceil", "rounding-redeem-floor"), ("auth-missing-spender", "auth-spender-required"),
                 ("owner-missing-fee-check", "owner-checked-fee"), ("received-nominal-credit", "received-measured-credit"),
                 ("approval-residual", "approval-revoked")]
        new_pairs = [("math-trunc-cast-buggy", "math-trunc-cast-fixed"),
                     ("math-div-before-mul-buggy", "math-div-before-mul-fixed"),
                     ("arg-unbounded-fee-buggy", "arg-unbounded-fee-fixed"),
                     ("arg-zero-neg-amount-buggy", "arg-zero-neg-amount-fixed"),
                     ("arg-aliased-addr-buggy", "arg-aliased-addr-fixed"),
                     ("cross-call-unchecked-try-buggy", "cross-call-unchecked-try-fixed"),
                     ("cross-call-unvalidated-callee-buggy", "cross-call-unvalidated-callee-fixed")]
        for bug, fixed in pairs:
            self.assertEqual(len(cases[bug]["source"]["patches"]), 1)
            self.assertNotIn("patches", cases[fixed]["source"])
            ids = [{o["select"]["id"] for o in cases[c]["expect"]["obligations"]} for c in (bug, fixed)]
            self.assertNotEqual(*ids)  # Offline evidence already tells the twins apart.
            for name, want in ((bug, ["flagged_hypothesis"]), (fixed, ["advisory_hypothesis", "predicate_missing"])):
                for arm, goal in cases[name]["arm_goal"].items():
                    self.assertEqual(goal["obligations"][0]["reason"]["disposition"], want, (name, arm))
        for bug, fixed in new_pairs:
            self.assertEqual(len(cases[bug]["source"]["patches"]), 1)
            self.assertNotIn("patches", cases[fixed]["source"])
            for name, want in ((bug, ["flagged_hypothesis"]), (fixed, ["advisory_hypothesis", "predicate_missing"])):
                for arm, goal in cases[name]["arm_goal"].items():
                    self.assertEqual(goal["obligations"][0]["reason"]["disposition"], want, (name, arm))

    def test_receipt_rows_explain_the_catch(self):
        source = dict(id="d", predicate=dict(operation="storage_reconciliation",
                                             observations=[dict(key="a", amount="x", sign=1)]),
                      source="inferred", intent="inferred", correspondence="open", model_report="m/report.json",
                      receipt="ab" * 32, reachability="replayed", assumptions=["One call."],
                      counterexample=dict(arguments=dict(a=1, x=3), aliases=[["a", "b"]], key=1, pre={"1": 5}, post=4),
                      witness_substitution=dict(source="replay_setup", arguments=["x"], tracked=True),
                      witness_replay=dict(status="confirmed", reachability="replayed", command=["cargo"],
                                          observed=dict(post_state="4", return_value="3"),
                                          setup=dict(stage="replay_setup", status="drafted", provider="codex",
                                                     response_sha256="cd" * 32, reason="ignored")))
        record = dict(id="d", status="refuted_under_model", entrypoints=["p::m"], diagnostics=[])
        row, = run_evals.rows_from(dict(repository=dict(inferences=[source])), dict(advisory=[record]))
        self.assertEqual(row["witness_replay"]["setup"], dict(stage="replay_setup", status="drafted",
                                                             provider="codex", response_sha256="cd" * 32))
        self.assertNotIn("command", row["witness_replay"])
        self.assertEqual(row["assumptions"], ["One call."])
        unavailable = dict(source, witness_replay=dict(status="unavailable", reason="/tmp/x build failed"))
        row2, = run_evals.rows_from(dict(repository=dict(inferences=[unavailable])), dict(advisory=[record]))
        self.assertNotIn("reason", row2["witness_replay"])  # Scratch paths never enter receipts.
        text = run_evals.catch_markdown([dict(case="c", arm="codex", goal=dict(met=True), rows=[row],
                                              provider=dict(provider="codex", requests=2))])
        for needle in ("reachability **replayed**", "srbl inference", "Native replay: **confirmed**",
                       "setup drafted by codex", "Host correspondence: **open**", "Assumption: One call.",
                       "rechecked in the model and in Lean"):
            self.assertIn(needle, text)
        refined = dict(source, witness_replay=dict(
            source["witness_replay"], refined=True,
            setup=dict(source["witness_replay"]["setup"], refined=True),
            refinement=dict(first_response_sha256="11" * 32, failure="call aborted: x",
                            revised_response_sha256="cd" * 32, revised_status="drafted")))
        row3, = run_evals.rows_from(dict(repository=dict(inferences=[refined])), dict(advisory=[record]))
        self.assertTrue(row3["witness_replay"]["refined"])
        self.assertEqual(row3["witness_replay"]["refinement"]["failure"], "call aborted: x")
        refined_text = run_evals.catch_markdown([dict(case="c", arm="codex", goal=dict(met=True), rows=[row3])])
        self.assertIn("Setup refinement: first response `1111111111111111` failed (`call aborted: x`), "
                      "revised setup drafted response `cdcdcdcdcdcdcdcd`.", refined_text)
        for st in ("refuted_confirmed", "refuted_unchecked_try", "refuted_untrusted_callee"):
            self.assertTrue(run_evals._caught({"status": st}))

    def test_journal_arm_replays_offline(self):
        from argparse import Namespace
        flags = run_evals.arm_flags("journal", Namespace(), Path("/w/root"))
        self.assertEqual(flags, ["--mode", "offline", "--provider", "offline", "--replay-journal", "/w/journal.json"])

    def test_primed_bridge_matches_the_custody_library(self):
        from srbl_core import draft_bridge, map_drafts
        oleans = {".lake/build/lib/lean/" + m.replace(".", "/") + ".olean" for m in run_evals.BRIDGE_MODULES}
        self.assertEqual(oleans, {
            map_drafts.CUSTODY_OLEAN,
            draft_bridge.BRIDGE_OLEAN,
            ".lake/build/lib/lean/SorobanLeanAeneas/FixedPointMathSpecs.olean",
            ".lake/build/lib/lean/SorobanLeanAeneas/CrossContract.olean",
        })
        with tempfile.TemporaryDirectory() as tmp:
            library = Path(tmp)
            run_evals.prime_bridge(library, None)  # no bridge directory: nothing to build
            (library / "aeneas-bridge").mkdir()
            (library / ".primed-bridge").write_text("done\n")
            with patch.object(run_evals.subprocess, "run", side_effect=AssertionError("rebuilt")):
                run_evals.prime_bridge(library, None)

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

    def test_only_selected_cases_are_validated(self):
        base = json.loads((HERE / "evals/cases/map-alias-fresh-read.json").read_text())
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, SRBL_PRIVATE_EVALS=tmp):
            Path(tmp, "cases").mkdir()
            Path(tmp, "cases/good.json").write_text(json.dumps(dict(base, id="good", tags=["t:a"])))
            Path(tmp, "cases/bad.json").write_text(json.dumps(dict(base, id="bad", expect=dict(future_key=1))))
            Path(tmp, "cases/broken.json").write_text("{not json")
            err = io.StringIO()
            with redirect_stderr(err):
                self.assertEqual([c["id"] for c in run_evals.discover("private", {"good"})], ["good"])
                self.assertEqual([c["id"] for c in run_evals.discover("private", set(), tags={"t:a"})], ["good"])
                self.assertEqual(run_evals.discover("private", set(), tags={"t:none"}), [])
            warning = err.getvalue()
            self.assertIn("bad: bad: invalid expectation block", warning)
            self.assertIn("broken.json", warning)
            self.assertEqual(warning.count("\n"), 3)  # One line per discovery.
            with self.assertRaises(run_evals.EvalError):
                run_evals.discover("private", {"bad"})
            with self.assertRaises(run_evals.EvalError):
                run_evals.discover("private", set())  # The default selection includes the bad case.

    def test_rejects_runner_flags_and_reserved_env(self):
        base = json.loads((HERE / "evals/cases/map-alias-fresh-read.json").read_text())
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp, "c.json")
            for change in (dict(command=["repo", "--out", "x"]), dict(command=["repo", "--spec", "x"]),
                           dict(spec="../../../../etc/hostname"), dict(spec="missing.json"), dict(toolchain=dict(env=dict(PATH="/x"))),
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

    def test_prime_library_allow_dirty_copies_working_tree(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp) / "cache"
            real_run = subprocess.run
            calls = []

            def fake_run(cmd, **kwargs):
                if cmd and cmd[0] == "lake":
                    calls.append(cmd)
                    return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
                return real_run(cmd, **kwargs)

            with patch.object(run_evals.subprocess, "run", side_effect=fake_run), \
                 patch.object(run_evals, "prime_bridge") as mock_bridge:
                target, info = run_evals.prime_library(cache, None, allow_dirty=True)
            self.assertTrue((target / ".primed").is_file())
            self.assertTrue((target / "examples/fee-split/lean/lake-manifest.json").is_file())
            self.assertTrue((target / "SorobanLean/SDK/CrossContract.lean").is_file())
            self.assertTrue((target / "aeneas-bridge/SorobanLeanAeneas/CrossContract.lean").is_file())
            self.assertTrue(info["primed_from_commit"].endswith("-dirty") or info["lean_tree_sha256"])
            self.assertIn(["lake", "build"], calls)
            mock_bridge.assert_called_once_with(target, None)
            # Transient tmp*.lean files are excluded by _lean_working_files to avoid TOCTOU races.
            with patch.object(run_evals, "git", return_value="aeneas-bridge/tmpABC123.lean\0SorobanLean.lean\0"):
                self.assertEqual(run_evals._lean_working_files(), ["SorobanLean.lean"])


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
        replayed = dict(obligations=[dict(select=dict(entrypoint="p::move", reachability="replayed"), status="refuted")])
        self.assertIn("matched 0 rows", run_evals.evaluate(replayed, self.outcome(row))[0][0])
        self.assertEqual(run_evals.evaluate(replayed, self.outcome(dict(row, reachability="replayed")))[0], [])
        unchecked = dict(obligations=[dict(select=dict(entrypoint="p::move", unchecked=True), status="open")])
        self.assertEqual(run_evals.evaluate(unchecked, self.outcome(dict(row, status="open", unchecked=True)))[0], [])
        missed = dict(obligations=[dict(select=dict(entrypoint="p::other"), status="refuted")])
        self.assertIn("matched 0 rows", run_evals.evaluate(missed, self.outcome(row))[0][0])
        checked = dict(obligations=[dict(select=dict(entrypoint="p::move"), status="checked")])
        self.assertIn("expected checked", run_evals.evaluate(checked, self.outcome(row))[0][0])
        with self.assertRaises(run_evals.EvalError):
            run_evals.check_expect("c", dict(obligations=[dict(select=dict(endpoint="p::move"), status="refuted")]))

    def test_count_package_and_translation_bounds(self):
        settled = dict(ROW, id="r1", entrypoints=["pool::borrow"], status="checked_under_model")
        open_row = dict(ROW, id="r2", entrypoints=["pool::repay"], status="open", counterexample=None)
        other = dict(ROW, id="r3", entrypoints=["other::x"], status="refuted_under_model")
        outcome = dict(self.outcome(settled, open_row, other), translation={"translated": 9, "adapter_required": 21})
        goal = dict(obligations=[dict(select=dict(group="advisory", package="pool"), status="settled", count=dict(min=1))],
                    translation={"translated": {"min": 9}})
        self.assertEqual(run_evals.evaluate(goal, outcome)[0], [])
        goal["obligations"][0]["count"]["min"] = 2
        goal["translation"]["translated"]["min"] = 10
        failures = run_evals.evaluate(goal, outcome)[0]
        self.assertIn("translation translated: 9, expected {'min': 10}", failures)
        self.assertTrue(any("1 of 2 rows settled, expected at least 2" in f for f in failures))
        for bad in (dict(translation={"translated": {"least": 1}}),
                    dict(obligations=[dict(select=dict(package="p"), status="settled", count=dict(min=0))])):
            with self.assertRaises(run_evals.EvalError):
                run_evals.check_expect("c", bad)

    def test_count_enforces_witness_and_predicate_constraints(self):
        bad_witness = dict(ROW, id="r1", entrypoints=["p::move"], status="refuted_under_model",
                           counterexample=dict(arguments=dict(a="addr0", b="addr1")))
        good_witness = dict(ROW, id="r2", entrypoints=["p::move"], status="refuted_under_model",
                            counterexample=dict(arguments=dict(a="addr0", b="addr0")))
        witness = [dict(eq=["arguments.a", "arguments.b"])]
        goal = dict(obligations=[dict(select=dict(entrypoint="p::move"), status="refuted",
                                      count=dict(min=1), witness=witness)])
        failures = run_evals.evaluate(goal, self.outcome(bad_witness))[0]
        self.assertTrue(any("0 of 1 rows refuted, expected at least 1" in f for f in failures))
        self.assertEqual(run_evals.evaluate(goal, self.outcome(bad_witness, good_witness))[0], [])

    def test_acceptance_steps(self):
        definition = run_evals.load_acceptance(HERE / "evals/acceptance.json")
        self.assertEqual([s["id"] for s in definition["steps"]],
                         ["real-contract-catch", "lending-accounting", "security-skills", "translation-coverage",
                          "sdk-versions", "argument-validation", "cross-contract-verification"])
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, SRBL_PRIVATE_EVALS=tmp):
            tagged = {c["id"] for c in run_evals.acceptance_cases(definition)}
        self.assertEqual(tagged, {"map-alias-fresh-read", "blend-v2-translation", "rs-lending-pool-translation",
                                  *SECURITY, *MATH_TWINS, *ARG_TWINS, *CROSS_TWINS,
                                  "sdk20-map-ledger", "sdk22-map-ledger", "sdk30-map-ledger"})
        self.assertNotIn("blend-v2-translation", {c["id"] for c in run_evals.discover("public", set())})
        self.assertEqual([c["id"] for c in run_evals.discover("public", {"blend-v2-translation"})],
                         ["blend-v2-translation"])

        def receipt(case, suite, tags, passed=True, met=True, translation=None, arm="offline"):
            return dict(case=case, suite=suite, arm=arm, tags=tags, expect=dict(passed=passed, failures=[]),
                        goal=dict(met=met, failures=[]), translation=translation or {})
        security = [receipt(name, "public", ["acceptance:security-skills", "acceptance:translation-coverage",
                                             "corpus:synthetic"], met=False,
                            translation=dict(translated_natively=1, codec_conditional=0, adapter_required=0))
                    for name in sorted(SECURITY)]
        arg_cases = [receipt(name, "public", ["acceptance:argument-validation"], met=True)
                     for name in sorted(ARG_TWINS)[:4]]
        cross_cases = [receipt(name, "public", ["acceptance:cross-contract"], met=True)
                       for name in sorted(CROSS_TWINS)]
        receipts = [receipt("p1", "private", ["acceptance:real-contract-catch", "acceptance:translation-coverage",
                                              "corpus:private"],
                            translation=dict(translated_natively=7, codec_conditional=2, adapter_required=21)),
                    receipt("p1", "private", ["acceptance:real-contract-catch"], arm="journal"),
                    receipt("p2", "private", ["acceptance:lending-cash-drafts"]), *security, *arg_cases, *cross_cases,
                    *(receipt(f"{corpus}-case", "public", ["acceptance:translation-coverage", f"corpus:{corpus}"],
                              translation=dict(translated_natively=44, codec_conditional=0, adapter_required=0))
                      for corpus in ("blend", "rs-lending"))]
        public_sdk = [receipt(f"sdk{n}-map-ledger", "public", ["acceptance:sdk-versions"]) for n in (20, 22, 30)]
        private_sdk = [receipt(f"sdk-{n}-strict", "private", ["acceptance:sdk-versions"]) for n in ("a", "b", "c")]
        receipts += public_sdk + private_sdk
        repeats = {("journal", "p1"): ["same", "same"]}
        report = run_evals.acceptance_report(definition, receipts, repeats)
        actual = {s["id"]: (s["actual"], s["as_expected"]) for s in report["steps"]}
        self.assertEqual(actual, {"real-contract-catch": ("met", True), "lending-accounting": ("met", True),
                                  "security-skills": ("met", True), "translation-coverage": ("met", True),
                                  "sdk-versions": ("met", True), "argument-validation": ("met", True),
                                  "cross-contract-verification": ("met", True)})
        self.assertEqual((report["met"], report["exit_code"]), (7, 0))
        partial = run_evals.acceptance_report(definition, [r for r in receipts if r not in private_sdk], repeats)
        step = next(s for s in partial["steps"] if s["id"] == "sdk-versions")
        self.assertEqual((step["actual"], step["as_expected"], partial["exit_code"]), ("unmet", False, 1))
        self.assertIn("3 tagged cases, need 6", step["reasons"])
        table = next(s for s in report["steps"] if s["id"] == "translation-coverage")["translation"]
        self.assertEqual(table["private"], dict(endpoints=30, translated_natively=7, codec_conditional=2,
                                                adapter_required=21, other={}, evidence=["offline/p1/receipt.json"]))
        self.assertEqual(table["synthetic"]["translated_natively"], len(SECURITY))
        text = run_evals.acceptance_markdown(report)
        self.assertIn("Production host correspondence", text)
        self.assertIn("| private | 30 | 7 | 2 | 21 | - | offline/p1/receipt.json |", text)
        security[0]["expect"]["passed"] = False
        receipts[0]["goal"]["met"] = False
        receipts[0]["tags"].remove("corpus:private")
        receipts[1]["goal"]["met"] = False
        report = run_evals.acceptance_report(definition, receipts, repeats)
        reasons = {s["id"]: s["reasons"] for s in report["steps"]}
        self.assertTrue(any("expectations failed" in r for r in reasons["security-skills"]))
        self.assertIn("corpus private: no fresh run", reasons["translation-coverage"])
        self.assertEqual(report["exit_code"], 1)
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp, "a.json")
            for step in (dict(definition["steps"][0], expected="maybe"), dict(definition["steps"][0], require="all")):
                bad.write_text(json.dumps(dict(definition, steps=[step])))
                with self.assertRaises(run_evals.EvalError):
                    run_evals.load_acceptance(bad)

    def test_acceptance_arms_and_repeats(self):
        definition = dict(format=run_evals.ACCEPTANCE_FORMAT, steps=[
            dict(id="s1", title="1", tag="t:1", suites=["private"], expected="met", arms=["journal"], repeat=2),
            dict(id="s2", title="2", tag="t:2", suites=["private"], expected="met")])
        case = dict(id="c", _suite="private", tags=["t:1", "t:2"], arms=["offline", "codex"])
        jobs = [(a, r) for _, a, r in run_evals.acceptance_jobs(definition, [case])]
        self.assertEqual(jobs, [("offline", 1), ("journal", 1), ("journal", 2)])

        def receipt(arm):
            return dict(case="c", suite="private", arm=arm, tags=case["tags"], expect=dict(passed=True, failures=[]),
                        goal=dict(met=True, failures=[]))
        receipts = [receipt("offline"), receipt("journal")]
        same = {("journal", "c"): ["x", "x"]}
        report = run_evals.acceptance_report(definition, receipts, same)
        self.assertEqual([(s["actual"], s["cases"]) for s in report["steps"]], [("met", 1), ("met", 1)])
        for repeats, reason in (({("journal", "c"): ["x", "y"]}, "receipts differ across repetitions"),
                                ({("journal", "c"): ["x"]}, "1 of 2 repetitions")):
            step = run_evals.acceptance_report(definition, receipts, repeats)["steps"][0]
            self.assertEqual(step["actual"], "unmet")
            self.assertTrue(any(reason in r for r in step["reasons"]), step["reasons"])

    def test_translation_categories(self):
        index = {"a": dict(translation="translated"), "b": dict(translation="adapter_required"),
                 "c": dict(translation="translated", codec_translation=dict(status="conditional")),
                 "d": dict(translation="adapter_required", boundary_translation=dict(status="conditional")),
                 "e": dict(translation="failed")}
        self.assertEqual(run_evals.translation_counts(index),
                         dict(translated_natively=1, codec_conditional=2, adapter_required=1, failed=1))
        self.assertEqual(run_evals.translation_counts({}),
                         dict(translated_natively=0, codec_conditional=0, adapter_required=0))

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


    def test_rows_from_arg_validation_and_cross_contract_and_exhaustive_compat(self):
        repo = dict(
            requirements=[
                dict(
                    id="accounting-math-vault-mul_before_div-rounding",
                    group="requirement",
                    kind="accounting",
                    status="refuted",
                    entrypoints=["math-vault::mul_before_div"],
                    witness_replay={"status": "confirmed"},
                ),
                dict(
                    id="accounting-math-vault-other-rounding",
                    group="requirement",
                    kind="accounting",
                    status="refuted",
                    entrypoints=["math-vault::other"],
                    replay="not_reached",
                ),
            ],
            advisory=[],
            arg_validation=[dict(
                id="argval:vault::withdraw::amount::unvalidated",
                group="requirement",
                kind="argument_validation",
                status="refuted_confirmed",
                finding_class="unvalidated_negative_or_zero_signed_amount",
                entrypoints=["vault::withdraw"],
                missing_checks=["amount_gt_or_ge_zero"],
                witness_args={"amount": "-50"},
                witness_replay={"status": "confirmed"},
                sdk_semantics=[dict(package="vault", semantics="assumed")],
                assumptions=["soroban-sdk 22.0.0 semantics not modeled", "unrelated note"],
            )],
            cross_contract=dict(
                verified_edges=[dict(
                    edge_id="xcall:caller::invest:L10",
                    caller_pkg="caller",
                    caller_ep="invest",
                    callee_kind="workspace_contract",
                    status="refuted_unchecked_try",
                    witness_replay={"status": "confirmed"},
                    sdk_semantics=[dict(package="caller", semantics="assumed")],
                    assumptions=["soroban-sdk 20.0.0 is unsupported"],
                )]
            ),
        )
        rows = run_evals.rows_from({}, repo)
        self.assertEqual(
            [r["id"] for r in rows],
            [
                "accounting-math-vault-mul_before_div-rounding",
                "accounting-math-vault-other-rounding",
                "argval:vault::withdraw::amount::unvalidated",
                "xcall:caller::invest:L10",
            ],
        )
        self.assertEqual(rows[0]["reachability"], "replayed")
        self.assertNotIn("reachability", rows[1])
        self.assertEqual(rows[2]["reachability"], "replayed")
        self.assertEqual(rows[3]["reachability"], "replayed")
        self.assertEqual(rows[2]["sdk_assumptions"], ["soroban-sdk 22.0.0 semantics not modeled"])
        self.assertEqual(rows[3]["sdk_assumptions"], ["soroban-sdk 20.0.0 is unsupported"])
        # Legacy exhaustive expectations on requirement/advisory rows ignore unrequested argval/xcall rows.
        legacy_expect = dict(exit_code=3, status="incomplete", exhaustive=True,
                             obligations=[dict(select=dict(id="abi:p::m"), status="open")])
        self.assertEqual(run_evals.evaluate(legacy_expect, dict(exit_code=3, status="incomplete", rows=[OPEN, *rows[2:]]))[0], [])
        # Requiring reachability="replayed" fails when replay did not confirm.
        unconfirmed_expect = dict(obligations=[dict(select=dict(id_prefix="accounting-math-vault-other-", reachability="replayed"), status="refuted")])
        self.assertTrue(run_evals.evaluate(unconfirmed_expect, dict(exit_code=3, status="incomplete", rows=rows))[0])
        # New exhaustive expectations selecting argval/xcall rows still enforce exhaustiveness.
        arg_expect = dict(exhaustive=True, obligations=[dict(select=dict(id_prefix="argval:"), status="refuted_confirmed")])
        self.assertEqual(run_evals.evaluate(arg_expect, dict(exit_code=3, status="incomplete", rows=[rows[2]]))[0], [])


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
