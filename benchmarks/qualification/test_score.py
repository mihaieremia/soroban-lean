"""Portable controls. Synthetic artifacts exercise scoring without providing proof credit."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from benchmarks.qualification import compare, incremental, prepare, run, score
from srbl_core.execution import CheckError, digest
from srbl_core.evidence import fingerprint


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(data if isinstance(data, str) else json.dumps(data))
    return path


class Qualification(unittest.TestCase):
    def test_open_cases_keep_trial_and_distinguish_missing_oracle(self):
        checked = dict(verdict="Open", drafted=True, canonical_match=True, intent="matched")
        cases = dict(unparsed=dict(checked, drafted=False), no_key=dict(checked, canonical_match=None),
                     mismatch=dict(checked, canonical_match=False), review=dict(checked, intent="open"),
                     model=dict(checked, scope="adapter"), pending=checked,
                     absent=dict(verdict="Missing"), done=dict(verdict="Proven"))
        rows = [dict(mode="hybrid", trial=n, cases=cases) for n in (1, 3)]
        self.assertEqual(compare.open_cases(rows), {
            "no_predicate": {"unparsed": [1, 3]}, "no_oracle": {"no_key": [1, 3]},
            "predicate_differs": {"mismatch": [1, 3]}, "intent_open": {"review": [1, 3]},
            "adapter": {"model": [1, 3]}, "proof_open": {"pending": [1, 3]}})

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name).resolve()
        corpus = prepare.manifest()
        self.project = next(p for p in corpus["projects"] if p["scope"] == "matched")
        self.name = self.project["id"]
        self.workspace = self.out / "inputs" / self.name
        prepare.materialize(self.workspace, self.project)
        self.pins = score.inputs(self.workspace)
        self.test_case = next(c for c in self.project["cases"] if c["expected"] == "Proven")
        self.config = dict(projects=[self.name], modes=["offline"], trials=3, incremental=False,
                           corpus=fingerprint(corpus))
        write(self.out / "config.json", self.config)

    def simulate(self, number, *, intent="locked", predicate=None, statement="checked", case=None):
        case = case or self.test_case
        key = case["id"]
        folder = self.out / self.name / "offline" / str(number)
        replay = folder / "proofs/source/method/replay"
        model = write(replay / "EndpointScan/Funs.lean", "model")
        proof = write(replay / score.source.PROOF_FILE, "proof")
        method = f"{case['package']}::{case['endpoint']}"
        refuted = case["expected"] == "Refuted"
        name = "Negated" if refuted else "Claim"
        write(replay / "proof.log", "SRBL_THEOREM_TYPE " + json.dumps(dict(name=name, type=statement)))
        pin = hashlib.sha256(statement.encode()).hexdigest()
        prop = dict(id=key, description=case["description"], locked=True)
        item = dict(property=prop, origin="supplied", replay="passed", theorem="Claim",
                    status="refuted" if refuted else "proved_under_assumptions",
                    translation_review=dict(status="matched"), directory="method", statement_sha256=pin,
                    model={"Funs.lean": digest(model)}, proof_sha256=digest(proof))
        if refuted:
            write(replay.parent / "lean/EndpointScan/Funs.lean", "model")
            item["counterexample"] = dict(theorem=name, negation_sha256=pin)
            write(replay.parent / "types.json", {"Claim": pin})
        package = dict(endpoints={case["endpoint"]: item}, source_sha256=self.pins[case["source"]])
        sources = {k.removeprefix("contract/"): v for k, v in self.pins.items() if k.startswith("contract/")}
        data = dict(format="srbl-source-v1", directory=str(folder / "proofs/source"), packages={case["package"]: package}, assumptions=[],
                    lock_sha256=self.pins["contract/Cargo.lock"], sources=sources,
                    exit_code=1 if refuted else 3)
        source = write(folder / "proofs/source/source.json", data)
        row = dict(prop, status="refuted" if refuted else "proved", entrypoints=[method], replay="passed",
                   intent=intent, source_report="source/source.json", statement_sha256=pin, proof_sha256=digest(proof),
                   dependencies_sha256="b" * 64, predicate=predicate or case["rule"])
        usage = dict(provider="offline", requests=0, events=[], elapsed=0, limits={}, sha256="d" * 64)
        report = dict(format="srbl-hybrid-v1", mode="offline", config=dict(workspace=str(self.workspace / "contract")),
                      require_coverage=True, provider=usage, spec_sha256=self.pins["spec.json"],
                      artifacts={"source/source.json": digest(source)}, obligations=[row], exit_code=data["exit_code"])
        path = write(folder / "proofs/hybrid.json", dict(report, sha256=fingerprint(report)))
        write(folder / "trial.json", dict(trial=1 if number == "incremental" else number, project=self.name,
              mode="offline", provider="offline", inputs=fingerprint(self.pins), exit_code=data["exit_code"],
              report_sha256=digest(path)))
        return replay

    def test_denominator(self):
        report = score.score(self.out)
        summary = report["summary"]["matched"]["offline"]
        self.assertEqual(summary["missing"], 3 * len(self.project["cases"]))
        self.assertEqual(score.exit_code(report), 3)

    def test_interrupted_before_preparation(self):
        self.workspace.rename(self.out / "displaced")
        result = score.score(self.out)
        self.assertEqual(result["summary"]["matched"]["offline"]["missing"], 15)

    def test_stability(self):
        for number in range(1, 4):
            self.simulate(number)
        summary = score.score(self.out)["summary"]["matched"]["offline"]
        self.assertEqual(summary["stable_credit"], [self.test_case["id"]])
        self.assertEqual(summary["expected_matches"], 3)
        self.assertEqual(summary["replayed"], 3)
        self.simulate(3, statement="changed")
        report = score.score(self.out)
        self.assertEqual(report["summary"]["matched"]["offline"]["changed"], [self.test_case["id"]])
        self.assertEqual(score.exit_code(report), 1)

    def test_weak_or_unreviewed(self):
        self.simulate(1, predicate={"operation": "other"})
        self.simulate(2, intent="open")
        summary = score.score(self.out)["summary"]["matched"]["offline"]
        self.assertEqual(summary["expected_matches"], 0)
        self.assertEqual(summary["replayed"], 2)
        self.assertEqual(summary["exact_predicates"], 1)

    def test_refutation(self):
        case = next(c for c in self.project["cases"] if c["expected"] == "Refuted")
        replay = self.simulate(1, case=case)
        summary = score.score(self.out)["summary"]["matched"]["offline"]
        self.assertEqual(summary["outcomes"]["Refuted"], 1)
        write(replay / "EndpointScan/Funs.lean", "new model")
        self.assertEqual(score.score(self.out)["summary"]["matched"]["offline"]["invalid"], 1)
        self.simulate(1, case=case)
        write(replay.parent / "types.json", {"Claim": "changed"})
        self.assertEqual(score.score(self.out)["summary"]["matched"]["offline"]["invalid"], 1)

    def test_changed_evidence(self):
        replay = self.simulate(1)
        write(replay / "proof.log", "changed")
        self.assertEqual(score.score(self.out)["summary"]["matched"]["offline"]["invalid"], 1)
        self.simulate(1)
        write(replay.parents[1] / "source.json", {})
        self.assertEqual(score.score(self.out)["summary"]["matched"]["offline"]["replayed"], 0)
        write(self.workspace / "spec.json", {})
        summary = score.score(self.out)["summary"]["matched"]["offline"]
        self.assertEqual(summary["invalid"], len(self.project["cases"]))
        self.assertEqual(summary["missing"], 2 * len(self.project["cases"]))

    def test_incremental_is_separate(self):
        self.simulate(1)
        self.simulate("incremental", statement="other")
        write(self.out / "config.json", dict(self.config, incremental=True))
        result = score.score(self.out)
        self.assertEqual(result["incremental"][0]["changed"], [self.test_case["id"]])
        self.assertEqual(result["summary"]["matched"]["offline"]["expected_matches"], 1)

    def test_combined_denominator(self):
        for number in range(1, 4):
            self.simulate(number)
        report = compare.compare([self.out])
        matched = report["summary"]["matched"]
        self.assertEqual(matched["offline"]["observations"], 90)
        self.assertEqual(matched["offline"]["missing"], 87)
        self.assertEqual(matched["hybrid"]["missing"], 90)
        self.assertIsNone(report["hybrid_delta"]["matched"]["additions"])
        self.assertNotIn("lusterna", report["summary"]["platform"])
        with self.assertRaises(CheckError):
            compare.compare([self.out, self.out])

    def test_edited_member(self):
        project, = [p for p in prepare.manifest()["projects"] if p.get("change")]
        rows = [dict(id=c["id"], status="proved" if c["expected"] == "Proven" else "refuted",
                     intent="locked", replay="passed", sha256="before", dependencies_sha256="before",
                     checks=[dict(endpoint=c["endpoint"])]) for c in project["cases"]]
        before = dict(inputs=dict(sources="before"), mode="offline", status="failed", exit_code=1,
                      coverage={}, assumptions=[], obligations=rows, sha256="before")
        clean = deepcopy(before)
        clean["inputs"]["sources"] = "after"
        for row in clean["obligations"]:
            row["dependencies_sha256"] = "after"
        warm = deepcopy(clean)
        changed = project["change"]["endpoint"]
        for row in warm["obligations"]:
            if row["checks"][0]["endpoint"] != changed and row["status"] == "proved":
                row["checks"][0]["candidate_origin"] = "previous"
        result = incremental.check(project, before, clean, warm)
        self.assertEqual(len(result["refreshed"]), 1)
        self.assertTrue(result["reused"])
        for row in warm["obligations"]:
            row["checks"][0]["candidate_origin"] = "previous"
        with self.assertRaises(CheckError):
            incremental.check(project, before, clean, warm)

    def test_report_only(self):
        spec = score.read(self.workspace / "lusterna.json")
        root = self.out / "upstream"
        write(root / "src/lib.rs", (self.workspace / "contract/src/lib.rs").read_text())
        write(root / "lusterna/lusterna.json", spec)
        write(root / "lusterna/properties.json", spec["properties"])
        n = self.test_case["lusterna_id"]
        key = self.test_case["id"]
        write(root / "lusterna/report.md", "# Lusterna Verification Report\n### Overview\n"
              f"| {n} | [{key}](#property-{n}) | rule | Proven | 1/1 |\n")
        folder = self.out / self.name / "lusterna/1"
        pin = run.external(root, folder, self.workspace, self.pins)
        write(folder / "trial.json", dict(project=self.name, mode="lusterna", trial=1,
              inputs=fingerprint(self.pins), report_sha256=pin))
        write(self.out / "config.json", dict(self.config, modes=["lusterna"]))
        summary = score.score(self.out)["summary"]["matched"]["lusterna"]
        self.assertEqual(summary["expected_matches"], 1)
        self.assertEqual(summary["replayed"], 0)
        self.assertTrue(summary["report_only"])
        self.assertFalse(summary["stable_credit"])


if __name__ == "__main__":
    unittest.main()
