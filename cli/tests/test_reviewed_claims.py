"""Portable controls for the distinction between review, models and source."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from srbl_core import obligations, reviewed_claims as claims, reviewed_replay
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, digest


TARGET = "contracts::allowance"


def _sample():
    location = dict(file="src/main.rs", line=4, end_line=7, source_sha256="1"*64, method_sha256="2"*64)
    helper = dict(file="src/ledger.rs", line=10, end_line=16, source_sha256="3"*64, method_sha256="4"*64)
    source = dict(location, status="resolved", evidence="charon")
    root = dict(file=location["file"], line=4, path="contracts::bank::allowance", local=True, body_available=True)
    fn = dict(helper, path="contracts::ledger::read_allowance")
    fn["sha256"] = fn.pop("method_sha256")
    closure = obligations._seal(dict(status="complete", root=root, helpers=[fn]))
    abi = dict(name="allowance", inputs=[dict(name=n, type="address") for n in ("owner", "spender")],
               outputs=["i128"])
    endpoint = dict(source=source, closure=closure, abi_sha256=fingerprint(abi), translation="adapter_required")
    context = dict(closure_sha256=closure["sha256"], incomplete=False, sources=[location, helper])
    deps = dict(rust_sources={TARGET: location["source_sha256"]}, source_locations={TARGET: source},
                helper_closures={TARGET: closure["sha256"]}, discovery=context)
    hypothesis = dict(hypothesis="An allowance beyond its expiration_ledger returns 0.", references=[0, 1])
    review = dict(status="matched", issues=[])
    resolution = dict(source="ai", context_sha256=fingerprint(context), response_sha256=fingerprint(hypothesis),
                      claim_sha256=fingerprint(hypothesis), review_sha256=fingerprint(review))
    record = dict(abi={TARGET: abi}, status="open", intent="inferred", source="inferred", entrypoints=[TARGET],
                  description=hypothesis["hypothesis"], ai_review=review, resolution=resolution,
                  hypothesis=hypothesis, assumptions=[], predicate=None, locked=False, dependencies=deps)
    return obligations._seal(record), endpoint


class FrozenClaims(unittest.TestCase):
    def setUp(self):
        self.record, self.endpoint = _sample()
        self.prelude = "def allowance_ok : Prop := True"
        self.statement = "allowance_ok"
        self.fields = dict(
            statement=self.statement,
            scope="model",
            assumptions=["Model-only projection over extracted state."],
            coverage="Allowance lookup returns bounded non-negative balance.",
            bindings={"prelude_sha256": sha256(self.prelude.encode()).hexdigest()},
        )

    def test_exact_projection_and_review(self):
        self.assertEqual(claims.models(self.record, self.endpoint), [])
        frozen = claims.freeze(self.record, self.endpoint, **self.fields)
        self.assertEqual(frozen["origin"], "reviewed_hypothesis")
        self.assertEqual(frozen["scope"], "model")
        self.assertEqual(frozen["intent"], "inferred")
        self.assertEqual(frozen["correspondence"], "open")
        self.assertEqual(frozen["citations"], self.record["dependencies"]["discovery"]["sources"])
        self.assertEqual(frozen["bindings"]["prelude_sha256"], sha256(self.prelude.encode()).hexdigest())
        self.assertEqual(frozen["statement_sha256"], sha256(self.statement.encode()).hexdigest())
        claims.validate(frozen, self.record, self.endpoint)
        self.record["hypothesis"]["references"].clear()
        self.fields["assumptions"].clear()
        self.assertEqual(frozen["hypothesis"]["references"], [0, 1])
        self.assertTrue(frozen["assumptions"])

    def test_unmatched_and_invalid_reviews_cannot_freeze(self):
        for changed in (dict(self.record, ai_review=dict(status="open", issues=["unseen helper"])),
                        dict(self.record, hypothesis=dict(hypothesis="The opposite behavior.", references=[0, 1])),
                        dict(self.record, hypothesis=dict(self.record["hypothesis"], references=[0]))):
            changed = obligations._seal(changed)
            self.assertEqual(claims.models(changed, self.endpoint), [])
            with self.assertRaises(CheckError):
                claims.freeze(changed, self.endpoint, **self.fields)

    def test_only_empty_counter_scenarios_reach_a_projection(self):
        for scenarios, expected in (([], True), (["owner equals spender"], False)):
            changed = deepcopy(self.record)
            hypothesis = dict(changed["hypothesis"], scenarios=scenarios)
            changed["hypothesis"] = hypothesis
            for key in ("response_sha256", "claim_sha256"):
                changed["resolution"][key] = fingerprint(hypothesis)
            changed = obligations._seal(changed)
            if expected:
                frozen = claims.freeze(changed, self.endpoint, **self.fields)
                self.assertEqual(frozen["origin"], "reviewed_hypothesis")
            else:
                with self.assertRaisesRegex(CheckError, "reviewed projection|hypothesis"):
                    claims.freeze(changed, self.endpoint, **self.fields)

    def test_review_pins_citations_and_typed_abi(self):
        for key in ("context_sha256", "claim_sha256", "response_sha256", "review_sha256"):
            changed = deepcopy(self.record)
            changed["resolution"][key] = "0"*64
            with self.assertRaises(CheckError):
                claims.freeze(obligations._seal(changed), self.endpoint, **self.fields)
        changed = deepcopy(self.record)
        abi = changed["abi"][TARGET]
        abi["outputs"] = ["u32"]
        with self.assertRaisesRegex(CheckError, "ABI"):
            claims.freeze(obligations._seal(changed), self.endpoint, **self.fields)
        changed = deepcopy(self.record)
        ctx = changed["dependencies"]["discovery"]
        ctx["sources"][1]["method_sha256"] = "0"*64
        changed["resolution"]["context_sha256"] = fingerprint(ctx)
        with self.assertRaisesRegex(CheckError, "source context"):
            claims.freeze(obligations._seal(changed), self.endpoint, **self.fields)

    def test_cannot_relabel_or_rebind(self):
        frozen = claims.freeze(self.record, self.endpoint, **self.fields)
        for key, value in (("coverage", "different"), ("scope", "source"), ("statement", "True"),
                           ("assumptions", []), ("bindings", {}), ("sha256", "1"*64)):
            with self.assertRaises(CheckError, msg=key):
                claims.validate(dict(frozen, **{key: value}), self.record, self.endpoint)
        self.endpoint["closure"]["helpers"][0]["line"] += 1
        with self.assertRaisesRegex(CheckError, "helper inventory"):
            claims.validate(frozen, self.record, self.endpoint)

    def test_independent_source_projections_never_inherit_review_credit(self):
        fields = dict(self.fields, scope="source")
        with self.assertRaisesRegex(CheckError, "native translation"):
            claims.freeze_source(self.endpoint, TARGET, **fields)
        endpoint = dict(self.endpoint, translation="translated")
        frozen = claims.freeze_source(endpoint, TARGET, **fields)
        self.assertIsNone(frozen["review_sha256"])
        self.assertEqual(frozen["origin"], "source_projection")
        claims.validate_source(frozen, endpoint, TARGET)
        with self.assertRaises(CheckError):
            claims.validate(frozen, self.record, endpoint)
        with self.assertRaises(CheckError):
            claims.validate_source(frozen, endpoint, "contracts::other")

    def test_source_candidates_synthesize_from_aeneas_module(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            mod_dir = root / "EndpointScan"
            mod_dir.mkdir(parents=True)
            (mod_dir / "TypesExternal_Template.lean").write_text("axiom ExtEnv : Type\n")
            (mod_dir / "Types.lean").write_text("namespace contracts\nend contracts\n")
            (mod_dir / "FunsExternal_Template.lean").write_text(
                "open Aeneas\naxiom host_read (e : ExtEnv) : Result Std.I128\n"
            )
            (mod_dir / "Funs.lean").write_text(
                "namespace contracts\n"
                "/-- [contracts::bank::allowance] -/\n"
                "def allowance (e : ExtEnv) : Result Std.I128 := host_read e\n"
                "end contracts\n"
            )
            llbc = root / "contract.llbc"
            llbc.write_text(json.dumps({"translated": {"functions": []}}))
            endpoint = dict(self.endpoint, translation="translated")
            scan = {
                "packages": {
                    "contracts": {
                        "endpoints": [
                            {"name": "allowance", "evidence": [{"mode": "native", "artifact": str(mod_dir / "Funs.lean")}]}
                        ]
                    }
                }
            }
            with patch("srbl_core.diverging_calls.attach", return_value=None):
                candidates = claims.source_candidates(scan, TARGET, self.record, endpoint)
            self.assertEqual(len(candidates), 1)
            cand = candidates[0]
            self.assertEqual(cand["scope"], "source")
            self.assertIn("class ContractsSDK", cand["prelude"])
            self.assertNotIn("axiom ", cand["prelude"])
            self.assertEqual(cand["bindings"]["llbc_sha256"], digest(llbc))
            self.assertEqual(cand["bindings"]["funs_sha256"], digest(mod_dir / "Funs.lean"))
            signatures, proof = reviewed_replay._render(
                dict(
                    prelude=cand["prelude"],
                    statements={cand["name"]: cand["statement"]},
                    proofs={cand["name"]: cand["proof"]},
                )
            )
            self.assertIn(f"def {cand['name']} : Prop", signatures)
            self.assertIn(f"theorem {cand['name']} :", proof)
