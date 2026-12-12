"""Fresh scoped checks. A stored report is never a checker input."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile

from . import __version__, direct
from .demo import new_run, offline
from .execution import CheckError, digest, lean_inputs, require, write_json
from .goals import SCOPES, STATUS, load_goals, policy, verdict
from .lean import proof_declarations, reviewed_statements, signature_hashes
from .manifest import load, proof_names
from .provenance import claim_obligations
from .review import assess_review, build_review
from .scalar import counterexample, recognize
from .verify import verify


def read(path):
    return json.loads(path.read_text())


def result(code, claims, diagnostics, **fields):
    action = {0: "Inspect the checked scope and assumptions before reuse.",
              1: "Inspect the conclusive failure and its subject.",
              2: "Correct the input or tool error and retry in a fresh directory.",
              3: "Resolve missing obligations and obtain independent review.",
              4: "Review changed inputs and rerun without replacing the prior approval."}
    return dict(format="srbl-result-v2", version=__version__, status=STATUS[code], exit_code=code,
                claims=claims, diagnostics=diagnostics, next_action=action[code], **fields)


def save(out, data):
    data.update(run=str(out), report="result.json")
    data["artifacts"] = {p.relative_to(out).as_posix(): digest(p)
                         for p in sorted(out.rglob("*")) if p.is_file()}
    write_json(out / "result.json", data)
    lines = ["# Scoped verification", "", f"**{data['status']}**", *data["diagnostics"]]
    for c in data["claims"]:
        lines += ["", f"## {c['package']} / {c['id']}", c["goal"]["statement"],
                  f"Review {c['review']}", "Requested " + ", ".join(c["requested"]),
                  *(f"- {s} — {v}" for s, v in c["evidence"].items()),
                  "### Missing", *(f"- {x}" for x in c["missing"]),
                  "### Assumptions", *(f"- {x}" for x in c["assumptions"])]
        if "counterexample" in c:
            w = c["counterexample"]
            lines += ["### Checked counterexample",
                      f"Inputs {w['inputs']} returned {w['observed']}. The rule requires {w['expected']}.",
                      "[Lean proof](Counterexample.lean) · [Audit log](counterexample.log)"]
    lines += ["", data["next_action"], "", "[Evidence and digests](result.json)"]
    (out / "result.md").write_text("\n".join(lines) + "\n")
    return data


def fee_inputs(root, manifest, signatures, goals):
    """Recognize only the bundled, independently specified fee fixture."""
    if not signatures or not signatures.is_file():
        return False, False
    packed = Path(__file__).with_name("examples.zip")
    if not packed.exists():
        return False, False
    with ZipFile(packed) as z:
        supported = (goals in [json.loads(z.read(k)) for k in ("fee/goals.json", "export/goals.json")]
                     and json.loads(z.read("fee/exact-fee.json")) == manifest
                     and signatures.read_bytes() == z.read("fee/additional/Signatures.lean")
                     and (root / manifest["statement_lock"]).read_bytes() == z.read("fee/additional/theorems.lock.json"))
        if not supported:
            return False, False
        for path in ("contract/src/lib.rs", "contract/Cargo.toml", "lean/FeeSplitAeneas.lean",
                     "lean/FeeSplitAeneas/Types.lean", "lean/FeeSplitAeneas/Funs.lean",
                     "lean/FeeSplitAeneas/TypesExternal.lean"):
            if (root / path).read_bytes() != z.read("fee/" + path):
                return False, False
        test = "contract/tests/wasm_endpoint.rs"
        return True, (root / test).read_bytes() == z.read("fee/" + test)


def recheck_export(cert, goals, artifact, out):
    """Only invoke the fixed verifier shipped with this wheel. Never import a saved verdict."""
    verifier = cert.resolve().with_name("recheck.py")
    with ZipFile(Path(__file__).with_name("examples.zip")) as z:
        require(goals == json.loads(z.read("export/goals.json")),
                "use the independent fee-restricted.goals.json to request the restricted export")
        require(cert.name == "certificate.json" and cert.read_bytes() == z.read("export/certificate.json")
                and verifier.read_bytes() == z.read("export/recheck.py"), "unexpected certificate or checker")
    pins = read(cert)
    if pins["artifact"] != digest(artifact):
        return None
    with (out / "certificate.log").open("w") as log:
        proc = subprocess.run([sys.executable, "-I", verifier, artifact, "--out", out / "export"],
                              stdout=log, stderr=subprocess.STDOUT, timeout=960)
    if proc.returncode:
        return None
    report = read(out / "export/report.json")
    require(report["format"] == "srbl-fee-certificate-v1" and report["status"] == "proved_under_assumptions"
            and report["export"] == "split" and report["artifact"] == pins["artifact"]
            and report["statement"] == pins["statement"] and report["inputs_sha256"] == digest(cert)
            and report["lean_log_sha256"] == digest(out / "export/lean.log"), "certificate mismatch")
    return report


def try_scalar_refutation(args, root, m, goals, goals_path, signatures, report, out):
    """Only an independently checked negation can turn an unfinished proof into a failure."""
    provenance = read(out / "provenance.json")
    audit = recognize(m, goals, signatures, provenance, require_lock=False)
    if not audit or goals["package"] != provenance["package"]:
        return None
    goal, = goals["goals"]
    ep, = goal["endpoints"]
    # The generated Lean check separately inspects the elaborated proposition's references.
    if provenance["obligations"] or provenance["endpoints"][ep]["obligations"]:
        return None
    lean = root / m["lean"]
    try:
        types = signature_hashes(signatures, [audit["name"]], lean, out)
        expected = reviewed_statements(root, m)
        if expected is not None and types != expected:
            return result(4, [], ["statement_lock_mismatch"], stage="statement-lock")
    except (CheckError, subprocess.TimeoutExpired) as error:
        return result(3, [], [report["error"], f"Counterexample unconfirmed: {error}"],
                      stage="lean-proof", verification="report.json")
    diagnostics = []
    try:
        witness = counterexample(m["module"], audit, goal, lean, out)
    except (CheckError, subprocess.TimeoutExpired) as error:
        witness = None
        diagnostics = [report["error"], f"Counterexample unconfirmed: {error}"]
    if (digest(args.manifest) != report["manifest_sha256"] or lean_inputs(lean) != report["lean_inputs_sha256"]
            or digest(root / m["proof"]) != report["proof_sha256"]
            or load_goals(goals_path) != goals
            or reviewed_statements(root, m) != expected
            or recognize(m, goals, signatures, provenance, require_lock=False) != audit
            or any(digest(root / path) != sha for pkg in provenance["packages"].values()
                   for path, sha in pkg["sources"].items())):
        return result(4, [], ["scalar inputs changed during verification"], stage="counterexample")
    levels = dict.fromkeys(SCOPES, "open")
    subject = dict(propositions=types, generated=report["generated_sha256"],
                   implementation=provenance["fingerprint"], roots={ep: audit["computation"]},
                   wasm_sha256=report["wasm_sha256"], signatures_sha256=digest(signatures))
    claim = dict(id=goal["id"], goal=goal, package=goals["package"], endpoints=[ep],
                 subject=subject, audit=audit, requested=["extracted_source"], evidence=levels,
                 assumptions=report["assumptions"], review="required", missing=[])
    if witness:
        levels["extracted_source"] = "refuted"
        claim["counterexample"] = dict(**witness, proposition_sha256=types[audit["name"]],
                                       proof_sha256=digest(out / witness["proof"]))
    else:
        claim["missing"].append("extracted_source")
    return result(policy([claim]), [claim], diagnostics, technical=True, verification="report.json",
                  provenance="provenance.json", goals_sha256=digest(out / "goals.json"))


def check(args):
    offline()
    root, m = load(args.manifest)
    out = new_run(args.out)
    goals_path = args.goals or root / "goals.json"
    signatures = args.signatures or (root / m["proof"]).with_name("Signatures.lean")
    if not goals_path.is_file() and not args.goals and (root / "exact-fee.json").is_file():
        # A checkout stores the sample authoring document outside the project.
        goals_path = root.parent / "verification/fee.goals.json"
    if not goals_path.is_file():
        return save(out, result(3, [], ["missing_goals", "Supply --goals FILE for the intended scope."]))
    goals = load_goals(goals_path)
    write_json(out / "goals.json", goals)
    spec = None
    if getattr(args, "formal_spec", None):
        require(not getattr(args, "certificate", None), "formal specifications check extracted source only")
        spec = direct.load_spec(args.formal_spec, out)
        if not signatures.is_file() or not m.get("statement_lock"):
            return save(out, result(3, [], ["formal specifications require independent signatures and a statement lock"]))
        require(signatures.resolve() != (root / m["proof"]).resolve(), "use separate formal signatures")
        if not direct.validate(spec, m, goals, goals_path, signatures):
            return save(out, result(4, [], ["formal_spec_mismatch"]))
    # Cargo can replace the supplied path during verification. Bind the input first.
    supplied_sha256 = digest(args.artifact) if args.artifact else None
    report = verify(args.manifest.resolve(), out, True, provenance=True)
    if report["status"] != "passed":
        failure = next((s["name"] for s in report["stages"] if s["status"] != "passed"), "")
        if (not spec and failure == "lean-proof" and args.technical and not args.review and not args.artifact
                and not getattr(args, "certificate", None) and set(args.require) <= {"extracted_source"}):
            refutation = try_scalar_refutation(args, root, m, goals, goals_path, signatures, report, out)
            if refutation:
                return save(out, refutation)
        code = {"statement-lock": 4, "compare": 4, "lean-proof": 3, "inventory": 3}.get(failure, 2)
        return save(out, result(code, [], [report["error"]], stage=failure, verification="report.json"))
    provenance = read(out / "provenance.json")
    evidence = read(out / "evidence.json")
    require(goals["package"] == provenance["package"], "goals package differs from implementation")
    props = {p["id"]: p for p in m["properties"]}
    require({g["id"] for g in goals["goals"]} == props.keys(), "goals must cover exactly the manifest claims")
    diagnostics = []
    changed = False
    fee, sampled = (False, False) if spec else fee_inputs(root, m, signatures, goals)
    if spec:
        for row in spec["properties"].values():
            for ep, name in row["roots"].items():
                actual = provenance["endpoints"][ep]["root"]
                if actual and actual != name:
                    return save(out, result(4, [], [f"{ep}: generated root mismatch"]))
    formal_checked = False
    audits = {}
    scalar = None
    if signatures.is_file():
        try:
            source = direct.audited_signatures(spec, m, signatures, out) if spec else signatures
            actual = signature_hashes(source, proof_declarations(m), root / m["lean"], out)
            changed = actual != report.get("theorem_type_sha256")
            if spec:
                formal_checked = bool(actual) and not changed
            elif not changed and actual:
                scalar = recognize(m, goals, signatures, provenance)
            if changed:
                diagnostics.append("statement_lock_mismatch")
            for line in (out / "signatures.log").read_text().splitlines():
                if line.startswith("SRBL_SIGNATURE_AUDIT "):
                    row = json.loads(line.split(" ", 1)[1])
                    audits[row["name"]] = row
        except CheckError as error:
            diagnostics.append(str(error))
            fee = False
    else:
        diagnostics.append("missing_independent_signature")
    if args.artifact and supplied_sha256 != report["wasm_sha256"]:
        changed = True
        diagnostics.append("artifact_digest_mismatch")
    draft = build_review(out, goals, signatures, required=args.require)
    if spec:
        if not direct.unchanged(args, root, m, spec, goals_path, signatures, report, provenance, out):
            changed = True
            diagnostics.append("formal inputs changed during verification")
        draft["inputs"]["formal_spec"] = digest(out / "formal-spec.json")
        draft["subject"]["formal_spec"] = spec
        if not formal_checked:
            draft["missing"].append("independent formal signature audit required")
    certificate = getattr(args, "certificate", None)
    export = None
    if certificate:
        require(args.artifact and fee, "certificate checks require --artifact and the supported fee subject")
        draft["inputs"]["certificate"] = digest(certificate)
        if not changed:
            export = recheck_export(certificate, goals, out / "implementation/contract.wasm", out)
        if export:
            # The complete execution log is authenticated per run. Timings and paths vary.
            draft["subject"]["export"] = {k: v for k, v in export.items() if k != "lean_log_sha256"}
        else:
            diagnostics.append("certificate incomplete, inspect certificate.log and export/report.json")
    write_json(out / "review-draft.json", draft)
    review = assess_review(draft, args.review, expected_digest=os.getenv("SRBL_REVIEW_SHA256"))
    if args.review:
        (out / "decision.json").write_bytes(args.review.read_bytes())
    changed |= bool(review["changed"])
    claims = []
    for goal in goals["goals"]:
        prop = props[goal["id"]]
        names = proof_names(prop)
        require(goal["kind"] == prop["kind"] and goal["endpoints"] == prop["endpoints"],
                "goal kind or endpoints differ from manifest")
        scopes = list(dict.fromkeys([*goal["requires"], *args.require]))
        levels = dict.fromkeys(SCOPES, "open")
        links = evidence["properties"][prop["id"]]["links"]
        gaps = []
        for ep in prop["endpoints"]:
            gaps.extend(claim_obligations(provenance, [ep], links[ep]))
        audit = scalar or audits.get(names[0], {})
        if spec:
            row = spec["properties"][prop["id"]]
            gaps.extend(direct.obligations(row, provenance, evidence["theorems"]))
            audit = dict(shape="formal_spec_v1", binding=row, scope="supplied Lean propositions",
                         checked=formal_checked, intent="unassessed")
        if (scalar or formal_checked) and not changed and not gaps and not draft["missing"]:
            levels["extracted_source"] = "proved_under_assumptions"
        if fee and not changed and audit.get("shape") == "exact_fee_v1" and not gaps and (
                audit["computation"] == provenance["endpoints"]["split"]["root"]):
            levels["extracted_source"] = "proved_under_assumptions"
        if sampled and re.search(r"^test wasm_endpoint_returns_conserved_split \.\.\. ok$",
                                 (out / "wasm-test.log").read_text(), re.M):
            levels["wasm_test"] = "passed"
        if export and levels["extracted_source"] == "proved_under_assumptions":
            levels["wasm_export"] = "proved_under_assumptions"
        missing = [("whole_export_correspondence" if s == "wasm_export" else s)
                   for s in scopes if verdict(s, levels[s])]
        if "extracted_source" in scopes:
            missing.extend(gaps)
            if not fee and not scalar and not spec:
                missing.append("unsupported_requirement_or_signature")
            if scalar or spec:
                missing.extend(draft["missing"])
        if not args.technical or args.review:
            missing.extend(review["missing"])
        subject = dict(theorems={n: report.get("theorem_type_sha256", {}).get(n) for n in names},
                       generated=report["generated_sha256"], implementation=provenance["fingerprint"],
                       roots={ep: provenance["endpoints"][ep]["root"] for ep in prop["endpoints"]},
                       wasm_sha256=report["wasm_sha256"])
        assumptions = list(report["assumptions"])
        if spec:
            subject["formal_spec_sha256"] = draft["inputs"]["formal_spec"]
            assumptions.append(direct.LIMIT)
        if export:
            subject["export"] = export
            assumptions.extend(export["assumptions"])
        claims.append(dict(id=goal["id"], goal=goal, package=goals["package"], endpoints=goal["endpoints"],
                           subject=subject, audit=audit, requested=scopes, evidence=levels,
                           assumptions=assumptions, review=review["status"], missing=sorted(set(missing))))
    code = policy(claims, changed=changed)
    return save(out, result(code, claims, diagnostics, review=review, technical=args.technical,
                            source=report["source"], tools=report["tools"], packages=1,
                            supplied_sha256=supplied_sha256, exports=len(report["endpoints"]), verification="report.json",
                            provenance="provenance.json", goals_sha256=digest(out / "goals.json")))


def inspect_run(args):
    record = read(args.run / "result.json")
    require(record["format"] == "srbl-result-v2", "expected a scoped check")
    if args.command == "explain":
        claim = next((c for c in record["claims"] if c["id"] == args.property), None)
        require(claim, "unknown property")
        return {"format": "srbl-explain-v1", "claim": claim, "next_action": record["next_action"]}
    draft_path = args.run / "review-draft.json"
    require(record["artifacts"].get(draft_path.name) == digest(draft_path), "draft changed")
    draft = read(draft_path)
    draft.update(author="", reviewer="", decision="pending", rationale="")
    with args.out.open("x") as f:
        json.dump(draft, f, indent=2)
        f.write("\n")
    return {"format": "srbl-review-export-v1", "decision": "pending", "path": str(args.out)}
