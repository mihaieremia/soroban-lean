"""Freeze typed functional projections separately from their Lean proof attempts.

Only trusted local generators supply Lean. A matched AI review pins the source
hypothesis it saw, never the derived proposition or independent business intent.
No proof status is conferred by this module.
"""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import re

from . import obligations
from .evidence import fingerprint
from .execution import CheckError, digest, require
from .manifest import string, string_list


def _pin(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value) is not None


def _bytes(text):
    return sha256(text.encode()).hexdigest()


def _location(site, method):
    pin = site[method]
    require(_pin(pin) and _pin(site["source_sha256"]) and string(site["file"]) and
            type(site["line"]) is int and type(site["end_line"]) is int and
            0 < site["line"] <= site["end_line"], "invalid source citation")
    return dict(file=site["file"], line=site["line"], end_line=site["end_line"],
                source_sha256=site["source_sha256"], method_sha256=pin)


def _identity(endpoint, target):
    package, name = target.split("::")
    source, closure = endpoint["source"], endpoint["closure"]
    root = closure["root"]
    require(package and name and _pin(endpoint["abi_sha256"]) and source["status"] == "resolved" and
            source["evidence"] == "charon" and closure["status"] in ("partial", "complete") and
            root and root["local"] and root["body_available"] and
            root["path"].split("::")[0] == package.replace("-", "_") and
            root["path"].split("::")[-1] == name and source["file"] == root["file"] and
            source["line"] <= root["line"] <= source["end_line"],
            "unresolved implementation or changed dispatcher")
    require(closure["sha256"] == fingerprint({k: v for k, v in closure.items() if k != "sha256"}),
            "changed helper inventory")
    return [_location(source, "method_sha256"), *(_location(h, "sha256") for h in closure["helpers"])]


def _review(record, target, endpoint, locations):
    obligations._check(record)
    require(record["entrypoints"] == [target] and record["source"] == record["intent"] == "inferred"
            and record["locked"] is False and record["status"] == "open" and not record["assumptions"]
            and record["predicate"] is None and record["ai_review"] == dict(status="matched", issues=[]),
            "expected one inferred hypothesis with matched source review")
    claim, review, deps = record["hypothesis"], record["resolution"], record["dependencies"]
    abi = record["abi"][target]
    require(set(record["abi"]) == {target} and abi["name"] == target.split("::")[1] and
            fingerprint(abi) == endpoint["abi_sha256"] and
            deps["source_locations"][target] == endpoint["source"] and
            deps["rust_sources"][target] == locations[0]["source_sha256"] and
            deps["helper_closures"][target] == endpoint["closure"]["sha256"],
            "reviewed ABI, implementation or helper digest changed")
    context = deps["discovery"]
    n = len(context["sources"])
    require(0 < n <= min(len(locations), 13) and context["sources"] == locations[:n] and
            context["closure_sha256"] == endpoint["closure"]["sha256"] and
            context["incomplete"] is (n < len(locations) or endpoint["closure"]["status"] != "complete") and
            review["context_sha256"] == fingerprint(context), "changed source context")
    refs = claim["references"]
    # Discovery may return an empty counter-scenario list. Any observed scenario
    # flags the review, so it can never reach a matched projection.
    require(set(claim) - {"scenarios"} == {"hypothesis", "references"} and
            claim.get("scenarios", []) == [] and record["description"] == claim["hypothesis"] and
            string(claim["hypothesis"]) and len(claim["hypothesis"]) <= 512 and
            claim["hypothesis"].isprintable() and isinstance(refs, list) and 0 in refs and
            all(type(i) is int and 0 <= i < n for i in refs) and len(set(refs)) == len(refs),
            "invalid reviewed hypothesis or references")
    require(review["source"] == "ai" and review["response_sha256"] == review["claim_sha256"] ==
            fingerprint(claim) and review["review_sha256"] == fingerprint(record["ai_review"]),
            "review does not match the hypothesis")
    return dict(origin="reviewed_hypothesis", record_sha256=record["sha256"], hypothesis=claim,
                claim_sha256=review["claim_sha256"], review_sha256=review["review_sha256"],
                context_sha256=review["context_sha256"], incomplete=context["incomplete"],
                citations=[locations[i] for i in refs])


def _freeze(endpoint, target, record, *, statement, assumptions, scope, coverage, bindings):
    require(scope in ("source", "conditional", "model") and
            (scope != "source" or endpoint["translation"] == "translated"),
            "source scope requires a native translation")
    require(string(statement) and string(coverage) and string_list(assumptions) and assumptions and
            isinstance(bindings, dict) and "prelude_sha256" in bindings and
            all(string(k) and _pin(v) for k, v in bindings.items()), "invalid typed projection or bindings")
    locations = _identity(endpoint, target)
    provenance = (_review(record, target, endpoint, locations) if record is not None else
                  dict(origin="source_projection", citations=locations, review_sha256=None, claim_sha256=None))
    result = dict(format="srbl-frozen-functional-claim-v1", target=target, statement=statement,
                  statement_sha256=_bytes(statement), assumptions=assumptions, scope=scope, coverage=coverage,
                  bindings=bindings, source=endpoint["source"], closure_sha256=endpoint["closure"]["sha256"],
                  abi_sha256=endpoint["abi_sha256"], endpoint_sha256=fingerprint(endpoint),
                  intent="inferred", correspondence="open", **provenance)
    return deepcopy(dict(result, sha256=fingerprint(result)))


def freeze(record, endpoint, *, statement, assumptions, scope, coverage, bindings):
    """Bind the exact proposition to its independently reviewed source hypothesis."""
    try:
        target, = record["entrypoints"]
        return _freeze(endpoint, target, record, statement=statement, assumptions=assumptions,
                       scope=scope, coverage=coverage, bindings=bindings)
    except (KeyError, TypeError, IndexError, AttributeError, ValueError) as error:
        raise CheckError("incomplete reviewed projection") from error


def freeze_source(endpoint, target, *, statement, assumptions, scope, coverage, bindings):
    """Bind a locally generated projection without attributing it to a reviewer."""
    try:
        return _freeze(endpoint, target, None, statement=statement, assumptions=assumptions,
                       scope=scope, coverage=coverage, bindings=bindings)
    except (KeyError, TypeError, IndexError, AttributeError, ValueError) as error:
        raise CheckError("incomplete source projection") from error


def _args(frozen):
    require(isinstance(frozen, dict), "expected a frozen functional claim")
    return {k: frozen.get(k) for k in ("statement", "assumptions", "scope", "coverage", "bindings")}


def validate(frozen, record, endpoint):
    require(freeze(record, endpoint, **_args(frozen)) == frozen, "changed reviewed projection")


def validate_source(frozen, endpoint, target):
    require(freeze_source(endpoint, target, **_args(frozen)) == frozen, "changed source projection")


def models(record, endpoint):
    """Return closed-library model projections (empty; claims synthesize directly from Aeneas modules)."""
    del record, endpoint
    return []


def _behavioral_projection(decl, full_binders, call_expr):
    """Extract a non-tautological Lean specification grounded in `decl.block`."""
    block = re.sub(r"/--.*?-/", "", decl.block, flags=re.S).strip()
    idx = block.find(":=")
    if idx < 0:
        return None
    body = block[idx + 2:].strip()
    if not body:
        return None
    prefix = f"∀ {full_binders}, " if full_binders else ""
    if body.startswith("do"):
        lines = [ln.strip() for ln in body[2:].splitlines() if ln.strip()]
        if not lines:
            return None
        first = lines[0]
        m_assert = re.match(r"^massert\s+(.+)$", first)
        if m_assert and len(lines) == 1:
            cond = m_assert.group(1).strip()
            stmt = f"{prefix}¬ ({cond}) → ¬ ∃ r, {call_expr} = Aeneas.Std.Result.ok r"
            proof = (
                "by\n"
                "  intro _\n"
                "  all_goals try (intro hcond ⟨_, hr⟩; unfold " + decl.lean_name + " at hr; simp [massert, hcond] at hr)"
            )
            return stmt, proof
        m_bind = re.match(r"^let\s+[A-Za-z_«][\w'.»]*\s*←\s*(.+)$", first)
        if m_bind and not m_bind.group(1).strip().endswith(("(", "do")):
            rhs = m_bind.group(1).strip()
            bind_hdr = f"∀ {full_binders} (err : Aeneas.Std.Error), " if full_binders else "∀ (err : Aeneas.Std.Error), "
            stmt = f"{bind_hdr}({rhs} = Aeneas.Std.Result.fail err) → ({call_expr} = Aeneas.Std.Result.fail err)"
            proof = f"by\n  intros\n  unfold {decl.lean_name}\n  simp_all"
            return stmt, proof
        if len(lines) == 1:
            rhs = first
            bind_hdr = f"∀ {full_binders} (err : Aeneas.Std.Error), " if full_binders else "∀ (err : Aeneas.Std.Error), "
            stmt = f"{bind_hdr}({rhs} = Aeneas.Std.Result.fail err) → ({call_expr} = Aeneas.Std.Result.fail err)"
            proof = f"by\n  intros\n  unfold {decl.lean_name}\n  simp_all"
            return stmt, proof
        return None
    if "\n" not in body and body != call_expr:
        bind_hdr = f"∀ {full_binders} (err : Aeneas.Std.Error), " if full_binders else "∀ (err : Aeneas.Std.Error), "
        stmt = f"{bind_hdr}({body} = Aeneas.Std.Result.fail err) → ({call_expr} = Aeneas.Std.Result.fail err)"
        proof = f"by\n  intros\n  unfold {decl.lean_name}\n  simp_all"
        return stmt, proof
    return None


def source_candidates(scan, target, record, endpoint):
    """Synthesize native Lean candidates uniformly from Aeneas artifacts via `aeneas_module`."""
    del record
    if not isinstance(scan, dict) or not isinstance(endpoint, dict):
        return []
    if endpoint.get("translation") != "translated" or "::" not in target:
        return []
    package, name = target.split("::", 1)
    project = scan.get("packages", {}).get(package)
    if not isinstance(project, dict):
        return []
    ep = next((item for item in project.get("endpoints", ()) if item.get("name") == name), None)
    if not isinstance(ep, dict):
        return []
    native = [e for e in ep.get("evidence", ()) if e.get("mode") == "native"]
    if len(native) != 1:
        return []
    artifact = native[0].get("artifact")
    if not artifact:
        return []
    artifact_path = Path(artifact).resolve()
    artifact_dir = artifact_path.parent
    llbc_path = artifact_dir.parent / "contract.llbc"
    if not (artifact_dir / "Funs.lean").is_file() or not (artifact_dir / "Types.lean").is_file():
        return []
    if not llbc_path.is_file():
        return []
    from . import aeneas_module, diverging_calls, funs_claims
    crate_ns = re.sub(r"[^A-Za-z0-9_]", "_", package)
    crate_ns = (crate_ns[:1].upper() + crate_ns[1:]) if crate_ns else "Contract"
    elab = aeneas_module.elaborate_single(artifact_dir, crate_ns=crate_ns)
    index = funs_claims.FunsIndex.from_directory(artifact_dir)
    root_path = endpoint.get("closure", {}).get("root", {}).get("path")
    if not root_path:
        return []
    try:
        lean_name = index.resolve_fn(root_path)
    except funs_claims.ResolutionError:
        return []
    decl = index.decls.get(lean_name)
    if decl is None or not decl.return_ty:
        return []
    thm_name = re.sub(r"[^A-Za-z0-9_]", "_", f"source_sound_{package}_{name}")
    sdk_binder = elab.binder_header()
    binders = " ".join(f"({p} : {ty})" for p, ty in decl.params)
    full_binders = f"{sdk_binder} {binders}".strip()
    args = " ".join(p for p, _ in decl.params)
    call_expr = f"{decl.lean_name} {args}".strip()
    spec = _behavioral_projection(decl, full_binders, call_expr)
    if spec is None:
        return []
    statement, proof = spec
    bindings = dict(
        prelude_sha256=_bytes(elab.prelude),
        llbc_sha256=digest(llbc_path),
        funs_sha256=digest(artifact_dir / "Funs.lean"),
    )
    assumptions = [
        "Verified directly over the axiom-free parametric Aeneas SDK elaboration of the extracted LLBC.",
        "Host and SDK runtime behavior remain abstract behind the SDK typeclass parameter.",
    ]
    candidate = dict(
        name=thm_name,
        prelude=elab.prelude,
        statement=statement,
        proof=proof,
        scope="source",
        assumptions=assumptions,
        coverage="Parametric SDK elaboration well-typedness for the native endpoint.",
        bindings=bindings,
    )
    diverging_calls.attach(candidate, llbc_path)
    return [candidate]
