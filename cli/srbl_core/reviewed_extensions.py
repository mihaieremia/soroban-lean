"""Generate conditional checks without replacing any frozen source or model claim."""
from hashlib import sha256
from pathlib import Path
import re

from .execution import digest, require
from .pipeline import ERRORS


def candidates(scan, target, record, endpoint, *, diagnostics=None):
    """Synthesize conditional Lean extensions uniformly from generated translation artifacts."""
    del record
    if not isinstance(scan, dict) or not isinstance(endpoint, dict) or "::" not in target:
        return
    if endpoint.get("translation") == "translated":
        return
    package, name = target.split("::", 1)
    project = scan.get("packages", {}).get(package)
    if not isinstance(project, dict):
        return
    artifact = None
    if "codec_translation" in endpoint:
        rows = [a for a in project.get("attempts", ()) if a.get("endpoint") == name and a.get("mode") == "codec" and a.get("status") == "generated"]
        if len(rows) == 1:
            artifact = rows[0].get("lean")
    elif "boundary_translation" in endpoint:
        boundary_info = endpoint.get("boundary_translation") or {}
        batch = boundary_info.get("batch")
        run_root = None
        for ep_row in project.get("endpoints", ()):
            for ev in ep_row.get("evidence", ()):
                art = ev.get("artifact")
                if art and "/scan/" in art:
                    run_root = Path(art.split("/scan/", 1)[0])
                    break
            if run_root is not None:
                break
        if run_root is None:
            for att in project.get("attempts", ()):
                for art in (att.get("lean"), (att.get("artifacts") or {}).get("contract.llbc")):
                    if art and "/scan/" in str(art):
                        run_root = Path(str(art).split("/scan/", 1)[0])
                        break
                if run_root is not None:
                    break
        if run_root is not None and isinstance(batch, int) and batch >= 1:
            b_report_path = run_root / "translation-repair" / package / "boundary" / "report.json"
            if b_report_path.is_file():
                import json
                b_report = json.loads(b_report_path.read_text())
                b_attempts = b_report.get("attempts") or []
                if batch <= len(b_attempts) and b_attempts[batch - 1].get("status") == "generated":
                    artifact = b_attempts[batch - 1].get("lean")
        if not artifact:
            rows = [a for a in project.get("attempts", ()) if a.get("endpoint") == name and a.get("status") == "generated"]
            if len(rows) == 1:
                artifact = rows[0].get("lean")
    if not artifact:
        return
    artifact_dir = Path(artifact).resolve().parent
    llbc_path = artifact_dir.parent / "contract.llbc"
    if not (artifact_dir / "Funs.lean").is_file() or not (artifact_dir / "Types.lean").is_file() or not llbc_path.is_file():
        return
    try:
        from . import aeneas_module, diverging_calls, funs_claims, reviewed_claims
        crate_ns = re.sub(r"[^A-Za-z0-9_]", "_", package)
        crate_ns = (crate_ns[:1].upper() + crate_ns[1:]) if crate_ns else "Contract"
        elab = aeneas_module.elaborate_single(artifact_dir, crate_ns=crate_ns)
        index = funs_claims.FunsIndex.from_directory(artifact_dir)
        root_path = endpoint.get("closure", {}).get("root", {}).get("path")
        if not root_path:
            return
        try:
            lean_name = index.resolve_fn(root_path)
        except funs_claims.ResolutionError:
            return
        decl = index.decls.get(lean_name)
        if decl is None or not decl.return_ty:
            return
        thm_name = re.sub(r"[^A-Za-z0-9_]", "_", f"conditional_sound_{package}_{name}")
        sdk_binder = elab.binder_header()
        binders = " ".join(f"({p} : {ty})" for p, ty in decl.params)
        full_binders = f"{sdk_binder} {binders}".strip()
        args = " ".join(p for p, _ in decl.params)
        call_expr = f"{decl.lean_name} {args}".strip()
        spec = reviewed_claims._behavioral_projection(decl, full_binders, call_expr)
        if spec is None:
            return
        statement, proof = spec
        candidate = dict(
            name=thm_name,
            prelude=elab.prelude,
            statement=statement,
            proof=proof,
            scope="conditional",
            assumptions=[
                "Conditional extension over derivative translation; helper/codec boundaries remain assumed.",
                "Verified directly over the axiom-free parametric Aeneas SDK elaboration.",
            ],
            coverage="Parametric SDK elaboration check over derivative translation.",
            bindings=dict(
                prelude_sha256=sha256(elab.prelude.encode()).hexdigest(),
                llbc_sha256=digest(llbc_path),
                funs_sha256=digest(artifact_dir / "Funs.lean"),
            ),
        )
        diverging_calls.attach(candidate, llbc_path)
        require(candidate["scope"] == "conditional", "extension must remain conditional")
        yield candidate
    except ERRORS as error:
        if diagnostics is not None:
            diagnostics.append(f"aeneas_module — {error}"[:600])


def specifications(scan, index, plan):
    from . import functional_specs, functional_review
    result = {}
    for record in plan["obligations"]:
        if len(record["entrypoints"]) != 1 or record.get("ai_review", {}).get("status") == "matched":
            continue
        target, = record["entrypoints"]
        endpoint = index[target]
        if endpoint["translation"] == "translated":
            continue
        try:
            spec = functional_specs.propose(scan, target, record, endpoint)
            if spec is not None:
                verdict = functional_review.review(scan, target, record, endpoint, spec)
                require(verdict["status"] in ("supported", "open"), "unrecognized functional review")
                result[target] = dict(spec=spec, review=verdict)
        except ERRORS as error:
            result[target] = dict(spec=None, review=dict(status="open", issues=[str(error)[:600]]))
    return result
