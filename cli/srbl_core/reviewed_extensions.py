"""Generate conditional checks without replacing any frozen source or model claim."""
from importlib import import_module

from .execution import require
from .pipeline import ERRORS


def _modules(target, endpoint):
    package, name = target.split("::")
    if endpoint["translation"] == "translated":
        return ()
    if target in {"pool-factory::deploy", "backstop::__constructor"}:
        return ("unit_recovery",)
    if target == "pool::accept_admin":
        return ("enum_recovery",)
    if target == "factory::init":
        return ("comet_bridge",)
    if package in ("pool", "pool-factory", "backstop"):
        if "codec_translation" in endpoint:
            return ("blend_codec", "blend_bridge")
        if "boundary_translation" in endpoint:
            return ("blend_helpers", "blend_bridge", "blend_calls")
    if package in ("factory", "contracts"):
        if "codec_translation" in endpoint:
            return ("comet_codec", "comet_bridge")
        if "boundary_translation" in endpoint:
            return ("comet_helpers", "comet_bridge", "comet_calls")
    return ()


def candidates(scan, target, record, endpoint, *, diagnostics=None):
    """Use only the trusted binders for this artifact family. Never accept Lean from the plan."""
    for module in _modules(target, endpoint):
        builder = import_module("." + module, __package__).candidates
        try:
            for candidate in builder(scan, target, record, endpoint):
                require(candidate["scope"] == "conditional", "extension must remain conditional")
                yield candidate
        except ERRORS as error:
            if diagnostics is not None:
                diagnostics.append(f"{module} — {error}"[:600])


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
