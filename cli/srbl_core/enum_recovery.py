"""Recheck Blend accept_admin after restoring the nonreturning SDK panic edge.

The original LLBC has an empty Some arm and a terminal SDK panic in the
fallback. Aeneas attempts to continue from both variants and loses the
Some refinement. This binding uses the checked Never-call recovery in a
temporary copy. It cannot grant native translation credit.
"""
from pathlib import Path

from . import blend_proofs as b, unit_recovery
from . import diverging_calls
from .evidence import fingerprint
from .execution import digest, require
from .extraction import source_inventory

_TARGET = "pool::accept_admin"
_SELECTOR = "{impl pool::contract::Pool for _}::accept_admin"
_METHOD = "contract.PoolContract.Insts.PoolContractPool.accept_admin"
# Pin the ABI, exact Rust method, helper graph, and all four generated modules.
_ENDPOINT = "fffcae25b9fb0363050cb52766747c67a417210a8ab8725ca39284397e887d88"
_MODULES = "302356afebfe032a381c0cc198bced197eeb46da647373fec2856e21619e176b"


def _attempt(project):
    choices = [a for a in project["attempts"] if a.get("mode") == "native"
               and a.get("endpoint") == "accept_admin" and a.get("selector") == _SELECTOR
               and a.get("status") == "failed"]
    require(len(choices) == 1, "need one original accept_admin body attempt")
    attempt, = choices
    stage = attempt["stages"][-1]
    require(stage["stage"] == "aeneas" and stage["status"] == "failed" and
            any("Not allowed to expand enumerations with several variants" in s
                for s in stage.get("diagnostics", [])), "expected enum expansion failure")
    flags = attempt["flags"]["charon"]
    require(flags.count("--dest-file") == flags.count("--start-from") == 1 and
            flags[flags.index("--start-from")+1] == _SELECTOR, "wrong Charon method selector")
    path = Path(flags[flags.index("--dest-file")+1])
    pin = attempt["artifacts"]["contract.llbc"]
    require(path.name == "contract.llbc" and path.resolve(strict=True) == path and
            path.parent.parent == Path(project["wasm"]["path"]).resolve().parent and digest(path) == pin,
            "changed original accept_admin LLBC")
    diverging_calls.recorded(path)
    return path, pin


def _check_calls(functions, closure):
    roots = [f for f in functions if f["path"] == closure["root"]["path"] and f["local"]]
    require(len(roots) == 1, "ambiguous accept_admin body")
    root, = roots
    require(root["body_available"] and not root["unresolved_calls"] and
            all(root[k] == closure["root"][k] for k in ("file", "line")), "changed accept_admin span")
    by_id = {f["id"]: f for f in functions}
    calls = [by_id[i] for i in root["calls"]]
    helpers = {h["path"]: h for h in closure["helpers"]}
    require(len(calls) == len(helpers) + 2 and {f["path"] for f in calls if f["local"]} == helpers.keys()
            and {f["path"] for f in calls if not f["local"]} ==
            {"soroban_sdk::env::panic_with_error", "soroban_sdk::address::require_auth"},
            "unexpected accept_admin direct calls")
    for f in calls:
        if f["local"]:
            require(f["body_available"] and not f["unresolved_calls"] and
                    all(f[k] == helpers[f["path"]][k] for k in ("file", "span")),
                    "missing or changed accept_admin helper")


def _property():
    return b._result(
        f"{b._READ} {b._I} (t : {b._STORE}.Temporary) (prop : Option {b._ADDR}) "
        f"(adminKey : {b._SYM}) (current : {b._ADDR})",
        ["storage.extend_instance e = ok ()", b._STORAGE, b._INSTANCE,
         f"{b._STORE}.Storage.temporary s = ok t", f"{b._SYM}.new e storage.PROPOSED_ADMIN_KEY = ok k",
         f"{b._STORE}.Temporary.get {b._DEBUG} {b._into('Symbol')} {b._ADDR_FROM} t k = ok prop",
         f"{b._SYM}.new e storage.ADMIN_KEY = ok adminKey", "storage.get_admin e = ok current"],
        f"""{_METHOD} e = Option.elim prop
      (do
        let _ ← soroban_sdk.env.Env.panic_with_error (core.convert.IntoFrom
          soroban_env_common.error.Error.Insts.CoreConvertFromPoolError) e errors.PoolError.BadRequest
        fail panic)
      (fun a => do
        soroban_sdk.address.Address.require_auth a
        soroban_sdk.storage.Instance.set {b._into('Symbol')} {b._into('Address')} i adminKey a
        events.PoolEvents.set_admin e current a)""",
        [_METHOD, "storage.get_proposed_admin", "storage.set_admin"],
        "Given successful instance extension and the stated storage reads, an absent proposal "
        "selects BadRequest. A present proposal sequences its authorization, the instance admin "
        "write and the event helper with the current and proposed addresses.",
        extra="\n  cases prop <;> rfl")


def candidates(scan, target, record, endpoint):
    if target != _TARGET:
        return []
    require(record["entrypoints"] == [target] and fingerprint(endpoint) == _ENDPOINT,
            "unrecognized accept_admin source or helper graph")
    project = scan["packages"]["pool"]
    rows = [e for e in project["endpoints"] if e["name"] == "accept_admin"]
    closure = endpoint["closure"]
    require(len(rows) == 1 and rows[0]["status"] == "adapter_required" and
            rows[0]["generated_roots"] == [closure["root"]] and rows[0]["abi"] == record["abi"][target] and
            fingerprint(rows[0]["abi"]) == endpoint["abi_sha256"], "changed accept_admin dispatcher or ABI")
    root = Path(scan["workspace"]).resolve(strict=True)
    for site in [endpoint["source"], *closure["helpers"]]:
        source = root / site["file"]
        require(source.resolve(strict=True) == source and source.is_relative_to(root) and
                digest(source) == site["source_sha256"], "changed accept_admin source")
    path, pin = _attempt(project)
    _check_calls(source_inventory(path, scan_metadata=True), closure)
    modules, bindings = unit_recovery.generate(path, pin)
    require(fingerprint(modules) == bindings["modules_sha256"] == _MODULES, "changed accept_admin generation")
    prelude = b._interface(*(modules[f + ".lean"] for f in b._FILES))
    statement, proof, coverage = _property()
    bindings.update(prelude_sha256=b._hash(prelude), method_sha256=endpoint["source"]["method_sha256"],
                    closure_sha256=closure["sha256"])
    return [dict(name="Blend.accept_admin", statement=statement, proof=proof, coverage=coverage,
                 prelude=prelude, bindings=bindings, scope="conditional", assumptions=[
                     "The generated method uses a fresh LLBC copy with a Panic successor appended after "
                     "the original terminal panic_with_error call returning Never.",
                     "The SDK cannot normally return from that call. The added successor and extraction-only "
                     "ethnum adjustment require separate correspondence checks.",
                     "The Lean equation quantifies over SDK operations under explicit successful call "
                     "premises. It does not prove physical ledger changes, emitted events or Wasm execution.",
                 ])]
