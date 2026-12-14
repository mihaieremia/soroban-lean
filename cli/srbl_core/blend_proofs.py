"""Parametric source projections for Blend's native Aeneas extractions.

The method and local helper declarations stay intact. SDK declarations in
Aeneas' external templates are interfaces, not proofs. Each external type gets
a distinct nominal handle type, and every external function is a universally
quantified operation, with explicit result premises at the point of use.
"""
from hashlib import sha256
from pathlib import Path
import re

from . import diverging_calls
from .evidence import fingerprint
from .execution import digest, require

_FILES = ("TypesExternal_Template", "Types", "FunsExternal_Template", "Funs")
_HASHES = ("types_external_sha256", "types_sha256", "funs_external_sha256", "funs_sha256")


def _hash(text):
    return sha256(text.encode()).hexdigest()


def _body(text, marker):
    text = text[text.index(marker):]
    return re.sub(r"/--.*?-/", "", text, flags=re.S)


def _interface(types_template, types, funs_template, funs):
    """Elaborate full extracted modules without importing any template axiom."""
    lines = ["""import Aeneas
open Aeneas Aeneas.Std Result ControlFlow Error
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.all false
def Blend.ten : Std.U32 := 10#u32
def Blend.zero : Std.I128 := 0#i128"""]
    # External types may span lines and take type or value parameters, such as
    # Map (K V : Type _) or BytesN (N : Std.Usize). Each becomes a nominal handle.
    for typ in re.finditer(r"^axiom (\S+)((?:\s+\([^()]*\))*)\s*:\s*Type$", types_template, re.M):
        name, params = typ.groups()
        binders = re.findall(r"\(([^()]*)\)", params)
        parsed = [re.fullmatch(r"([A-Za-z_]\w*) : (Type _|[A-Za-z_][\w.]*)", b) for b in binders]
        require(all(parsed), "unsupported external type")
        param = "".join(f" ({m[1]} : {m[2]})" for m in parsed)
        result = " ".join([name, *(m[1] for m in parsed)])
        lines.append(f"inductive {name}{param} where | token : Nat → {result}")
    declared = len(re.findall(r"^axiom \S+", types_template, re.M))
    require(declared == len(lines) - 1, "unsupported external type")
    lines.append(_body(types, "namespace "))
    lines.append(re.search(r"^open \w+$", funs_template, re.M).group())
    lines.append("class SDK where")
    aliases = []
    for index, decl in enumerate(re.finditer(r"^axiom\s+(\S+)(.*?)(?=\n\n|\Z)", funs_template, re.M | re.S)):
        name, signature = decl.groups()
        signature = " ".join(signature.split()).replace("Type _", "Type")
        # Aeneas emits a missing pair of parentheses for this external
        # FnOnce callback. Its expected type is fixed by the native trait.
        if name == "P.Insts.CoreOpsFunctionFnOnceTupleTU.call_once":
            signature = signature.replace(": T → Result U → T → Result U", ": (T → Result U) → T → Result U")
        params = " ".join(re.findall(r"(?:^|\s)[({](\w+) :", signature))
        lines.append(f"  op{index} {signature}")
        # A dotted alias name opens its own namespace prefixes, where an external
        # handle such as soroban_env_common.val.Bool would shadow the root Bool.
        alias = re.sub(r"(?<![\w.])Bool\b", "_root_.Bool", signature)
        aliases.append(f"abbrev {name} [s : SDK] {alias} := @SDK.op{index} s {params}".rstrip())
    lines.extend(aliases)
    # SDK operations are monomorphic in Type, so generated definitions are too.
    lines.extend(["section", "variable [SDK]", _body(funs, "noncomputable section").replace("Type _", "Type"),
                  "end", "end"])
    return "\n".join(lines) + "\n"


_ENV = "soroban_sdk.env.Env"
_ADDR = "soroban_sdk.address.Address"
_SYM = "soroban_sdk.symbol.Symbol"
_STORE = "soroban_sdk.storage"
_VEC = "soroban_sdk.vec.Vec"
_E = _ENV + ".Insts.Soroban_env_commonEnvEnvNever"
_ADDR_FROM = _ADDR + ".Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever"
_DEBUG = "soroban_env_common.val.ConversionError.Insts.CoreFmtDebug"
_UNWRAP = "core.option.Option.Insts.Soroban_sdkUnwrapUnwrapOptimized.unwrap_optimized"


def _into(typ):
    return (f"(soroban_sdk.env.IntoVal.Blanket {_E} (soroban_sdk.env.FromVal.Blanket {_E} "
            f"soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnv{typ}ConversionErrorNever))")


_HEADER = f"∀ [host : SDK] (e : {_ENV})"
_READ = f"(s : {_STORE}.Storage) (k : {_SYM})"
_STORAGE = f"{_ENV}.storage e = ok s"
_PERSIST = f"{_STORE}.Storage.persistent s = ok p"
_INSTANCE = f"{_STORE}.Storage.instance s = ok i"
_P = f"(p : {_STORE}.Persistent)"
_I = f"(i : {_STORE}.Instance)"


def _result(variables, premises, conclusion, unfolds, coverage, *, extra=""):
    statement = _HEADER + " " + variables + ",\n" + " →\n".join([*premises, conclusion])
    hypotheses = [f"h{i}" for i in range(len(premises))]
    names = re.findall(r"\((\w+) :", variables)
    intro = " ".join(["host", "e", *names, *hypotheses])
    rules = ", ".join(["bind_ok", *unfolds, *hypotheses])
    proof = f"by\n  intro {intro}\n  simp only [{rules}]" + extra
    return statement, proof, coverage


def _address(method, helper, key):
    return _result(
        f"{_READ} {_I} (value : {_ADDR})",
        [_STORAGE, _INSTANCE, f"{_SYM}.new e storage.{key} = ok k",
         f"{_STORE}.Instance.get {_DEBUG} {_into('Symbol')} {_ADDR_FROM} i k = ok (some value)",
         f"{_UNWRAP} (some value) = ok value"],
        f"{method} e = ok value", [method, f"storage.{helper}"],
        f"An instance read at {key} that yields an address returns exactly that address on successful unwrap.")


def _list(method, helper, key):
    decoder = f"({_VEC}.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever {_into('Address')} {_ADDR_FROM})"
    return _result(
        f"{_READ} {_P} (lo : Std.U32) (hi : Std.U32) (value : Option ({_VEC} {_ADDR}))",
        [f"{_SYM}.new e storage.{key} = ok k", "storage.LEDGER_THRESHOLD_SHARED = ok lo",
         "storage.LEDGER_BUMP_SHARED = ok hi", _STORAGE, _PERSIST,
         f"{_STORE}.Persistent.get {_DEBUG} {_into('Symbol')} {decoder} p k = ok value"],
        f"{method} e = (Option.elim value\n"
        f"  ({_VEC}.new {_into('Address')} {_ADDR_FROM} e)\n"
        f"  (fun v => do\n"
        f"    {_STORE}.Persistent.extend_ttl {_into('Symbol')} p k lo hi\n"
        f"    ok v))",
        [method, f"storage.{helper}", "storage.get_persistent_default"],
        f"At {key}, absence returns the SDK vector constructor. Presence runs the shared TTL operation "
        "and returns the original vector if it succeeds.", extra="\n  cases value <;> rfl")


def _propose(method):
    return _result(
        f"{_READ} (t : {_STORE}.Temporary) (admin : {_ADDR}) (next : {_ADDR})",
        ["storage.extend_instance e = ok ()", "storage.get_admin e = ok admin",
         _STORAGE, f"{_STORE}.Storage.temporary s = ok t", f"{_SYM}.new e storage.PROPOSED_ADMIN_KEY = ok k"],
        f"{method} e next = (do\n"
        f"  {_ADDR}.require_auth admin\n"
        f"  {_STORE}.Temporary.set {_into('Symbol')} {_into('Address')} t k next\n"
        f"  let days ← Blend.ten * storage.ONE_DAY_LEDGERS\n"
        f"  {_STORE}.Temporary.extend_ttl {_into('Symbol')} t k days days)",
        [method, "storage.set_proposed_admin", "Blend.ten"],
        "After instance extension and retrieval of the administrator, the result sequences that address's "
        "authorization, temporary write of the proposed address, and ten-day TTL operation.")


def _is_pool(method):
    key = "(storage.PoolFactoryDataKey.Contracts addr)"
    into = _into("PoolFactoryDataKey")
    decoder = f"(Bool.Insts.Soroban_env_commonConvertTryFromValEValConversionErrorClause0_Clause0_Error {_E})"
    return _result(
        f"(addr : {_ADDR}) (s : {_STORE}.Storage) {_P} (value : Option Bool)",
        ["storage.extend_instance e = ok ()", f"{_ADDR}.Insts.CoreCloneClone.clone addr = ok addr",
         _STORAGE, _PERSIST, f"{_STORE}.Persistent.get {_DEBUG} {into} {decoder} p {key} = ok value"],
        f"{method} e addr = (Option.elim value\n"
        "  (ok false)\n"
        "  (fun v => do\n"
        "    let lo ← storage.LEDGER_THRESHOLD_USER\n"
        "    let hi ← storage.LEDGER_BUMP_USER\n"
        f"    {_STORE}.Persistent.extend_ttl {into} p {key} lo hi\n"
        "    ok v))",
        [method, "storage.is_deployed"],
        "An absent contract key returns false. A present key runs the user TTL operation and returns the "
        "stored Boolean if it succeeds.", extra="\n  cases value <;> rfl")


def _drop(method, funs):
    # Reuse the two generated trait dictionaries, but choose the actual
    # arguments to push_back independently in the statement.
    push = re.findall(r"soroban_sdk\.vec\.Vec\.push_back (.*?) drop_list \(a,", funs, re.S)
    require(len(push) == 1, "missing drop vector conversion dictionaries")
    dictionaries = " ".join(push[0].split())
    decode = f"(I128.Insts.Soroban_env_commonConvertTryFromValEValErrorClause0_Clause0_Error {_E})"
    return _result(
        f"{_READ} {_P} (lo : Std.U32) (hi : Std.U32) (xs : {_VEC} ({_ADDR} × Std.I128)) "
        f"(addr : {_ADDR}) (emitter : {_ADDR})",
        ["storage.get_drop_list e = ok xs", f"{_SYM}.new e storage.BACKFILL_EMISSIONS_KEY = ok k",
         "storage.LEDGER_THRESHOLD_SHARED = ok lo", "storage.LEDGER_BUMP_SHARED = ok hi", _STORAGE, _PERSIST,
         f"{_STORE}.Persistent.get soroban_env_common.error.Error.Insts.CoreFmtDebug {_into('Symbol')} {decode} p k = ok none",
         f"{_ENV}.current_contract_address e = ok addr", "storage.get_emitter e = ok emitter"],
        f"{method} e = (do\n"
        f"  let updated ← {_VEC}.push_back {dictionaries} xs (addr, Blend.zero)\n"
        "  let client ← blend_contract_sdk.emitter.Client.new e emitter\n"
        "  blend_contract_sdk.emitter.Client.drop client updated)",
        [method, "storage.get_backfill_emissions", "storage.get_persistent_default",
         "storage.get_backfill_emissions.closure.Insts.CoreOpsFunctionFnOnceTupleI128.call_once", "Blend.zero"],
        "When backfill storage is absent, the emitter drop result follows a push of this contract's "
        "address paired with zero to the stored drop list.")


_BUILDERS = {
    "pool::get_admin": (_address, "get_admin", "ADMIN_KEY"),
    "backstop::backstop_token": (_address, "get_backstop_token", "BACKSTOP_TOKEN_KEY"),
    "pool::get_reserve_list": (_list, "get_res_list", "RES_LIST_KEY"),
    "backstop::reward_zone": (_list, "get_reward_zone", "REWARD_ZONE_KEY"),
    "pool::propose_admin": (_propose,),
    "pool-factory::is_pool": (_is_pool,),
    "backstop::drop": (_drop,),
}


def _pin(endpoint, bindings):
    return fingerprint(dict(abi=endpoint["abi_sha256"], source=endpoint["source"], closure=endpoint["closure"],
                            modules={key: bindings[key] for key in _HASHES}))


# Exact module and source pins for the local positive-property trial. A new
# revision needs an independently checked binding before running its Lean.
# Re-pinned after the scan-wide diverging-call rewrite changed the generated
# modules: each root definition is byte-identical to the 13 December trial and
# the theorems replay.
_PINNED = {
    "pool::get_admin": "8e49f665abd43425b9bea2302bda55c7b3e890f17ac36af78d63b61a4daabece",
    "backstop::backstop_token": "c4a60b3d567b232a1fb2045b91d30604114ff82a03b26672d3cb939053819b79",
    "pool::get_reserve_list": "e89305396732206587032a126ac455faedd431788cc46a87d72433e1256ff035",
    "backstop::reward_zone": "c618a74c7598f24d9849c315c4b9d61b8e25acbf8ccc37bbcd99845eba3395be",
    "pool::propose_admin": "6ce18b26f5c366b9ea6f615905ac37c6d8eeb0e353a29005713e2c4f03b51b72",
    "pool-factory::is_pool": "52f2e231b068a0414b89e5eb685604ea04042f1baa06059f7553cfcaba400fea",
    "backstop::drop": "3e49a135bdbb60210b3a55e9e9bfae210700fc45e9141a7ade8869b4970428cf",
}


def _resolve_default(target, graph, funs):
    package, name = target.split("::")
    helper, trait = {
        "reward_zone": ("get_reward_zone", "VecAddress"),
        "get_reserve_list": ("get_res_list", "VecAddress"),
        "drop": ("get_backfill_emissions", "I128"),
    }[name]
    dictionary = f"storage.{helper}.closure.Insts.CoreOpsFunctionFnOnceTuple{trait}"
    require(graph["status"] == "partial" and graph["generated"] == [] and
            graph["unresolved"] == [package + "::storage::get_persistent_default: 1 unresolved calls"],
            "unexpected open static calls")
    normalized = " ".join(funs.split())
    invocation = normalized.split("def storage." + helper + " ", 1)[-1].split("/--", 1)[0]
    require("def " + dictionary + ".call_once " in normalized and
            "call_once := " + dictionary + ".call_once }" in normalized and
            "none => coreopsfunctionFnOnceFTupleVInst.call_once default ()" in normalized and
            "storage.get_persistent_default " in invocation and dictionary + " e s " in invocation,
            "unresolved default closure dictionary")
    return fingerprint(dict(dictionary=dictionary, invocation=invocation, module_sha256=_hash(funs)))


def native(scan, target, endpoint):
    """Bind the unique native extraction of one Blend endpoint and its current sources."""
    package, name = target.split("::")
    project = scan["packages"][package]
    rows = [e for e in project["endpoints"] if e["name"] == name]
    require(len(rows) == 1 and rows[0]["status"] == "translated" and
            fingerprint(rows[0]["abi"]) == endpoint["abi_sha256"], "expected a unique native ABI")
    ep = rows[0]
    graph = endpoint["closure"]
    root = graph["root"]
    evidence = [ev for ev in ep["evidence"] if ev["mode"] == "native"]
    require(len(evidence) == 1 and ep["generated_roots"] == [root], "expected unique Blend dispatcher")
    ev = evidence[0]
    require(ev["rust"] == root["path"] and ev["file"] == root["file"] and ev["line"] == root["line"]
            and not ev["missing_function_ids"] and len(ev["lean"]) == 1,
            "changed extracted Blend method")
    artifact = Path(ev["artifact"]).resolve(strict=True)
    attempts = [a for a in project["attempts"] if a.get("lean") == str(artifact)
                and a["mode"] == "native" and a["status"] == "generated"]
    require(len(attempts) == 1 and artifact.name == "Funs.lean" and
            artifact.parent.parent.parent == Path(project["wasm"]["path"]).parent,
            "unbound native extraction")
    pins = attempts[0]["artifacts"]

    def checked(filename):
        raw = (artifact.parent.parent / filename).read_bytes()
        require(sha256(raw).hexdigest() == pins[filename], "changed Blend extraction")
        return raw

    modules = [checked(f"EndpointScan/{file}.lean").decode() for file in _FILES]
    bindings = dict(zip(_HASHES, map(_hash, modules)))
    bindings["llbc_sha256"] = sha256(checked("contract.llbc")).hexdigest()
    workspace = Path(scan["workspace"]).resolve(strict=True)
    for site in [endpoint["source"], *graph["helpers"]]:
        source = (workspace / site["file"]).resolve(strict=True)
        require(source.is_relative_to(workspace) and digest(source) == site["source_sha256"],
                "changed Blend method or helper source")
    funs = modules[-1]
    method, = ev["lean"]
    namespace, relative = method.split(".", 1)
    require(namespace == package.replace("-", "_") and re.fullmatch(r"[a-zA-Z_]\w*(?:\.\w+)+", method)
            and method.endswith("." + name) and "def " + relative + " " in " ".join(funs.split()),
            "unexpected Lean method")
    return modules, bindings, ev, artifact.parent.parent / "contract.llbc", method


def candidates(scan, target, record, endpoint):
    """Only native methods with their original helper definitions earn source scope."""
    if target not in _BUILDERS or endpoint.get("translation") != "translated":
        return []
    package, name = target.split("::")
    modules, bindings, ev, llbc, method = native(scan, target, endpoint)
    require(_pin(endpoint, bindings) == _PINNED[target], "no pinned binding for this Blend revision")
    diverging_calls.bind(bindings, llbc)
    graph = endpoint["closure"]
    funs = modules[-1]
    builder, *args = _BUILDERS[target]
    if builder in (_drop, _list):
        require(ev["unresolved_calls"] == 1, "unexpected call count")
        bindings["resolved_call_sha256"] = _resolve_default(target, graph, funs)
    else:
        require(graph["status"] == "complete" and not ev["unresolved_calls"], "unresolved helper call")
    if builder is _drop:
        args.append(funs)
    statement, proof, coverage = builder(method, *args)
    prelude = _interface(*modules)
    bindings["prelude_sha256"] = _hash(prelude)
    assumptions = diverging_calls.evidence(llbc).get("assumptions", []) + [
        "Uses the native Aeneas Result translation with the extraction-only ethnum compatibility patch.",
        "External types use distinct nominal handles. The theorem quantifies over SDK operations "
        "and assumes only the successful call results in the statement.",
        "This result equation does not establish physical ledger changes, host behavior or Wasm correspondence.",
    ]
    if builder is _is_pool:
        assumptions.append("The external core FnOnce callback uses the function argument type required by its "
                           "trait, correcting missing parentheses in the generated external template.")
    return [dict(name="Blend." + name, statement=statement, proof=proof, coverage=coverage, scope="source",
                 assumptions=assumptions, prelude=prelude, bindings=bindings)]
