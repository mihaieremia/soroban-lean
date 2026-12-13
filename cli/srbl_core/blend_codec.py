"""Conditional projections of Blend methods with opaque local SDK codecs.

Keep the generated method, helper bodies and conversion dictionaries intact.
An abstract codec law is not a proof of a macro-generated Rust conversion.
"""
from pathlib import Path

from . import blend_proofs
from .execution import digest, require


def interface(types_template, types, funs_template, funs):
    """Reuse the parametric SDK interface and add nominal Map and BytesN types."""
    extra = []
    for name, signature, args in (
        ("soroban_sdk.map.Map", "(K : Type _) (V : Type _)", "K V"),
        ("soroban_sdk.bytes.BytesN", "(N : Std.Usize)", "N"),
    ):
        declaration = f"axiom {name} {signature} : Type\n"
        if declaration in types_template:
            types_template = types_template.replace(declaration, "")
            extra.append(f"inductive {name} {signature} where | token : Nat → {name} {args}")
    text = blend_proofs._interface(types_template, types, funs_template, funs)
    if extra:
        pos = text.index("namespace ")
        text = text[:pos] + "\n".join(extra) + "\n" + text[pos:]
    return text


# Reviewed module, ABI and original Rust dependency pins for the Blend revision.
_PINS = {
    "backstop::user_balance": "5e4eb6b232f4465e2df5940ce297d168242ded20212de379b8ad7dcb9915d039",
    "backstop::pool_data": "476108b37e5e4eafd8497d39d3f344f93d905ca7e0bff548a71397c88f3bbe8d",
    "pool::cancel_set_reserve": "f6ed565b10cb062b1f1e99be7c51d8108e610aafe35ccdefd2606748aaa3cf2c",
    "pool::get_config": "3d8f502c98cae17ab3f6a479dcc74fd93401630ccc0806bc679f863805cbe49e",
    "pool::get_positions": "15c7b30894dc17919ce39a5384e80972aba4cf2c9c1ef2979916c6e4bd278abc",
    "pool::update_status": "2ec8cb3640aaa659cf143a88588f952cdb7e25ef237281d74a5218678dbabab6",
    "pool::set_status": "35fbea8247234ce7183c274ef91bd031298269037cff9147729737721a0cd14a",
    "pool::get_reserve_emissions": "38a9fa45bf43e6804be064ed7154ff6dc08cddff22381c5d4f1ac856f15beade",
    "pool::get_user_emissions": "b3cb3a23a54346824af9cb1d9ae10e31fc52f31f9045370701522a3312d93c52",
    "pool::get_auction": "a68231e04f16af262280668d4eb6336f6c87491cf7dd9b43416a2ce84ddd1762",
    "pool-factory::__constructor": "267b5bf31014ca2eddfb126cd71d77ed0c289a85f25ef7529e62386f9910bed7",
}


def _checked_modules(scan, target, endpoint):
    package, name = target.split("::")
    project = scan["packages"][package]
    attempts = [a for a in project["attempts"] if a["mode"] == "codec"
                and a["endpoint"] == name and a["status"] == "generated"]
    require(len(attempts) == 1 and target in _PINS, "missing or ambiguous Blend codec extraction")
    attempt, = attempts
    artifact = Path(attempt["lean"]).resolve(strict=True)
    require(artifact.name == "Funs.lean" and artifact.parent.name == "EndpointScan" and
            artifact.parent.parent.parent == Path(project["wasm"]["path"]).resolve().parent,
            "unexpected Blend codec artifact")
    modules = []
    for file in blend_proofs._FILES:
        raw = (artifact.parent / (file + ".lean")).read_bytes().decode()
        require(blend_proofs._hash(raw) == attempt["artifacts"]["EndpointScan/" + file + ".lean"],
                "changed Blend codec module")
        modules.append(raw)
    bindings = dict(zip(blend_proofs._HASHES, map(blend_proofs._hash, modules)))
    require(blend_proofs._pin(endpoint, bindings) == _PINS[target], "different Blend codec binding")
    workspace = Path(scan["workspace"]).resolve()
    for location in [endpoint["source"], *endpoint["closure"]["helpers"]]:
        source = workspace / location["file"]
        require(source == source.resolve(strict=True) and source.is_relative_to(workspace)
                and digest(source) == location["source_sha256"], "changed Blend method or helper")
    return modules, bindings


def prepare(scan, target, endpoint):
    """Render the complete pinned Aeneas modules and a typed codec law interface."""
    from . import typed_codec
    modules, bindings = _checked_modules(scan, target, endpoint)
    law = typed_codec.bind(scan, target, endpoint)
    require(law["bindings"]["funs_sha256"] == bindings["funs_sha256"], "different codec definition")
    bindings.update(law["bindings"])
    prelude = interface(*modules) + "\n" + law["prelude"] + "\n"
    bindings["prelude_sha256"] = blend_proofs._hash(prelude)
    assumptions = [
        "Conditional Blend extraction with the ethnum compatibility adjustment. "
        "SDK operations are abstract. The result equation does not establish concrete ledger effects.",
        *law["assumptions"],
    ]
    return dict(prelude=prelude, assumptions=assumptions, bindings=bindings)


_ADDR = "soroban_sdk.address.Address"
_ENV = "soroban_sdk.env.Env"
_VAL = "soroban_env_common.val.Val"
_SYMBOL = "soroban_sdk.symbol.Symbol"
_STORE = "soroban_sdk.storage"
_TF = ".Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever"
_ROOT = "contract.PoolContract.Insts.PoolContractPool."
_READS = {
    "pool::get_config": ("storage.PoolConfig", "get_pool_config"),
    "pool::get_positions": ("pool.user.Positions", "get_user_positions"),
    "pool::get_reserve_emissions": ("storage.ReserveEmissionData", "get_res_emis_data"),
    "pool::get_user_emissions": ("storage.UserEmissionData", "get_user_emissions"),
    "backstop::user_balance": ("backstop.user.UserBalance", "get_user_balance"),
}
_STATUS = {"pool::set_status", "pool::update_status"}
_CANCEL = "pool::cancel_set_reserve"


def _read(typ, e="e"):
    decoder = typ + _TF
    raw = "(codec.encode value)"
    attempt = f"{decoder}.try_from_val {e} {raw}"
    premises = [f"{attempt} = ok (.Ok value)"]
    return decoder, premises, f"(∀ x, {attempt} = ok (.Ok x) → codec.decode {raw} = some x → "


def _getter(target, method):
    typ, helper = _READS[target]
    decoder, premises, lift = _read(typ)
    variables = [f"(s : {_STORE}.Storage)", f"(value : {typ})", f"(codec : SrblCodec.Codec {typ} {_VAL})"]
    calls = [f"{_ENV}.storage e = ok s"]
    via = [method, "storage." + helper]
    if target == "pool::get_config":
        variables.extend([f"(i : {_STORE}.Instance)", f"(k : {_SYMBOL})"])
        calls.extend([f"{_STORE}.Storage.instance s = ok i", f"{_SYMBOL}.new e storage.POOL_CONFIG_KEY = ok k",
                      f"{blend_proofs._UNWRAP} (some value) = ok value"])
        get = (f"{_STORE}.Instance.get {blend_proofs._DEBUG} {blend_proofs._into('Symbol')} "
               f"{decoder} i k")
        premises.append(lift + f"{get} = ok (some x))")
        goal = f"{method} e = ok value"
        coverage = "The decoded instance pool configuration is returned on successful unwrap."
    else:
        user = target != "pool::get_reserve_emissions"
        balance = target == "backstop::user_balance"
        option = target.endswith("_emissions")
        threshold = "USER" if user else "SHARED"
        variables.extend([f"(p : {_STORE}.Persistent)", "(lo : Std.U32)", "(hi : Std.U32)"])
        calls.extend([f"{_STORE}.Storage.persistent s = ok p",
                      f"storage.LEDGER_THRESHOLD_{threshold} = ok lo", f"storage.LEDGER_BUMP_{threshold} = ok hi"])
        inputs = (["poolId"] if balance else []) + (["user"] if user else [])
        for arg in inputs:
            variables.append(f"({arg} : {_ADDR})")
            calls.append(f"{_ADDR}.Insts.CoreCloneClone.clone {arg} = ok {arg}")
        if option:
            inputs.append("idx")
            variables.append("(idx : Std.U32)")
            decoder = ("(core.option.Option.Insts.Soroban_env_commonConvertTryFromValEValClause1_ErrorClause0_Clause0_Error "
                       f"{blend_proofs._E} {decoder})")
        key = {
            "backstop::user_balance": "(storage.BackstopDataKey.UserBalance { pool := poolId, user := user })",
            "pool::get_positions": "(storage.PoolDataKey.Positions user)",
            "pool::get_reserve_emissions": "(storage.PoolDataKey.EmisData idx)",
            "pool::get_user_emissions": "(storage.PoolDataKey.UserEmis { user := user, reserve_id := idx })",
        }[target]
        into = blend_proofs._into("BackstopDataKey" if balance else "PoolDataKey")
        get = f"{_STORE}.Persistent.get {decoder}.corefmtDebugInst {into} {decoder} p {key}"
        vx, stored = ("(some x)", "(some value)") if option else ("x", "value")
        premises.append(lift + f"{get} = ok (some {vx}))")
        via.append("storage.get_persistent_default")
        goal = (f"{method} e {' '.join(inputs)} = (do\n"
                f"    {_STORE}.Persistent.extend_ttl {into} p {key} lo hi\n"
                f"    ok {stored})")
        coverage = ("For an existing, successfully decoded entry, the result sequences the selected key's "
                    f"{threshold.lower()} TTL request and returns its original value on success.")
    if target == "pool::get_config":
        missing = f"{blend_proofs._UNWRAP} none"
        lhs = f"{method} e"
    else:
        lhs = f"{method} e {' '.join(inputs)}"
        if balance:
            missing = (f"(do\n    let v ← soroban_sdk.vec.Vec.new {blend_proofs._into('Q4W')} "
                       f"backstop.user.Q4W{_TF} e\n    ok {{ shares := Blend.zero, q4w := v }})")
        elif option:
            missing = "ok none"
        else:
            missing = "pool.user.Positions.env_default e"
    coverage += {
        "pool::get_config": " On absence the result is the SDK unwrap of none.",
        "backstop::user_balance": " Absence builds zero shares and a new withdrawal vector.",
        "pool::get_positions": " Absence returns the positions default for this environment.",
    }.get(target, " Absence returns none.")
    header = f"∀ [host : SDK] (e : {_ENV}) " + " ".join(variables)
    hit = " →\n".join([*premises, goal])
    statement = (header + ",\n" + " →\n".join(calls) + f" →\n(({hit}) ∧\n"
                 f" ({get} = ok none → {lhs} = {missing}))")
    intro = ["host", "e", *[v.split()[0][1:] for v in variables]]
    names = [f"h{i}" for i in range(len(calls))]
    rules = ", ".join(["bind_ok", *via, *names, "hread"])
    proof = ("by\n  intro " + " ".join(intro + names) + "\n  constructor\n"
             "  · intro hdecode hlift\n"
             "    have hread := hlift value hdecode (codec.roundtrip value)\n"
             f"    simp only [{rules}]\n"
             "  · intro hread\n"
             f"    simp only [{rules}] <;> rfl")
    return statement, proof, coverage


def _cancel(method):
    return blend_proofs._result(
        f"(s : {_STORE}.Storage) (t : {_STORE}.Temporary) (admin : {_ADDR}) (asset : {_ADDR})",
        ["storage.extend_instance e = ok ()", "storage.get_admin e = ok admin",
         f"{_ADDR}.Insts.CoreCloneClone.clone asset = ok asset", f"{_ENV}.storage e = ok s",
         f"{_STORE}.Storage.temporary s = ok t"],
        f"{method} e asset = (do\n"
        f"    {_ADDR}.require_auth admin\n"
        f"    {_STORE}.Temporary.remove {blend_proofs._into('PoolDataKey')} t (storage.PoolDataKey.ResInit asset)\n"
        "    events.PoolEvents.cancel_set_reserve e admin asset)",
        [method, "pool.config.execute_cancel_queued_set_reserve", "storage.del_queued_reserve_set"],
        "After instance extension and retrieval of the administrator, the result sequences authorization, "
        "removal of the queued initialization key for this asset, and event emission.")


def _status(target, method):
    update = target == "pool::update_status"
    admin = "" if update else f" (admin : {_ADDR})"
    args = (f"(cfg : storage.PoolConfig) (peer : {_ADDR}) (here : {_ADDR})"
            " (client : dependencies.backstop.Client) (data : dependencies.backstop.PoolBackstopData)"
            f" (s : {_STORE}.Storage) (i : {_STORE}.Instance) (k : {_SYMBOL})" + admin)
    premises = ["storage.extend_instance e = ok ()"]
    if not update:
        premises.extend(["storage.get_admin e = ok admin", f"{_ADDR}.require_auth admin = ok ()"])
    premises.extend([
        "storage.get_pool_config e = ok cfg", "storage.get_backstop e = ok peer",
        "dependencies.backstop.Client.new e peer = ok client",
        f"{_ENV}.current_contract_address e = ok here",
        "dependencies.backstop.Client.pool_data { client with _phantom := () } here = ok data",
        f"{_ENV}.storage e = ok s", f"{_STORE}.Storage.instance s = ok i",
        f"{_SYMBOL}.new e storage.POOL_CONFIG_KEY = ok k",
    ])
    if update:
        args += " (threshold : Std.I128)"
        premises.extend(["cfg.status = 2#u32", "pool.status.calc_pool_backstop_threshold data = ok threshold",
                         "data.q4w_pct ≥ 7500000#i128"])
        body = "pool.status.execute_update_pool_status"
        lhs = f"{method} e"
        result = "events.PoolEvents.set_status e 5#u32\n    ok (5#u32)"
        status = "5#u32"
        coverage = ("With status 2 and a backstop withdrawal percentage at least 7500000, the result "
                    "sequences storing the same configuration at status 5, emitting that status and returning 5.")
    else:
        body = "pool.status.execute_set_pool_status"
        lhs = f"{method} e 4#u32"
        result = "events.PoolEvents.set_status_admin e admin 4#u32"
        status = "4#u32"
        coverage = ("For an authorized administrator requesting status 4, the result sequences the instance "
                    "write preserving the other pool fields and an event for the administrator and status 4.")
    goal = (f"{lhs} = (do\n"
            f"    {_STORE}.Instance.set {blend_proofs._into('Symbol')} {blend_proofs._into('PoolConfig')} "
            f"i k {{ cfg with status := {status} }}\n    {result})")
    statement, proof, _ = blend_proofs._result(args, premises, goal, [method, body, "storage.set_pool_config"], coverage)
    if update:
        proof += ("\n  by_cases h : threshold < constants.SCALAR_7 <;> "
                  "simp only [h, ite_true, ite_false, bind_ok, bind_assoc_eq, Std.bind_assoc]")
    else:
        proof += "\n  simp only [bind_assoc_eq, Std.bind_assoc, bind_ok]"
    proof += "\n  all_goals split <;> first | contradiction | simp only [bind_ok, bind_tc_ok]"
    return statement, proof, coverage


def candidates(scan, target, record, endpoint):
    if target not in {*_READS, *_STATUS, _CANCEL} or "codec_translation" not in endpoint:
        return []
    require(record["entrypoints"] == [target], "different Blend codec record")
    template = prepare(scan, target, endpoint)
    method = endpoint["codec_translation"]["lean"]
    if target in _READS:
        statement, proof, coverage = _getter(target, method)
    elif target in _STATUS:
        statement, proof, coverage = _status(target, method)
        # Keep literal range proof terms out of frozen types. Lean may otherwise
        # generate different auxiliary names in a def and a theorem.
        constants = []
        for lit, name, typ in [("2#u32", "two", "U32"), ("4#u32", "four", "U32"),
                               ("5#u32", "five", "U32"), ("7500000#i128", "limit", "I128")]:
            if lit in statement:
                key = "BlendCodec." + name
                constants.append(key)
                template["prelude"] += f"def {key} : Std.{typ} := {lit}\n"
                statement = statement.replace(lit, key)
        template["bindings"]["prelude_sha256"] = blend_proofs._hash(template["prelude"])
        proof = proof.replace("  intro ", "  unfold " + " ".join(constants) + "\n  intro ", 1)
    else:
        statement, proof, coverage = _cancel(method)
    from . import reviewed_claims
    for model in reviewed_claims.models(record, endpoint):
        fields = {k: model[k] for k in ("statement", "assumptions", "scope", "coverage", "bindings")}
        template["bindings"]["frozen_model_sha256"] = reviewed_claims.freeze(record, endpoint, **fields)["sha256"]
        template["assumptions"].append("The model link identifies the overlapping projection only. Neither "
                                       "ledger-state preservation nor full model refinement follows.")
    return [dict(template, name="BlendCodec." + target.split("::")[-1], scope="conditional",
                 statement=statement, proof=proof, coverage=coverage)]
