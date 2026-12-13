"""Typed, source-cited success-path projections for unresolved protocol methods.

This independent specification layer consumes the pinned ABI and call graph.
It never copies proposed prose into a predicate or promotes discovery review.
The argument lists are Rust tokens, not executable expressions.
"""
from pathlib import Path

from . import helper_closure, obligations, source_resolution
from .evidence import fingerprint
from .execution import CheckError, require
from .infer import _IDENT, _Unsupported, _spans, _tokens

FORMAT = "srbl-functional-spec-v1"
ASSUMPTIONS = [
    "The endpoint completes successfully.",
    "Calls denote invocation in the cited method. Callee behavior and committed ledger effects remain open.",
]

# Each rule selects one local operation, not a purported complete trace.
_CALLS = {
    "backstop::__constructor": "storage::set_backstop_token",
    "backstop::add_reward": "emissions::add_to_reward_zone",
    "backstop::claim": "emissions::execute_claim",
    "backstop::deposit": "backstop::execute_deposit",
    "backstop::dequeue_withdrawal": "backstop::execute_dequeue_withdrawal",
    "backstop::distribute": "emissions::distribute",
    "backstop::donate": "backstop::execute_donate",
    "backstop::draw": "backstop::execute_draw",
    "backstop::gulp_emissions": "emissions::gulp_emissions",
    "backstop::queue_withdrawal": "backstop::execute_queue_withdrawal",
    "backstop::remove_reward": "emissions::remove_from_reward_zone",
    "pool-factory::deploy": "storage::set_deployed",
    "pool::accept_admin": "storage::get_proposed_admin",
    "pool::bad_debt": "pool::bad_debt",
    "pool::claim": "emissions::execute_claim",
    "pool::del_auction": "auctions::delete_stale_auction",
    "pool::flash_loan": "pool::execute_submit_with_flash_loan",
    "pool::get_reserve": "Reserve::load",
    "pool::get_reserve_emissions": "storage::get_res_emis_data",
    "pool::gulp": "pool::execute_gulp",
    "pool::gulp_emissions": "emissions::gulp_emissions",
    "pool::set_emissions_config": "emissions::set_pool_emissions",
    "pool::set_reserve": "pool::execute_set_reserve",
    "pool::set_status": "pool::execute_set_pool_status",
    "pool::submit": "pool::execute_submit",
    "pool::submit_with_allowance": "pool::execute_submit",
    "pool::update_status": "pool::execute_update_pool_status",
    "contracts::approve": "write_allowance",
    "contracts::burn": "put_total_shares",
    "contracts::burn_from": "put_total_shares",
    "contracts::get_balance": "read_record",
    "contracts::transfer": "receive_balance",
    "contracts::transfer_from": "receive_balance",
    **{"contracts::" + name: "execute_" + name for name in (
        "dep_lp_tokn_amt_out_get_tokn_in", "dep_tokn_amt_in_get_lp_tokns_out",
        "exit_pool", "get_spot_price", "gulp", "init", "join_pool", "swap_exact_amount_in",
        "wdr_tokn_amt_in_get_lp_tokns_out", "wdr_tokn_amt_out_get_lp_tokns_in")},
}


def _arguments(tokens, start):
    """Split argument tokens, including nested tuple and generic types."""
    require(tokens[start] == "(", "missing argument list")
    result, current, expected = [], [], []
    close = {"(": ")", "<": ">", "[": "]"}
    for i in range(start + 1, len(tokens)):
        token = tokens[i]
        if token in (",", ")") and not expected:
            if current:
                result.append(current)
                current = []
            else:
                require(token == ")", "empty argument")
            if token == ")":
                return result, i
        else:
            if token in close:
                expected.append(close[token])
            elif token in close.values():
                require(expected and token == expected.pop(), "malformed arguments")
            current.append(token)
    raise CheckError("incomplete arguments")


def _signature(tokens, name):
    start = tokens.index("fn")
    require(tokens[start + 1] == name, "different local function")
    params, end = _arguments(tokens, start + 2)
    require(all(len(p) >= 3 and p[1] == ":" and _IDENT.fullmatch(p[0]) for p in params),
            "unsupported parameter declaration")
    output = tokens[end + 1:tokens.index("{", end + 1)]
    require(not output or output[0] == "->", "unsupported helper output")
    return dict(inputs=["".join(p[2:]) for p in params], output="".join(output[1:]) or "()")


def _rust_type(abi):
    if isinstance(abi, str):
        return {"address": "Address", "i128": "i128", "string": "String", "u32": "u32"}[abi]
    kind, = abi
    data = abi[kind]
    if kind == "bytes_n":
        return f"BytesN<{data['n']}>"
    if kind == "udt":
        require(_IDENT.fullmatch(data["name"]), "unexpected user type")
        return data["name"]
    if kind == "tuple":
        return "(" + ",".join(map(_rust_type, data["value_types"])) + ")"
    name, field = {"vec": ("Vec", "element_type"), "option": ("Option", "value_type")}[kind]
    return f"{name}<{_rust_type(data[field])}>"


def _check_types(abi, tokens, args, signature, prefix):
    types = {"e": "Env"}
    types.update((p["name"], _rust_type(p["type"])) for p in abi["inputs"])
    output = _rust_type(abi["outputs"][0]) if abi["outputs"] else "()"
    require(len(abi["outputs"]) <= 1 and len(types) == len(abi["inputs"]) + 1 and
            _signature(tokens, abi["name"]) == dict(inputs=list(types.values()), output=output),
            "different endpoint Rust and ABI types")
    # Only the three explicitly identified local bindings can occur among
    # these call arguments. Their initializers are pinned by the source digest.
    locals_ = {"pool_config": ("PoolConfig", "storage::get_pool_config(&e)"),
               "pool_address": ("Address", "e.deployer().with_current_contract(new_salt).deploy_v2("),
               "total": ("i128", "get_total_shares(&e)")}
    for name, (ty, expr) in locals_.items():
        binding = list(_tokens(f"let {name} = {expr}"))
        if any(prefix[i:i+len(binding)] == binding for i in range(len(prefix))):
            require(name not in types, "shadowed ABI argument")
            types[name] = ty
    require(len(args) == len(signature["inputs"]), "different helper arity")
    for arg, ty in zip(args, signature["inputs"]):
        if arg == ["total", "-", "amount"]:
            require(types["total"] == types["amount"] == ty == "i128", "unexpected subtraction types")
        elif arg in (["true"], ["false"]):
            require(ty == "bool", "expected a boolean")
        elif arg[0] == "&":
            require(len(arg) == 2 and ty == "&" + types[arg[1]], "incompatible reference")
        else:
            require((len(arg) == 1 or arg[1:] == [".", "clone", "(", ")"]) and ty == types[arg[0]],
                    "unsupported call argument or type")
    return output


def _projection(target, tokens, start, stop, returned, output):
    if output == "()":
        return dict(kind="unit")
    if target == "pool-factory::deploy":
        require(tokens[start:stop+1] == list(_tokens("storage::set_deployed(&e, &pool_address)"))
                and tokens[-2] == "pool_address", "different deployment binding")
        return dict(kind="call")
    if target == "contracts::get_balance":
        require(tokens[start-3:start] == ["let", "val", "="] and
                tokens[stop+1:-1] == list(_tokens(".get(token).unwrap_optimized(); val.balance"))
                and returned == "Map<Address,Record>" and output == "i128", "different balance projection")
        return dict(kind="field", path=["get", "unwrap_optimized", "balance"], key="token")
    if target == "backstop::gulp_emissions":
        require(tokens[start-7:start] == list(_tokens("let (backstop_emissions, pool_emissions) ="))
                and tokens[-2] == "pool_emissions" and returned == "(i128,i128)" and output == "i128"
                and tokens[stop+1] == ";" and "let" not in tokens[stop+1:], "different tuple projection")
        return dict(kind="tuple", index=1)
    require(returned == output, "different return type")
    if stop != len(tokens)-2:
        require(tokens[start-3:start] == ["let", tokens[-2], "="] and tokens[stop+1] == ";"
                and _IDENT.fullmatch(tokens[-2]) and "let" not in tokens[stop+1:], "different return binding")
    else:
        require(tokens[start-1] in (";", "}", "{"), "expected a direct tail expression")
    return dict(kind="return")


def _derive(target, abi, method, helper_text, first):
    spans = list(_spans(method))
    tokens = [s[0] for s in spans]
    body = tokens.index("{")
    require(tokens[-1] == "}" and not set(tokens[body:]).intersection(
        ("return", "break", "continue", "?", "async")), "unsupported control flow")
    path = _CALLS[target]
    needle = list(_tokens(path)) + ["("]
    matches = [i for i in range(body+1, len(tokens)) if tokens[i:i+len(needle)] == needle]
    require(len(matches) == 1, "expected a unique operation")
    start, = matches
    args, stop = _arguments(tokens, start + len(needle) - 1)
    signature = _signature(list(_tokens(helper_text)), path.split("::")[-1])
    output = _check_types(abi, tokens, args, signature, tokens[body+1:start])

    def line(i):
        return first + method.count("\n", 0, spans[i][1])

    # Claim only direct, unconditional address approvals. Nested authorization
    # (for example a second signer when the spender differs) is outside scope.
    addresses = {p["name"] for p in abi["inputs"] if p["type"] == "address"}
    authorization = []
    level = 0
    for i in range(body+1, start):
        level += (tokens[i] in ("(", "{", "[")) - (tokens[i] in (")", "}", "]"))
        if (not level and tokens[i] in addresses and tokens[i-1] in (";", "{", "}") and
                tokens[i+1:i+6] == [".", "require_auth", "(", ")", ";"]):
            authorization.append(dict(address=tokens[i], line=line(i)))
    require(level == 0 and tokens[start-1] in (";", "=", "{", "}"), "nested operation")
    return dict(signature=signature, call=dict(path=path, args=args, line=line(start)),
                authorization=authorization, result=_projection(target, tokens, start, stop,
                                                               signature["output"], output))


def _build(scan, target, record, endpoint):
    package, name = target.split("::")
    project = scan["packages"][package]
    entries = [e for e in project["endpoints"] if e["name"] == name]
    require(len(entries) == 1, "missing or ambiguous endpoint")
    ep, = entries
    abi, source, graph = ep["abi"], endpoint["source"], endpoint["closure"]
    obligations._check(record)
    obligations._check(graph)
    require(record["intent"] == record["source"] == "inferred" and record["locked"] is False
            and record["status"] == record["ai_review"]["status"] == "open"
            and record["predicate"] is None and not record["assumptions"],
            "only unresolved discovery proposals admit an independent success projection")
    require(record["entrypoints"] == [target] and record["abi"] == {target: abi} and
            fingerprint(abi) == endpoint["abi_sha256"] and source["status"] == "resolved" and
            record["dependencies"]["source_locations"][target] == source and
            record["dependencies"]["rust_sources"][target] == source["source_sha256"] and
            record["dependencies"]["helper_closures"][target] == graph["sha256"] and
            ep["generated_roots"] == [graph["root"]], "different ABI or source evidence")
    bound = source_resolution.resolve(dict(workspace=scan["workspace"], packages={
        package: dict(project=project["project"], endpoints=entries)}))[target]
    require(source_resolution.receipt(bound) == source, "changed method")
    selected = _CALLS[target].split("::")[-1]
    direct = [h for h in graph["helpers"] if graph["root"]["path"] in h["called_by"]
              and h["path"].split("::")[-1] == selected and "::events::" not in h["path"]]
    require(len(direct) == 1, "missing or ambiguous direct helper")
    helper, = direct
    actual = helper_closure._source(Path(scan["workspace"]).resolve(), helper, {})
    text = actual.pop("source")
    require(helper == dict(actual, called_by=helper["called_by"]), "changed helper definition")
    projection = _derive(target, abi, bound["method"], text, source["line"])
    return obligations._seal(dict(format=FORMAT, target=target, abi=abi, source=source, helper=helper,
                                  domain="success", assumptions=ASSUMPTIONS, intent="inferred", proof="open",
                                  review="open", correspondence="open", locked=False, record_sha256=record["sha256"],
                                  closure_sha256=graph["sha256"], **projection))


def propose(scan, target, record, endpoint):
    """Regenerate the candidate from active source, or abstain on unsupported evidence."""
    if not isinstance(target, str) or target not in _CALLS:
        return None
    try:
        return _build(scan, target, record, endpoint)
    except (CheckError, _Unsupported, OSError, TypeError, ValueError, IndexError, KeyError, AttributeError):
        return None


def validate(scan, target, record, endpoint, spec):
    fresh = propose(scan, target, record, endpoint)
    require(fresh is not None and fresh == spec and fingerprint(spec) == fingerprint(fresh),
            "different or unsupported functional specification")
