"""Independent, revision-specific review of typed successful-call observations.

Do not import the proposer or call its validator. Pin the reviewed method files,
reconstruct the Wasm ABI and dispatched LLBC edge, then check the selected call
and authorization expressions against Rust. A supported observation grants no
intent, implementation or Lean proof credit.
"""
from functools import lru_cache
from pathlib import Path
import subprocess

from . import diverging_calls, extraction, helper_closure, obligations, source_resolution
from .evidence import fingerprint
from .execution import CheckError, digest, require
from .infer import _spans, _tokens, _Unsupported
from .scan import scan_dispatched_roots


# Successful paths and return projections were inspected in these revisions.
# Control-flow changes require fresh review, even if a call text still matches.
_FILES = {
    "backstop/src/contract.rs": "28d424ca493752f2030037a7f4bb61f20d36f3db5e8b9fa316a7957a1081fbaa",
    "pool-factory/src/pool_factory.rs": "dbe9b903be4f48f330211dda188a400748193daeb2e23b5e845d279455957cb9",
    "pool/src/contract.rs": "aaa678aa4be3b957fdd2b50af4584e2be3f1a236c903bd46d7c086e82d4fca89",
    "contracts/src/c_pool/comet.rs": "2243f319d8e9c60bb1639d90d1ea0d77631ebcf5d44dd34c5d4e536c39f90ac9",
}

# Rust call, result flow and ABI arguments authorized unconditionally before it.
# Only the spender is unconditional in submit. The proposed admin in accept_admin
# is read from storage, so it is outside this ABI-address observation.
_CASES = {
    "backstop::__constructor": ("storage::set_backstop_token", "unit", ""),
    "backstop::add_reward": ("emissions::add_to_reward_zone", "unit", ""),
    "backstop::claim": ("emissions::execute_claim", "return", "from"),
    "backstop::deposit": ("backstop::execute_deposit", "return", "from"),
    "backstop::dequeue_withdrawal": ("backstop::execute_dequeue_withdrawal", "unit", "from"),
    "backstop::distribute": ("emissions::distribute", "return", ""),
    "backstop::donate": ("backstop::execute_donate", "unit", "from pool_address"),
    "backstop::draw": ("backstop::execute_draw", "unit", "pool_address"),
    "backstop::gulp_emissions": ("emissions::gulp_emissions", "tuple", "pool"),
    "backstop::queue_withdrawal": ("backstop::execute_queue_withdrawal", "return", "from"),
    "backstop::remove_reward": ("emissions::remove_from_reward_zone", "unit", ""),
    "pool-factory::deploy": ("storage::set_deployed", "call", "admin"),
    "pool::accept_admin": ("storage::get_proposed_admin", "unit", ""),
    "pool::bad_debt": ("pool::bad_debt", "unit", ""),
    "pool::claim": ("emissions::execute_claim", "return", "from"),
    "pool::del_auction": ("auctions::delete_stale_auction", "unit", ""),
    "pool::flash_loan": ("pool::execute_submit_with_flash_loan", "return", "from"),
    "pool::get_reserve": ("Reserve::load", "return", ""),
    "pool::get_reserve_emissions": ("storage::get_res_emis_data", "return", ""),
    "pool::gulp": ("pool::execute_gulp", "return", ""),
    "pool::gulp_emissions": ("emissions::gulp_emissions", "return", ""),
    "pool::set_emissions_config": ("emissions::set_pool_emissions", "unit", ""),
    "pool::set_reserve": ("pool::execute_set_reserve", "return", ""),
    "pool::set_status": ("pool::execute_set_pool_status", "unit", ""),
    "pool::submit": ("pool::execute_submit", "return", "spender"),
    "pool::submit_with_allowance": ("pool::execute_submit", "return", "spender"),
    "pool::update_status": ("pool::execute_update_pool_status", "return", ""),
    "contracts::approve": ("write_allowance", "unit", "from"),
    "contracts::burn": ("put_total_shares", "unit", "from"),
    "contracts::burn_from": ("put_total_shares", "unit", "spender"),
    "contracts::get_balance": ("read_record", "field", ""),
    "contracts::get_spot_price": ("execute_get_spot_price", "return", ""),
    "contracts::gulp": ("execute_gulp", "unit", ""),
    "contracts::init": ("execute_init", "unit", "controller"),
    "contracts::transfer": ("receive_balance", "unit", "from"),
    "contracts::transfer_from": ("receive_balance", "unit", "spender"),
}
for _name in ("dep_lp_tokn_amt_out_get_tokn_in", "dep_tokn_amt_in_get_lp_tokns_out",
              "exit_pool", "join_pool", "swap_exact_amount_in", "wdr_tokn_amt_in_get_lp_tokns_out",
              "wdr_tokn_amt_out_get_lp_tokns_in"):
    _CASES["contracts::" + _name] = ("execute_" + _name, "unit" if _name in ("exit_pool", "join_pool")
                                    else "return", "user")

_ASSUMPTIONS = [
    "The endpoint completes successfully.",
    "Calls denote invocation in the cited method. Callee behavior and committed ledger effects remain open.",
]


def _one(items, reason):
    rows = list(items)
    require(len(rows) == 1, reason)
    return rows[0]


@lru_cache(maxsize=6)
def _inventory(wasm, wasm_pin, charon, charon_pin):
    # The caller checks file digests even on cache hits. Only parsed compiler
    # artifacts are cached. The Rust text is always read again.
    abi = extraction.inventory(wasm)
    rows = extraction.source_inventory(charon, scan_metadata=True)
    require(digest(wasm) == wasm_pin and digest(charon) == charon_pin, "compiler artifacts changed")
    functions = {row["id"]: row for row in rows}
    require(len(functions) == len(rows), "duplicate LLBC identity")
    return abi, functions


def _evidence(scan, target, endpoint):
    package, name = target.split("::")
    project = scan["packages"][package]
    wasm = Path(project["wasm"]["path"]).resolve(strict=True)
    candidates = []
    for attempt in project["attempts"]:
        if attempt.get("mode") != "native" or not attempt.get("artifacts", {}).get("contract.llbc"):
            continue
        flags = attempt["flags"]["charon"]
        if not {"--start-from", "--opaque", "--include"}.intersection(flags):
            candidates.append((Path(flags[flags.index("--dest-file") + 1]), attempt["artifacts"]["contract.llbc"]))
    llbc, pin = _one(candidates, "missing or ambiguous full native LLBC")
    require(llbc.name == "contract.llbc" and llbc.resolve(strict=True) == llbc and
            llbc.parent.parent == wasm.parent and digest(llbc) == pin and digest(wasm) == project["wasm"]["sha256"],
            "unbound compiler artifacts")
    diverging_calls.recorded(llbc)
    abi, functions = _inventory(wasm, project["wasm"]["sha256"], llbc, pin)
    require(abi == [e["abi"] for e in project["endpoints"]], "Wasm inventory differs")
    ep = _one((e for e in project["endpoints"] if e["name"] == name), "different endpoint inventory")
    require(ep["abi"]["name"] == name and endpoint["abi_sha256"] == fingerprint(ep["abi"]), "ABI changed")
    root = Path(scan["workspace"]).resolve(strict=True)
    method = source_resolution.resolve(dict(workspace=str(root), packages={
        package: dict(project=project["project"], endpoints=[ep])}))[target]
    source = endpoint["source"]
    require(source_resolution.receipt(method) == source and method["status"] == "resolved" and
            method["evidence"] == "charon" and _FILES.get(method["file"]) == method["source_sha256"],
            "method outside the independently reviewed revision")
    actual = helper_closure._endpoint(root, ep, functions, True, {})
    require(actual["root"] and helper_closure.receipt(actual) == endpoint["closure"],
            "helper graph or source changed")
    dispatched = _one(scan_dispatched_roots(name, list(functions.values())), "not a unique dispatched method")
    callee = _CASES[target][0].split("::")[-1]
    direct = _one((functions[i] for i in dispatched["calls"] if functions[i]["local"]
                   and functions[i]["name"] == callee and "::events::" not in functions[i]["path"]),
                  "no unique direct LLBC edge")
    require(any(h["file"] == direct["file"] and h["span"] == direct["span"] and h["path"] == direct["path"]
                for h in actual["helpers"]), "callee outside the cited Rust graph")
    return ep["abi"], method, actual, pin, project["wasm"]["sha256"]


def _signature(text, name):
    """Check helper types directly from its Rust declaration."""
    tokens = list(_tokens(text))
    start = tokens.index("fn")
    require(tokens[start+1:start+3] == [name, "("], "different helper declaration")
    args = []
    i = start + 3
    while tokens[i] != ")":
        require(tokens[i+1] == ":", "unsupported helper argument")
        i += 2
        begin, depth = i, 0
        while depth or tokens[i] not in (",", ")"):
            if tokens[i] in ("<", "(", "["):
                depth += 1
            if tokens[i] in (">", ")", "]"):
                depth -= 1
            require(depth >= 0, "unbalanced type")
            i += 1
        args.append("".join(tokens[begin:i]))
        if tokens[i] == ",":
            i += 1
    tail = tokens[i+1:tokens.index("{", i+1)]
    require(not tail or tail[0] == "->", "unsupported helper return type")
    return dict(inputs=args, output="".join(tail[1:]) if tail else "()")


def _flow(tokens, start, end, kind, output, called):
    """Check result routing in the inspected methods, excluding event call results."""
    if kind == "unit":
        require(output == "()", "nonunit result")
    elif kind == "return":
        require(output == called and (end == len(tokens)-2 or
                (tokens[start-3] == "let" and tokens[start-2] == tokens[-2] and
                 tokens[start-1] == "=" and tokens[end+1] == ";")), "unsupported return path")
    elif kind == "field":
        require(output == "i128" and called == "Map<Address,Record>" and
                tokens[start-3:start] == ["let", "val", "="] and tokens[end+1:-1] ==
                list(_tokens(".get(token).unwrap_optimized();val.balance")), "different record field")
    elif kind == "tuple":
        require(output == "i128" and called == "(i128,i128)" and
                tokens[start-7:start] == list(_tokens("let (backstop_emissions,pool_emissions)=")) and
                tokens[-2] == "pool_emissions", "different tuple field")
    else:
        require(kind == "call", "unsupported projection")


def _expression(method, path, auth, abi, kind, signature):
    spans = list(_spans(method["method"]))
    tokens = [s[0] for s in spans]
    begin = tokens.index("{") + 1

    def line(i):
        return method["line"] + method["method"].count("\n", 0, spans[i][1])

    def find(pattern):
        i = _one((i for i in range(begin, len(tokens)) if tokens[i:i+len(pattern)] == pattern),
                 "missing or nonunique source expression")
        prefix = tokens[begin:i]
        require(prefix.count("{") == prefix.count("}") and
                not {"return", "?"}.intersection(prefix), "not an unconditional expression")
        return i

    pattern = [*_tokens(path), "("]
    start = find(pattern)
    i = start + len(pattern)
    args = []
    arg, depth = [], 0
    while True:
        t = tokens[i]
        if not depth and t in (",", ")"):
            if arg:
                args.append(arg)
            arg = []
            if t == ")":
                break
        else:
            depth += int(t == "(") - int(t == ")")
            arg.append(t)
        i += 1
    output = _signature(method["method"], abi["name"])["output"]
    _flow(tokens, start, i, kind, output, signature["output"])
    authorizations = []
    previous = begin - 1
    for address in auth.split():
        pos = find([address, ".", "require_auth", "(", ")", ";"])
        require(previous < pos < start and any(v["name"] == address and v["type"] == "address"
                                              for v in abi["inputs"]), "unsupported authorization")
        authorizations.append(dict(address=address, line=line(pos)))
        previous = pos
    return dict(path=path, args=args, line=line(start)), authorizations


def _check(scan, target, record, endpoint, spec):
    require(target in _CASES, "no independent observation for this method")
    obligations._check(spec)
    obligations._check(record)
    require(record["entrypoints"] == [target] and record["locked"] is False and
            record["intent"] == record["source"] == "inferred" and record["status"] == "open" and
            record["ai_review"]["status"] == "open" and record["predicate"] is None and not record["assumptions"],
            "expected one unresolved discovery hypothesis")
    abi, method, graph, llbc, wasm = _evidence(scan, target, endpoint)
    deps = record["dependencies"]
    require(record["abi"] == {target: abi} and deps["source_locations"][target] == endpoint["source"]
            and deps["helper_closures"][target] == graph["sha256"]
            and deps["rust_sources"][target] == method["source_sha256"], "changed proposal inputs")
    path, kind, auth = _CASES[target]
    result = dict(kind=kind)
    if kind == "tuple":
        result.update(index=1)
    if kind == "field":
        result.update(path=["get", "unwrap_optimized", "balance"], key="token")
    require(bool(abi["outputs"]) == (kind != "unit"), "return projection differs from ABI")
    name = path.split("::")[-1]
    helper = _one((row for row in graph["helpers"] if graph["root"]["path"] in row["called_by"]
                   and row["path"].split("::")[-1] == name and "::events::" not in row["path"]),
                  "helper is not a unique direct callee")
    signature = _signature(helper["source"], name)
    citation = {k: v for k, v in helper.items() if k != "source"}
    call, authorizations = _expression(method, path, auth, abi, kind, signature)
    require(len(signature["inputs"]) == len(call["args"]), "helper arity differs from call")
    expected = dict(format="srbl-functional-spec-v1", target=target, abi=abi, source=endpoint["source"],
                    helper=citation, call=call, signature=signature, result=result, authorization=authorizations,
                    assumptions=_ASSUMPTIONS, intent="inferred", proof="open", review="open", domain="success",
                    record_sha256=record["sha256"], closure_sha256=graph["sha256"], correspondence="open",
                    locked=False)
    # Canonical serialization distinguishes True from 1, including tuple indices.
    require(fingerprint(expected) == spec["sha256"], "specification differs from observed successful call")
    return dict(wasm_sha256=wasm, llbc_sha256=llbc, record_sha256=record["sha256"],
                spec_sha256=spec["sha256"], method_sha256=method["method_sha256"],
                call_line=call["line"], helper_citation=citation["citation"], closure_sha256=graph["sha256"])


def review(scan, target, record, endpoint, spec):
    """Review a separate, narrower proposition. Never change the original review."""
    result = dict(format="srbl-functional-review-v1", target=target, status="open", issues=[],
                  scope="successful_call", intent="inferred", proof="open", correspondence="open")
    try:
        evidence = _check(scan, target, record, endpoint, spec)
        result.update(status="supported", **evidence)
    except CheckError as error:
        result["issues"].append(str(error))
    except (AttributeError, IndexError, KeyError, OSError, StopIteration, TypeError, ValueError,
            RuntimeError, subprocess.SubprocessError, _Unsupported):
        result["issues"].append("missing or malformed functional evidence")
    return obligations._seal(result)
