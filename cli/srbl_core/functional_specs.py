"""Typed, source-cited success-path projections derived uniformly from AST/LLBC.

This independent specification layer consumes the pinned ABI and call graph.
It never copies proposed prose into a predicate or promotes discovery review,
and contains zero per-contract or per-protocol tables.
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
    require(
        all(len(p) >= 3 and p[1] == ":" and _IDENT.fullmatch(p[0]) for p in params),
        "unsupported parameter declaration",
    )
    output = tokens[end + 1 : tokens.index("{", end + 1)]
    require(not output or output[0] == "->", "unsupported helper output")
    return dict(inputs=["".join(p[2:]) for p in params], output="".join(output[1:]) or "()")


def _rust_type(abi):
    if isinstance(abi, str):
        return {
            "address": "Address",
            "bool": "bool",
            "i32": "i32",
            "i64": "i64",
            "i128": "i128",
            "i256": "I256",
            "u32": "u32",
            "u64": "u64",
            "u128": "u128",
            "u256": "U256",
            "string": "String",
            "symbol": "Symbol",
            "bytes": "Bytes",
        }[abi]
    (kind,) = abi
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


def _check_types(abi, tokens, args, signature):
    types = {}
    sig_info = _signature(tokens, abi["name"])
    if sig_info["inputs"] and sig_info["inputs"][0].lstrip("&") in ("Env", "soroban_sdk::Env"):
        # Find the first parameter name (usually e or env)
        fn_idx = tokens.index("fn")
        raw_params, _ = _arguments(tokens, fn_idx + 2)
        env_param = raw_params[0][0]
        types[env_param] = "Env"
    types.update((p["name"], _rust_type(p["type"])) for p in abi["inputs"])
    output = _rust_type(abi["outputs"][0]) if abi["outputs"] else "()"
    require(
        len(abi["outputs"]) <= 1
        and sig_info == dict(inputs=list(types.values()), output=output),
        "different endpoint Rust and ABI types",
    )
    require(len(args) == len(signature["inputs"]), "different helper arity")
    for arg, ty in zip(args, signature["inputs"]):
        if arg in (["true"], ["false"]):
            require(ty == "bool", "expected a boolean")
        elif arg[0] == "&" and len(arg) == 2 and arg[1] in types:
            require(ty == "&" + types[arg[1]], "incompatible reference")
        elif arg[0] in types and (len(arg) == 1 or arg[1:] == [".", "clone", "(", ")"]):
            require(ty == types[arg[0]], "unsupported call argument or type")
        else:
            raise CheckError("unsupported call argument or type")
    return output


def _projection(tokens, start, stop, returned, output, abi=None):
    if output == "()":
        return dict(kind="unit")
    tail = tokens[stop + 1 :]
    if (
        returned.startswith("Map<")
        and output == "i128"
        and start >= 3
        and tokens[start - 3 : start - 1] == ["let", tokens[start - 2]]
        and tokens[start - 1] == "="
        and len(tail) == 14
        and tail[:3] == [".", "get", "("]
        and tail[4:11] == [")", ".", "unwrap_optimized", "(", ")", ";", tokens[start - 2]]
        and tail[11:14] == [".", "balance", "}"]
    ):
        key = tail[3]
        addresses = {p["name"] for p in (abi or {}).get("inputs", ()) if p["type"] == "address"}
        require(key in addresses, "expected an address key for balance lookup")
        return dict(kind="balance", key=key)
    require(returned == output, "different return type")
    if stop != len(tokens) - 2:
        require(
            tokens[start - 3 : start] == ["let", tokens[-2], "="]
            and tokens[stop + 1] == ";"
            and _IDENT.fullmatch(tokens[-2])
            and "let" not in tokens[stop + 1 :],
            "different return binding",
        )
    else:
        require(tokens[start - 1] in (";", "}", "{"), "expected a direct tail expression")
    return dict(kind="return")


def _derive(target, abi, method, helper_text, first, *, helper_path=None):
    del target
    spans = list(_spans(method))
    tokens = [s[0] for s in spans]
    body = tokens.index("{")
    require(
        tokens[-1] == "}"
        and not set(tokens[body:]).intersection(("return", "break", "continue", "?", "async")),
        "unsupported control flow",
    )
    helper_tokens = list(_tokens(helper_text))
    if helper_path is not None:
        parts = helper_path.split("::")
        short = parts[-1]
        prefixes = ("::".join(parts[-2:]), short)
        chosen = None
        for mod_prefix in prefixes:
            needle = list(_tokens(mod_prefix)) + ["("]
            matches = [i for i in range(body + 1, len(tokens)) if tokens[i : i + len(needle)] == needle]
            if len(matches) == 1:
                chosen = (mod_prefix, matches[0], needle)
                break
    else:
        fn_idx = helper_tokens.index("fn")
        short = helper_tokens[fn_idx + 1]
        matches = [
            i for i in range(body + 1, len(tokens) - 1)
            if tokens[i] == short and tokens[i + 1] == "("
        ]
        chosen = None
        if len(matches) == 1:
            pos = matches[0]
            if pos >= body + 3 and tokens[pos - 1] == "::" and _IDENT.fullmatch(tokens[pos - 2]):
                call_path = f"{tokens[pos - 2]}::{short}"
                chosen = (call_path, pos - 2, [tokens[pos - 2], "::", short, "("])
            else:
                chosen = (short, pos, [short, "("])
    require(chosen is not None, "expected a unique operation")
    call_path, start, needle = chosen
    args, stop = _arguments(tokens, start + len(needle) - 1)
    signature = _signature(helper_tokens, short)
    output = _check_types(abi, tokens, args, signature)

    def line(i):
        return first + method.count("\n", 0, spans[i][1])

    # Claim only direct, unconditional address approvals.
    addresses = {p["name"] for p in abi["inputs"] if p["type"] == "address"}
    authorization = []
    level = 0
    for i in range(body + 1, start):
        level += (tokens[i] in ("(", "{", "[")) - (tokens[i] in (")", "}", "]"))
        if (
            not level
            and tokens[i] in addresses
            and tokens[i - 1] in (";", "{", "}")
            and tokens[i + 1 : i + 6] == [".", "require_auth", "(", ")", ";"]
        ):
            authorization.append(dict(address=tokens[i], line=line(i)))
    require(level == 0 and tokens[start - 1] in (";", "=", "{", "}"), "nested operation")
    return dict(
        signature=signature,
        call=dict(path=call_path, args=args, line=line(start)),
        authorization=authorization,
        result=_projection(tokens, start, stop, signature["output"], output, abi),
    )


def _build(scan, target, record, endpoint):
    package, name = target.split("::")
    project = scan["packages"][package]
    entries = [e for e in project["endpoints"] if e["name"] == name]
    require(len(entries) == 1, "missing or ambiguous endpoint")
    (ep,) = entries
    abi, source, graph = ep["abi"], endpoint["source"], endpoint["closure"]
    obligations._check(record)
    obligations._check(graph)
    require(
        record["intent"] == record["source"] == "inferred"
        and record["locked"] is False
        and record["status"] == record["ai_review"]["status"] == "open"
        and record["predicate"] is None
        and not record["assumptions"],
        "only unresolved discovery proposals admit an independent success projection",
    )
    require(
        record["entrypoints"] == [target]
        and record["abi"] == {target: abi}
        and fingerprint(abi) == endpoint["abi_sha256"]
        and source["status"] == "resolved"
        and record["dependencies"]["source_locations"][target] == source
        and record["dependencies"]["rust_sources"][target] == source["source_sha256"]
        and record["dependencies"]["helper_closures"][target] == graph["sha256"]
        and ep["generated_roots"] == [graph["root"]],
        "different ABI or source evidence",
    )
    bound = source_resolution.resolve(
        dict(
            workspace=scan["workspace"],
            packages={package: dict(project=project["project"], endpoints=entries)},
        )
    )[target]
    require(source_resolution.receipt(bound) == source, "changed method")
    direct = [
        h
        for h in graph["helpers"]
        if graph["root"]["path"] in h["called_by"] and "::events::" not in h["path"]
    ]
    require(len(direct) == 1, "missing or ambiguous direct helper")
    (helper,) = direct
    actual = helper_closure._source(Path(scan["workspace"]).resolve(), helper, {})
    text = actual.pop("source")
    require(helper == dict(actual, called_by=helper["called_by"]), "changed helper definition")
    projection = _derive(target, abi, bound["method"], text, source["line"], helper_path=helper["path"])
    return obligations._seal(
        dict(
            format=FORMAT,
            target=target,
            abi=abi,
            source=source,
            helper=helper,
            domain="success",
            assumptions=ASSUMPTIONS,
            intent="inferred",
            proof="open",
            review="open",
            correspondence="open",
            locked=False,
            record_sha256=record["sha256"],
            closure_sha256=graph["sha256"],
            **projection,
        )
    )


def propose(scan, target, record, endpoint):
    """Derive a typed functional specification uniformly from LLBC/ABI/source, or abstain."""
    if not isinstance(target, str) or "::" not in target:
        return None
    try:
        return _build(scan, target, record, endpoint)
    except (CheckError, _Unsupported, OSError, TypeError, ValueError, IndexError, KeyError, AttributeError):
        return None


def validate(scan, target, record, endpoint, spec):
    fresh = propose(scan, target, record, endpoint)
    require(
        fresh is not None and fresh == spec and fingerprint(spec) == fingerprint(fresh),
        "different or unsupported functional specification",
    )
