"""Independent uniform review of typed successful-call observations.

Do not import the proposer or call its validator. Reconstruct the Wasm ABI,
pinned LLBC, and dispatched LLBC edge from scan/report.json, then check the
cited helper call, result routing, and unconditional authorizations against Rust.
A supported observation grants no intent, implementation or Lean proof credit.
"""
from functools import lru_cache
from pathlib import Path
import subprocess

from . import diverging_calls, extraction, helper_closure, obligations, source_resolution
from .evidence import fingerprint
from .execution import CheckError, digest, require
from .infer import _spans, _tokens, _Unsupported
from .scan import scan_dispatched_roots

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


def _evidence(scan, target, endpoint, spec):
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
    require(
        llbc.name == "contract.llbc"
        and llbc.resolve(strict=True) == llbc
        and llbc.parent.parent == wasm.parent
        and digest(llbc) == pin
        and digest(wasm) == project["wasm"]["sha256"],
        "unbound compiler artifacts",
    )
    diverging_calls.recorded(llbc)
    abi, functions = _inventory(wasm, project["wasm"]["sha256"], llbc, pin)
    require(abi == [e["abi"] for e in project["endpoints"]], "Wasm inventory differs")
    ep = _one((e for e in project["endpoints"] if e["name"] == name), "different endpoint inventory")
    require(ep["abi"]["name"] == name and endpoint["abi_sha256"] == fingerprint(ep["abi"]), "ABI changed")
    root = Path(scan["workspace"]).resolve(strict=True)
    method = source_resolution.resolve(
        dict(workspace=str(root), packages={package: dict(project=project["project"], endpoints=[ep])})
    )[target]
    source = endpoint["source"]
    require(
        source_resolution.receipt(method) == source
        and method["status"] == "resolved"
        and method["evidence"] == "charon",
        "method source evidence unavailable or changed",
    )
    actual = helper_closure._endpoint(root, ep, functions, True, {})
    require(
        actual["root"] and helper_closure.receipt(actual) == endpoint["closure"],
        "helper graph or source changed",
    )
    dispatched = _one(scan_dispatched_roots(name, list(functions.values())), "not a unique dispatched method")
    cited_path = (spec.get("helper") or {}).get("path")
    require(isinstance(cited_path, str) and cited_path, "missing cited helper path")
    callee = cited_path.split("::")[-1]
    direct = _one(
        (
            functions[i]
            for i in dispatched["calls"]
            if functions[i]["local"] and functions[i]["name"] == callee and "::events::" not in functions[i]["path"]
        ),
        "no unique direct LLBC edge",
    )
    require(
        any(
            h["file"] == direct["file"] and h["span"] == direct["span"] and h["path"] == direct["path"]
            for h in actual["helpers"]
        ),
        "callee outside the cited Rust graph",
    )
    return ep["abi"], method, actual, pin, project["wasm"]["sha256"]


def _signature(text, name):
    """Check helper types directly from its Rust declaration."""
    tokens = list(_tokens(text))
    start = tokens.index("fn")
    require(tokens[start + 1 : start + 3] == [name, "("], "different helper declaration")
    args = []
    i = start + 3
    while tokens[i] != ")":
        require(tokens[i + 1] == ":", "unsupported helper argument")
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
    tail = tokens[i + 1 : tokens.index("{", i + 1)]
    require(not tail or tail[0] == "->", "unsupported helper return type")
    return dict(inputs=args, output="".join(tail[1:]) if tail else "()")


def _flow(tokens, start, end, kind, output, called):
    """Check result routing in the inspected methods, excluding event call results."""
    if kind == "unit":
        require(output == "()", "nonunit result")
    elif kind == "return":
        require(
            output == called
            and (
                end == len(tokens) - 2
                or (
                    tokens[start - 3] == "let"
                    and tokens[start - 2] == tokens[-2]
                    and tokens[start - 1] == "="
                    and tokens[end + 1] == ";"
                )
            ),
            "unsupported return path",
        )
    else:
        require(kind == "call", "unsupported projection")


def _expression(method, path, auth, abi, kind, signature):
    spans = list(_spans(method["method"]))
    tokens = [s[0] for s in spans]
    begin = tokens.index("{") + 1

    def line(i):
        return method["line"] + method["method"].count("\n", 0, spans[i][1])

    def find(pattern):
        i = _one(
            (i for i in range(begin, len(tokens)) if tokens[i : i + len(pattern)] == pattern),
            "missing or nonunique source expression",
        )
        prefix = tokens[begin:i]
        require(
            prefix.count("{") == prefix.count("}") and not {"return", "?"}.intersection(prefix),
            "not an unconditional expression",
        )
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
    addresses = {v["name"] for v in abi["inputs"] if v["type"] == "address"}
    observed_auth = []
    level = 0
    for pos in range(begin, start):
        level += (tokens[pos] in ("(", "{", "[")) - (tokens[pos] in (")", "}", "]"))
        if (
            not level
            and tokens[pos] in addresses
            and tokens[pos - 1] in (";", "{", "}")
            and tokens[pos + 1 : pos + 6] == [".", "require_auth", "(", ")", ";"]
        ):
            observed_auth.append(dict(address=tokens[pos], line=line(pos)))
    require(level == 0 and [a["address"] for a in observed_auth] == auth, "unsupported authorization")
    return dict(path=path, args=args, line=line(start)), observed_auth


def _check(scan, target, record, endpoint, spec):
    require(isinstance(target, str) and "::" in target, "invalid target")
    obligations._check(spec)
    obligations._check(record)
    require(
        record["entrypoints"] == [target]
        and record["locked"] is False
        and record["intent"] == record["source"] == "inferred"
        and record["status"] == "open"
        and record["ai_review"]["status"] == "open"
        and record["predicate"] is None
        and not record["assumptions"],
        "expected one unresolved discovery hypothesis",
    )
    abi, method, graph, llbc, wasm = _evidence(scan, target, endpoint, spec)
    deps = record["dependencies"]
    require(
        record["abi"] == {target: abi}
        and deps["source_locations"][target] == endpoint["source"]
        and deps["helper_closures"][target] == graph["sha256"]
        and deps["rust_sources"][target] == method["source_sha256"],
        "changed proposal inputs",
    )
    kind = (spec.get("result") or {}).get("kind")
    require(kind in ("unit", "return", "call"), "unsupported result projection")
    require(bool(abi["outputs"]) == (kind != "unit"), "return projection differs from ABI")
    cited_path = (spec.get("helper") or {}).get("path")
    call_path = (spec.get("call") or {}).get("path")
    require(isinstance(cited_path, str) and isinstance(call_path, str), "missing helper or call path")
    name = cited_path.split("::")[-1]
    require(call_path.split("::")[-1] == name, "call path disagrees with cited helper")
    helper = _one(
        (
            row
            for row in graph["helpers"]
            if graph["root"]["path"] in row["called_by"]
            and row["path"] == cited_path
            and "::events::" not in row["path"]
        ),
        "helper is not a unique direct callee",
    )
    signature = _signature(helper["source"], name)
    citation = {k: v for k, v in helper.items() if k != "source"}
    auth_addrs = [a.get("address") for a in spec.get("authorization", []) if isinstance(a, dict)]
    require(len(auth_addrs) == len(spec.get("authorization", [])), "malformed authorization list")
    call, authorizations = _expression(method, call_path, auth_addrs, abi, kind, signature)
    require(len(signature["inputs"]) == len(call["args"]), "helper arity differs from call")
    expected = dict(
        format="srbl-functional-spec-v1",
        target=target,
        abi=abi,
        source=endpoint["source"],
        helper=citation,
        call=call,
        signature=signature,
        result=dict(kind=kind),
        authorization=authorizations,
        assumptions=_ASSUMPTIONS,
        intent="inferred",
        proof="open",
        review="open",
        domain="success",
        record_sha256=record["sha256"],
        closure_sha256=graph["sha256"],
        correspondence="open",
        locked=False,
    )
    require(fingerprint(expected) == spec["sha256"], "specification differs from observed successful call")
    return dict(
        wasm_sha256=wasm,
        llbc_sha256=llbc,
        record_sha256=record["sha256"],
        spec_sha256=spec["sha256"],
        method_sha256=method["method_sha256"],
        call_line=call["line"],
        helper_citation=citation["citation"],
        closure_sha256=graph["sha256"],
    )


def review(scan, target, record, endpoint, spec):
    """Review a separate, narrower proposition. Never change the original review."""
    result = dict(
        format="srbl-functional-review-v1",
        target=target,
        status="open",
        issues=[],
        scope="successful_call",
        intent="inferred",
        proof="open",
        correspondence="open",
    )
    try:
        evidence = _check(scan, target, record, endpoint, spec)
        result.update(status="supported", **evidence)
    except CheckError as error:
        result["issues"].append(str(error))
    except (
        AttributeError,
        IndexError,
        KeyError,
        OSError,
        StopIteration,
        TypeError,
        ValueError,
        RuntimeError,
        subprocess.SubprocessError,
        _Unsupported,
    ):
        result["issues"].append("missing or malformed functional evidence")
    return obligations._seal(result)
