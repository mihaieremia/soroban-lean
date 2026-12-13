"""Citation-backed protocol hypotheses. A lexical call site is never a proof."""
from hashlib import sha256
import re

from .design import _inventory
from .evidence import fingerprint
from .execution import require
from .infer import _CLOSE, _IDENT, _Unsupported, _spans, method_parser


def _args(tokens, start):
    """Split an argument list at top-level commas only."""
    depth, args, current = 0, [], []
    for index in range(start + 1, len(tokens)):
        token = tokens[index]
        if not depth and token == ")":
            if current:
                args.append("".join(current))
            return args, index
        if not depth and token == ",":
            args.append("".join(current))
            current = []
            continue
        if token in _CLOSE:
            depth += 1
        elif token in _CLOSE.values():
            depth -= 1
        current.append(token)
    raise _Unsupported


def _body(source, spans, name):
    """Use the same unambiguous method boundary as the scalar parser."""
    cursor = method_parser(source, name)
    tokens = cursor.tokens
    offset = len(spans) - len(tokens)
    start = tokens.index("{") + 1
    depth = 1
    for end in range(start, len(tokens)):
        depth += (tokens[end] == "{") - (tokens[end] == "}")
        if depth == 0:
            return [source[left:right] for _, left, right in spans[offset+start:offset+end]], offset + start
    raise _Unsupported


def _storage(tokens, dot, aliases):
    if (dot >= 8 and tokens[dot-8:dot-4] == [".", "storage", "(", ")"]
            and tokens[dot-4] == "." and tokens[dot-3] in ("persistent", "temporary", "instance")
            and tokens[dot-2:dot] == ["(", ")"]):
        return tokens[dot-3]
    return aliases.get(tokens[dot-1])


def _calls(tokens, writes, accesses=None):
    """Track lexical SDK candidates, including optional direct ledger accesses."""
    stores, clients, inline = {}, {}, {}
    scopes = []
    skip = -1
    for i, method in enumerate(tokens):
        if i <= skip:
            continue
        if method == "fn":
            # Calls in a nested function need separate reachability evidence.
            raise _Unsupported
        if method in _CLOSE and i and tokens[i-1] == "!" and i > 1 and _IDENT.fullmatch(tokens[i-2]):
            depth = 1
            skip = i
            while depth:
                skip += 1
                depth += (tokens[skip] in _CLOSE) - (tokens[skip] in _CLOSE.values())
            continue
        if method == "{":
            scopes.append((stores.copy(), clients.copy()))
        elif method == "}":
            stores, clients = scopes.pop()

        if method == "let" and i + 1 < len(tokens):
            var_index = i + (2 if tokens[i + 1] == "mut" else 1)
            if var_index >= len(tokens):
                raise _Unsupported
            var = tokens[var_index]
            stores.pop(var, None)
            clients.pop(var, None)
            end = var_index + 11
            if tokens[var_index+1:var_index+2] == ["="] and tokens[end:end+1] == [";"]:
                storage = _storage(tokens, end, {})
                if storage:
                    stores[var] = storage
        if (method == "=" and i and tokens[i+1:i+2] not in (["="], [">"])
                and tokens[i-2:i-1] != ["let"] and tokens[i-3:i-1] != ["let", "mut"]):
            stores.pop(tokens[i-1], None)
            clients.pop(tokens[i-1], None)
        if method.endswith("Client") and tokens[i+1:i+4] == ["::", "new", "("]:
            start = i
            while start >= 2 and tokens[start-1] == "::":
                start -= 2
            args, end = _args(tokens, i+3)
            if len(args) == 2:
                address = args[1].removeprefix("&")
                if tokens[end+1:end+2] == ["."]:
                    inline[end] = address
                elif (start >= 3 and tokens[start-1] == "=" and
                      (tokens[start-3] == "let" or tokens[start-4:start-2] == ["let", "mut"])):
                    clients[tokens[start-2]] = address
        if i < 2 or tokens[i-1] != "." or not _IDENT.fullmatch(method):
            continue
        opening = i + 1
        if tokens[opening:opening+2] == ["::", "<"]:
            depth = 1
            opening += 2
            while depth and opening < len(tokens):
                depth += (tokens[opening] == "<") - (tokens[opening] == ">")
                opening += 1
        if tokens[opening:opening+1] != ["("]:
            continue
        receiver = tokens[i-2]
        args, _ = _args(tokens, opening)
        client = clients.get(receiver, inline.get(i-2))
        if client is not None:
            yield i, _peer(client, method.removeprefix("try_"), args, method.startswith("try_"))
        elif method in ("get", "has", "set", "remove", "update", "try_update") and args:
            storage = _storage(tokens, i-1, stores)
            if storage:
                key = args[0].removeprefix("&")
                if method in ("set", "remove", "update", "try_update"):
                    writes.append(dict(operation=method, storage=storage, key=key, index=i))
                if accesses is not None:
                    accesses.append((i, dict(operation=method, storage=storage, key=key, arguments=args[1:])))
                if method in ("has", "get") and len(args) == 1 and storage == "temporary":
                    yield i, ("ttl", dict(operation=method, storage="temporary", key=key,
                                          after_expiry="missing"),
                              "An expired temporary key should read as missing until rewritten.",
                              "The ledger advanced past the live-until sequence and no intervening write occurred.")
        elif method in ("invoke_contract", "try_invoke_contract") and len(args) == 3:
            literal = re.fullmatch(r'&?(?:soroban_sdk::)?symbol_short!\("([A-Za-z0-9_]+)"\)', args[1])
            if not literal:
                literal = re.fullmatch(r'&?(?:soroban_sdk::)?Symbol::new\(&?\w+,"([A-Za-z0-9_]+)"\)', args[1])
            symbol = literal[1] if literal else None
            yield i, _peer(args[0].removeprefix("&"), symbol, [args[2]], method.startswith("try_"), args[1])
        elif method in ("require_auth", "require_auth_for_args") and len(args) == int(method.endswith("_args")):
            if _IDENT.fullmatch(receiver):
                yield i, ("authorization",
                          dict(operation=method, principal=receiver, scope=args[0] if args else "current_invocation",
                               denied="abort_frame"),
                          f"If reached, {receiver} must authorize the call before this frame can commit.",
                          "Address resolution and the authorization tree follow the SDK model.")
        elif method == "authorize_as_current_contract" and len(args) == 1:
            yield i, ("authorization", dict(operation=method, principal="current_contract", entries=args[0]),
                      "Bind delegated authorization to the specified descendant invocations.",
                      "The host validates the supplied invocation tree.")
        elif method == "extend_ttl":
            storage = _storage(tokens, i-1, stores)
            if storage and len(args) == (2 if storage == "instance" else 3):
                key = None if storage == "instance" else args[0].removeprefix("&")
                yield i, ("ttl", dict(operation=method, storage=storage, key=key,
                                      threshold=args[-2], extend_to=args[-1], condition="live_below_threshold"),
                          f"If reached, request {args[-1]} ledgers for live {storage} storage below {args[-2]}.",
                          "Check each applicable ledger entry, TTL limits, restoration and host clamping.")


def _peer(peer, symbol, args, recoverable, expression=None):
    return ("cross_contract",
            dict(operation="invoke", peer=peer, symbol=symbol, symbol_expression=expression, arguments=args,
                 failure="inspect_result" if recoverable else "abort_frame",
                 outer_abort="rollback_nested_writes"),
            f"Resolve {peer}'s {symbol or 'dynamic'} call and check rollback on outer failure.",
            "The registered peer, ABI, invocation outcome and nested writes need separate host evidence.")


def infer(scan, sources, selected=None):
    """Return open protocol candidates in the selected ABI scope, including accounting."""
    from . import protocol_accounting
    inventory = _inventory(scan)
    targets = sorted(inventory if selected is None else set(selected))
    require(set(targets) <= inventory.keys(), "unknown protocol target")
    require(all(package in scan["packages"] and isinstance(text, str) for package, text in sources.items()),
            "expected scanned Rust package sources")
    pins = {package: sha256(text.encode()).hexdigest() for package, text in sources.items()}
    rows = list(protocol_accounting.infer(scan, sources, targets))
    for package, text in sorted(sources.items()):
        path = scan["packages"][package].get("project", {}).get("source", package)
        pin = pins[package]
        try:
            spans = list(_spans(text))
        except _Unsupported:
            continue
        for target in targets:
            pkg, name = target.split("::")
            if pkg != package:
                continue
            try:
                tokens, offset = _body(text, spans, name)
                writes = []
                calls = list(_calls(tokens, writes))
            except (_Unsupported, ValueError):
                continue
            for index, (kind, predicate, description, assumption) in calls:
                char = spans[offset + index][1]
                line = text.count("\n", 0, char) + 1
                col = char - text.rfind("\n", 0, char)
                deps = dict(source_sha256=pin, abi_sha256=fingerprint(inventory[target]))
                if kind == "authorization":
                    # Textual order does not establish dominance or reachability.
                    deps["same_key_writes"] = [dict(write, position="later" if write["index"] > index else "earlier")
                                               for write in writes if write["key"] == predicate["principal"]]
                    deps["dominance"] = "unresolved"
                if kind == "cross_contract":
                    symbol = predicate["symbol"]
                    deps["possible_targets"] = {key: fingerprint(abi) for key, abi in sorted(inventory.items())
                                                if abi["name"] == symbol}
                    deps["possible_sources"] = {key: pins[key.split("::")[0]] for key in deps["possible_targets"]
                                                if key.split("::")[0] in pins}
                    deps["binding"] = "unresolved"
                rows.append(dict(id=f"protocol-{kind}-{package}-{name}-{index}", entrypoints=[target],
                                 description=description, kind=kind, predicate=predicate,
                                 citation=f"{path}#L{line}:C{col} sha256={pin}", dependencies=deps,
                                 assumptions=["This source call is reached and resolves to the indicated SDK API.",
                                              assumption], source="inferred", intent="inferred", locked=False,
                                 proof="open", status="open", correspondence="open"))
    require(len({r["id"] for r in rows}) == len(rows), "duplicate protocol candidate")
    for row in rows:
        row["dependencies_sha256"] = fingerprint(row["dependencies"])
        row["sha256"] = fingerprint(row)
    return rows
