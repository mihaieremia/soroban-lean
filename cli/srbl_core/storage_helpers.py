"""Resolve typed tail calls from a pinned, unambiguous local helper graph.

Only forwarders with positional identifier arguments qualify. This supplies
advisory effects. It never substitutes a helper into native proof evidence.
"""
from hashlib import sha256
import re

from . import storage_effects
from .execution import require
from .infer import _check, _tokens, _Unsupported
from .protocol import _args


def _parts(text):
    tokens = list(_tokens(text))
    i = tokens.index("fn")
    _check(tokens[i + 2] == "(" and tokens[-1] == "}")
    args, end = _args(tokens, i + 2)
    start = tokens.index("{", end + 1)
    names = {}
    for arg in args:
        match = re.fullmatch(r"([a-zA-Z_]\w*):&?(Env|Address|[ui](?:32|64|128))", arg)
        _check(match and match[1] not in names)
        names[match[1]] = match[2]
    _check(names and list(names.values())[0] == "Env")
    return tokens[:start], names, tokens[end+1:start], tokens[start+1:-1]


def _tail(body, bindings, types, output):
    """Peel immutable argument aliases and require the exact result as the tail."""
    names = bindings.copy()
    for _ in range(32):
        if body[0] != "let":
            break
        end = body.index(";")
        eq = body.index("=")
        alias = body[1]
        _check(eq in (2, 4, 5) and eq < end and re.fullmatch(r"[a-zA-Z_]\w*", alias)
               and alias != "_" and alias not in names)
        annotation = body[2:eq]
        _check(not annotation or annotation[0] == ":")
        value = body[eq+1:end]
        rest = body[end+1:]
        if "(" in value:
            _check(output and (not annotation or annotation[1:] == output[1:]))
            _check(rest in ([alias], ["return", alias], ["return", alias, ";"]))
            return value, names
        if value[:1] == ["&"]:
            value = value[1:]
        _check(len(value) == 1 and value[0] in names)
        root = names[value[0]]
        _check(not annotation or annotation[1:] in ([types[root]], ["&", types[root]]))
        names[alias] = root
        body = rest
    explicit = body[:1] == ["return"]
    if explicit:
        body = body[1:]
    if body[-1:] == [";"]:
        _check(explicit or not output)
        body = body[:-1]
    return body, names


def forwarded(source, name, closure):
    """Return a renamed terminal inventory and its call chain, or decline."""
    if closure.get("status") != "complete" or not closure.get("helpers"):
        return None
    try:
        head, types, output, body = _parts(source)
        current = closure["root"]["path"]
        bindings = {k: k for k in types}
        chain = []
        seen = {current}
        for _ in range(16):
            body, bindings = _tail(body, bindings, types, output)
            call = body.index("(")
            _check(call > 0 and all(x == "::" if i % 2 else re.fullmatch(r"\w+", x)
                                    for i, x in enumerate(body[:call])) and call % 2)
            args, end = _args(body, call)
            _check(end + 1 == len(body))
            matches = [h for h in closure["helpers"] if current in h["called_by"]
                       and h["path"].split("::")[-1] == body[call-1]]
            _check(len(matches) == 1)
            helper = matches[0]
            current = helper["path"]
            _check(current not in seen)
            seen.add(current)
            text = helper["source"]
            require(sha256(text.encode()).hexdigest() == helper["sha256"], "changed storage helper")
            _, formals, ret, body = _parts(text)
            _check(ret == output and len(args) == len(formals))
            renamed = {}
            for formal, arg in zip(formals, args):
                arg = arg.removeprefix("&")
                _check(arg in bindings and types[bindings[arg]] == formals[formal])
                renamed[formal] = bindings[arg]
            bindings = renamed
            chain.append(dict(path=current, citation=helper["citation"], sha256=helper["sha256"],
                              arguments=bindings))
            # Never rename field, variant or method selectors. The typed parser
            # rejects shadowed arguments and duplicate locals in the new scope.
            if any(t in bindings and i and body[i-1] in (".", "::") for i, t in enumerate(body)):
                return None
            if any(t == "let" and body[i+1+(body[i+1] == "mut")] in (bindings.keys() | types.keys())
                   for i, t in enumerate(body)):
                return None
            renamed_body = [bindings.get(t, t) for t in body]
            flattened = " ".join([*head, "{", *renamed_body, "}"])
            analysis = storage_effects.extract(flattened, [name], address_keys=True)
            if analysis["status"] == "supported":
                _check(len(closure["helpers"]) == len(chain))
                return analysis, chain
    except (_Unsupported, IndexError, KeyError, ValueError, TypeError):
        return None
    return None


def observations(closure):
    """Cite reachable storage sites even if no complete transition can be built.

    Retain one path per definition. Multiple calls and branches are not an
    ordered trace, so local expressions remain in their declaring scope.
    """
    from .protocol_flows import _observations

    root = (closure.get("root") or {}).get("path")
    if not root or closure.get("status") not in {"complete", "partial"}:
        return []
    children = {}
    for helper in closure.get("helpers", []):
        for caller in helper.get("called_by", []):
            children.setdefault(caller, []).append(helper)
    pending = [(root, [])]
    seen, result = {root}, []
    for caller, prefix in pending:
        for helper in children.get(caller, []):
            name = helper["path"]
            if name in seen:
                continue
            seen.add(name)
            path = prefix + [name]
            pending.append((name, path))
            text = helper.get("source")
            if not text:
                continue
            require(sha256(text.encode()).hexdigest() == helper["sha256"], "changed storage helper")
            for pos, kind, predicate, *_ in _observations(text):
                if kind != "storage":
                    continue
                line = helper["line"] + text.count("\n", 0, pos)
                result.append(dict(path=path, location=f"{helper['file']}#L{line}",
                                   sha256=helper["sha256"], scope="reachable_site", effect=predicate))
    return result
