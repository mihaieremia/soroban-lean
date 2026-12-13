"""Advisory SDK effects of resolved methods and their local helper functions.

The call graph supplies possible reachability, not execution order. Local key
and argument expressions belong to the cited function. In particular a helper's
argument is never identified with an ABI parameter just by spelling.
"""
from hashlib import sha256

from .design import _inventory
from .evidence import fingerprint
from .execution import require
from .infer import _CLOSE, _Unsupported, _spans
from .protocol import _calls


def _body(text):
    """Use one exact function span, accepting trait, private and generic methods."""
    spans = list(_spans(text))
    tokens = [text[start:end] for _, start, end in spans]
    pos = tokens.index("fn")
    opening = tokens.index("{", pos + 1)
    stack = ["}"]
    for end in range(opening + 1, len(tokens)):
        token = tokens[end]
        if token in _CLOSE:
            stack.append(_CLOSE[token])
        elif token in _CLOSE.values():
            if stack.pop() != token:
                raise _Unsupported
            if not stack:
                if end != len(tokens) - 1:
                    raise _Unsupported
                return tokens[opening+1:end], spans[opening+1:end]
    raise _Unsupported


def _observations(text):
    try:
        tokens, spans = _body(text)
        writes, accesses = [], []
        calls = list(_calls(tokens, writes, accesses))
    except (_Unsupported, ValueError, IndexError):
        return []
    for index, predicate in accesses:
        mode = predicate["operation"]
        store = predicate["storage"]
        key = predicate["key"]
        calls.append((index, ("storage", predicate,
                             f"If reached, check {store} storage {mode} at {key}.",
                             "Check key resolution, value codecs, entry lifetime and enclosing frame outcome.")))
    result = []
    for index, (kind, predicate, description, assumption) in sorted(calls, key=lambda x: x[0]):
        deps = {}
        if kind == "authorization":
            deps["same_key_writes"] = [dict(write, position="later" if write["index"] > index else "earlier")
                                       for write in writes if write["key"] == predicate["principal"]]
            deps["dominance"] = "unresolved"
        result.append((spans[index][1], kind, predicate, description, assumption, deps))
    return result


def _locations(resolution, closure):
    if resolution.get("status") != "resolved":
        return
    yield resolution, resolution["method"], None
    if closure.get("status") in ("complete", "partial"):
        for helper in closure.get("helpers", []):
            if helper.get("source"):
                yield helper, helper["source"], helper["path"]


def infer(scan, resolutions, closures, selected=None):
    """Return cited observations without treating incomplete paths as commitments."""
    from . import accounting_flows
    inventory = _inventory(scan)
    targets = sorted(inventory if selected is None else set(selected))
    require(set(targets) <= inventory.keys(), "unknown protocol target")
    rows = list(accounting_flows.infer(scan, resolutions, closures, targets))
    cache = {}
    seen = set()
    for target in targets:
        root, closure = resolutions.get(target, {}), closures.get(target, {})
        for site, text, helper in _locations(root, closure):
            pin = sha256(text.encode()).hexdigest()
            require(pin == site["sha256" if helper else "method_sha256"], "changed protocol source")
            if pin not in cache:
                cache[pin] = _observations(text)
            for pos, kind, predicate, description, assumption, extra in cache[pin]:
                line = site["line"] + text.count("\n", 0, pos)
                path = site["file"]
                location = [target, helper, path, site["line"], pos, kind]
                key = fingerprint(location)
                if key in seen:
                    continue
                seen.add(key)
                deps = dict(abi_sha256=fingerprint(inventory[target]),
                            source_sha256=site["source_sha256"], method_sha256=pin,
                            root_sha256=root.get("source_sha256"), closure_sha256=closure.get("sha256"),
                            closure_status=closure.get("status", "open"), helper=helper,
                            called_by=sorted(site.get("called_by", [])), **extra)
                if kind == "cross_contract":
                    candidates = [k for k, abi in sorted(inventory.items()) if abi["name"] == predicate["symbol"]]
                    deps.update(binding="unresolved",
                                possible_targets={k: fingerprint(inventory[k]) for k in candidates},
                                possible_sources={k: resolutions.get(k, {}).get("source_sha256") for k in candidates},
                                possible_closures={k: closures.get(k, {}).get("sha256") for k in candidates})
                row = dict(id=f"flow-{kind}-{key[:20]}", entrypoints=[target], kind=kind,
                           predicate=predicate, description=description,
                           citation=f"{path}#L{line} sha256={site['source_sha256']}",
                           dependencies=deps, dependencies_sha256=fingerprint(deps),
                           assumptions=["The cited call is reached and resolves to the indicated SDK API.",
                                        assumption],
                           source="inferred", intent="inferred", locked=False, proof="open",
                           status="open", correspondence="open")
                if helper:
                    row["assumptions"].append("Helper arguments use local names. Their binding to endpoint inputs remains open.")
                row["sha256"] = fingerprint(row)
                rows.append(row)
    require(len({row["id"] for row in rows}) == len(rows), "duplicate protocol inference")
    return rows
