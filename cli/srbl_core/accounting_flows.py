"""Local accounting hypotheses for resolved Rust methods and reachable helpers.

These observations describe individual expressions. A source location cannot
establish control flow, types, persistence, token semantics or caller intent.
"""
from collections import defaultdict
from hashlib import sha256
import re

from .design import _inventory
from .evidence import fingerprint
from .execution import require
from .infer import _CLOSE, _IDENT, _Unsupported, _spans
from .protocol import _args, _calls

_FIELD = re.compile(r"(?:.*_)?(?:balance|balances|amount|shares|tokens|supply|debt|liabilities|"
                    r"collateral|reserve|reserves|fees|supply_cap|principal|queued|accrued)")
_FIXED = re.compile(r"fixed_(mul|div)_(floor|ceil)")
_ARGUMENT = re.compile(r"&?(?:[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*|[0-9][0-9_]*(?:[iu](?:32|64|128))?)", re.ASCII)
_ACCOUNT = re.compile(r"&?[A-Za-z_]\w*\.current_contract_address\(\)", re.ASCII)

_RULES = {
    "field_delta": (
        "Check each indicated field update against its preceding value and the signed delta.",
        "The expression uses exact representable integer arithmetic. Persistence requires a separate write."),
    "conserved_pair": (
        "Check whether the two adjacent opposite updates preserve the sum of their fields.",
        "The fields are distinct, share units and use the same unchanged amount. Both updates complete."),
    "rounding": (
        "Check the directed rounding bounds of each fixed-point operation.",
        "Fixed-point methods have the indicated semantics and return successfully with nonnegative "
        "operands, positive scale and positive denominator."),
    "token_transfer": (
        "Check equal debits and credits in the token contract on each successful transfer.",
        "The client resolves to a standard fee-free token, sender and recipient differ, the amount "
        "is nonnegative and the enclosing transaction commits."),
}


def _body(source):
    """Retain original offsets while ignoring strings, macro inputs and nested items."""
    spans = list(_spans(source))
    tokens = [s[0] for s in spans]
    start = tokens.index("fn")
    body = tokens.index("{", start)
    stack, macro = [], None
    for i in range(body, len(tokens)):
        token = tokens[i]
        if token in _CLOSE:
            stack.append(_CLOSE[token])
            if macro is None and i >= 2 and tokens[i-1] == "!" and _IDENT.fullmatch(tokens[i-2]):
                macro = len(stack)
        elif token in _CLOSE.values():
            if not stack or stack[-1] != token:
                raise _Unsupported
            if macro == len(stack):
                macro = None
                tokens[i] = "<macro>"
            stack.pop()
            if not stack:
                if i != len(tokens) - 1:
                    raise _Unsupported
                return tokens[:i+1], spans, body
        elif macro is None and token in ("fn", "macro_rules"):
            raise _Unsupported
        if macro is not None:
            tokens[i] = "<macro>"
    raise _Unsupported


def _field_delta(tokens):
    """Match the entire assignment including the RHS, never just a prefix."""
    if len(tokens) < 6 or not _IDENT.fullmatch(tokens[0]) or tokens[1] != "." or not _FIELD.fullmatch(tokens[2]):
        return None
    field = "".join(tokens[:3])
    if tokens[3] in ("+", "-") and tokens[4] == "=":
        sign, value = tokens[3], tokens[5:]
    elif tokens[3] == "=" and tokens[4:7] == tokens[:3]:
        rest = tokens[7:]
        if rest[:1] in (["+"], ["-"]):
            sign, value = rest[0], rest[1:]
        elif (rest[:3] in ([".", "checked_add", "("], [".", "checked_sub", "("])
              and rest[-5:] in ([")", ".", "unwrap", "(", ")"], [")", ".", "unwrap_optimized", "(", ")"])):
            sign, value = ("+" if rest[1] == "checked_add" else "-"), rest[3:-5]
        else:
            return None
    else:
        return None
    amount = "".join(value)
    if not _ARGUMENT.fullmatch(amount) or amount.startswith("&"):
        return None
    return dict(field=field, change="add" if sign == "+" else "sub", amount=amount)


def _receiver(tokens, end):
    """Return a simple receiver and reject the suffix of a chained computation."""
    i = end
    while i >= 2 and tokens[i-1] == "." and _IDENT.fullmatch(tokens[i-2]):
        i -= 2
    if i and tokens[i-1] in (".", "::"):
        return None
    receiver = "".join(tokens[i:end+1])
    return receiver if _ARGUMENT.fullmatch(receiver) else None


def _client_transfers(tokens, opening):
    """Reuse the SDK call parser for inline or named Client::new calls."""
    peers = {}
    try:
        for offset, (kind, predicate, _, _) in _calls(tokens[opening+1:-1], []):
            if kind == "cross_contract" and predicate["symbol"] == "transfer":
                peer = predicate["peer"]
                if _ARGUMENT.fullmatch(peer):
                    peers[opening+1+offset] = peer
    except (_Unsupported, IndexError, ValueError):
        return {}
    return peers


def _observations(source):
    try:
        tokens, spans, opening = _body(source)
    except (_Unsupported, ValueError):
        return
    peers = _client_transfers(tokens, opening) if "transfer" in tokens else {}
    start, previous = opening + 1, None
    for i in range(start, len(tokens)):
        token = tokens[i]
        if token in (";", "{", "}"):
            delta = _field_delta(tokens[start:i]) if token == ";" else None
            if delta:
                yield "field_delta", spans[start][1], delta
                if previous:
                    position, prior = previous
                    if (prior["field"] != delta["field"] and prior["change"] != delta["change"]
                            and prior["amount"] == delta["amount"]
                            and prior["amount"] not in (prior["field"], delta["field"])):
                        yield "conserved_pair", position, dict(fields=[prior["field"], delta["field"]],
                                                               amount=delta["amount"])
            previous = (spans[start][1], delta) if delta else None
            start = i + 1
        if i < 2 or tokens[i-1] != "." or tokens[i+1:i+2] != ["("]:
            continue
        fixed = _FIXED.fullmatch(token)
        if not fixed and token != "transfer":
            continue
        receiver = _receiver(tokens, i-2)
        if receiver is None and i not in peers:
            continue
        try:
            raw, _ = _args(tokens, i+1)
        except (_Unsupported, IndexError):
            continue
        if not all(_ARGUMENT.fullmatch(arg) or token == "transfer" and _ACCOUNT.fullmatch(arg) for arg in raw):
            continue
        args = [arg.removeprefix("&") for arg in raw]
        if fixed and len(args) in (2, 3):
            # A three-argument SDK form takes Env first. The last argument
            # is the scale, even when the divisor is the second operand.
            right, scale = args[-2:]
            multiplier, denominator = (right, scale) if fixed[1] == "mul" else (scale, right)
            yield "rounding", spans[i][1], dict(method=token, numerator=[receiver, multiplier],
                                                denominator=denominator, direction=fixed[2], scale=scale)
        elif token == "transfer" and len(args) == 3 and (i in peers or receiver.endswith("token_client")):
            yield "token_transfer", spans[i][1], dict(client=receiver, token=peers.get(i), sender=args[0],
                                                      recipient=args[1], amount=args[2])


def infer(scan, resolutions, closures, selected=None):
    """Group open local obligations per endpoint and operation, citing every site."""
    inventory = _inventory(scan)
    targets = sorted(inventory if selected is None else set(selected))
    require(set(targets) <= inventory.keys(), "unknown accounting target")
    rows = []
    cache = {}
    for target in targets:
        resolved = resolutions.get(target, {})
        if resolved.get("status") != "resolved":
            continue
        closure = closures.get(target, {})
        groups = defaultdict(list)
        seen = set()
        helpers = closure.get("helpers", []) if closure.get("status") in ("complete", "partial") else []
        for item in [resolved, *helpers]:
            root = item is resolved
            source = item.get("method" if root else "source")
            if not source or not item.get("line") or not item.get("file"):
                continue
            digest = sha256(source.encode()).hexdigest()
            if digest != item.get("method_sha256" if root else "sha256"):
                continue
            if digest not in cache:
                cache[digest] = list(_observations(source))
            for kind, offset, observation in cache[digest]:
                line = item["line"] + source.count("\n", 0, offset)
                key = (kind, item["file"], digest, item["line"], offset)
                if key in seen:
                    continue
                seen.add(key)
                citation = f"{item['file']}#L{line} sha256={item['source_sha256']}"
                groups[kind].append(dict(observation, citation=citation, definition=target if root else item["path"],
                                         definition_sha256=digest, offset=offset, called_by=sorted(item.get("called_by", []))))
        for kind, sites in sorted(groups.items()):
            description, assumption = _RULES[kind]
            deps = dict(abi_sha256=fingerprint(inventory[target]), method_sha256=resolved["method_sha256"],
                        source_sha256=resolved["source_sha256"],
                        closure_sha256=closure.get("sha256"), closure_status=closure.get("status", "open"),
                        observations_sha256=fingerprint(sites))
            row = dict(id=f"accounting-{target.replace('::', '-')}-{kind}", kind="accounting",
                       entrypoints=[target], predicate=dict(operation=kind, observations=sites),
                       citation=" · ".join(dict.fromkeys(site["citation"] for site in sites)),
                       description=description, source="inferred", intent="inferred", locked=False,
                       dependencies=deps, dependencies_sha256=fingerprint(deps),
                       assumptions=["The cited expression is reached and resolves to the indicated operation.",
                                    assumption], status="open", proof="open", correspondence="open")
            if any(site["definition"] != target for site in sites):
                row["assumptions"].append("Helper arguments use local names. Their binding to endpoint inputs remains open.")
            row["sha256"] = fingerprint(row)
            rows.append(row)
    return rows
