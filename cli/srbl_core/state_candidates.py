"""Per-call storage postconditions from typed, ordered Rust effects.

These are draft goals. The signs in a goal describe the proposed accounting
relation, not the result of executing an SDK write. Multiple write sites can
have the same runtime key. A persisted map is its own accounting domain.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import json
import re

from . import effect_records, keyed_drafts, storage_effects, storage_helpers
from .effect_records import Get, Let, MapSet, Remove, Set
from .design import _inventory
from .evidence import fingerprint
from .execution import require


_INTEGER = r"[iu](?:32|64|128)"
_MAP_READ = re.compile(r"(\w+)\.get\((\w+)(?:\.clone\(\))?\)\.unwrap_or\((\w+)\)")
_BINARY = re.compile(r"(\w+)([+-])(\w+)")
_CHECKED = re.compile(r"(\w+)\.checked_(add|sub)\((\w+)\)\.unwrap\(\)")
# A struct entry read that aborts on absence, and a one-member update of it.
RECORD_READ = re.compile(r"(\w+)\.get\((\w+)(?:\.clone\(\))?\)\."
                         r"(?:unwrap(?:_optimized)?\(\)|unwrap_or_else\(\|\|panic(?:_with_error)?!\(.*\)\)|expect\(.*\))")
MEMBER_UPDATE = re.compile(r"(\w+)\.(\w+)(?:([+-])(\w+)|\.checked_(add|sub)\((\w+)\)\.unwrap(?:_optimized)?\(\))")
ASSUMPTIONS = {
    "guard": "Assertions are not modeled: each draft concerns a call that passes them.",
    "value": "Computed locals are uninterpreted: a draft over them must hold for every value they could take.",
    "external_call": "Cross-contract calls cannot write this contract's storage, because Soroban rejects "
                     "contract re-entry. They are frame-irrelevant to every draft here.",
    "call": "Calls to local helpers whose cited sources reach no storage write leave stored values unchanged.",
    "token_call": "Token-client calls resolve, by their Charon type path, to the SAC or OpenZeppelin "
                  "fungible interface. They cannot write this contract's storage, because Soroban rejects "
                  "contract re-entry.",
    "branch": "Branches whose arms write no storage and mutate no tracked local are frames for the storage "
              "drafts here; which arm runs is not modeled.",
    "ttl": "TTL extensions and events do not change stored values.",
    "event": "TTL extensions and events do not change stored values.",
    "inlined": "Inlined local helpers follow their cited, content-pinned sources. Library calls outside the "
               "crate do not write this contract's storage.",
    "result": "The endpoint returns Result<T, E>: a call that returns Err fails and the host rolls back every "
              "effect, so each draft concerns the Ok path. Each `if C { return Err(..) }` is the guard !C, and "
              "the Ok value is the call's result.",
}


CUSTODY_ASSUMPTIONS = [
    "Each move's call site resolves to the SAC or OpenZeppelin fungible client interface. That fixes the "
    "interface, not the contract behind it: the runtime token addresses are unchecked arguments.",
    "checked_under_model holds only if every token address passed at runtime is a Stellar Asset Contract or an "
    "unmodified OpenZeppelin FungibleToken, so a successful call moves exactly its amount (Custody.MoveEffect). "
    "Fee-on-transfer, rebasing, clawback-enabled or arbitrary SEP-41 tokens void it unless each admitted "
    "token is verified separately.",
    "The holder is e.current_contract_address(). Addresses outside the exclusions below may alias it.",
    "Only the listed moves change the contract's custody within the call.",
]
# Each excluded aliasing is stated where it is used, so a reader sees why it is outside the search.
CUSTODY_SELF_CALL = ("No token operand is the contract: a token call on the contract's own address would "
                     "be a self-call, which requires re-entry and the host forbids it.")
CUSTODY_SELF_AUTH = ("The contract is not an authorized caller ({names}): its Wasm exports no __check_auth, so "
                     "it satisfies its own require_auth only as the direct invoker, which requires re-entry and "
                     "the host forbids it.")
CUSTODY_AUTH_ALIASES = ("Authorizing addresses may be the contract: its Wasm exports __check_auth or its exports "
                        "were not read, so a pre-verified authorization entry can satisfy its require_auth "
                        "without re-entry. The search lets them alias it.")


def record_update(value, variable, amounts):
    """(member, sign, amount) of `variable.member ± amount`, else None."""
    match = MEMBER_UPDATE.fullmatch(value)
    if not match or match[1] != variable:
        return None
    op, amount = (match[3], match[4]) if match[3] else (match[5], match[6])
    if amount not in amounts:
        return None
    return match[2], 1 if op in ("+", "add") else -1, amount


def _zero(raw, ty):
    return re.fullmatch(r"0(?:0|_)*(?:" + ty + r")?", raw) is not None


def _updates(row, fields):
    """Trace reads to typed additions/subtractions and the enclosing ledger write.

    Effect ordinals refer to the unfiltered endpoint inventory. Unsupported
    arithmetic still permits a frame goal if the written keys are known.
    """
    inputs = row["inputs"]
    effects = effect_records.of(row)
    origins, maps = {}, {}
    groups = defaultdict(list)
    # Struct-valued maps: readable map locals, entry locals and their updates.
    sources, entries, sources_struct, records, record_groups = {}, {}, {}, {}, []
    members = row.get("record_members", {})
    local_types = row.get("local_types", {})

    def origin(expr):
        if expr.startswith("(") and expr.endswith(")"):
            expr = expr[1:-1]
        term = _BINARY.fullmatch(expr) or _CHECKED.fullmatch(expr)
        if not term:
            return origins.get(expr)
        prior = origins.get(term[1])
        if prior and "sign" not in prior and inputs.get(term[3]) == prior["type"]:
            return dict(prior, sign=1 if term[2] in ("+", "add") else -1, amount=term[3])

    def record(field, key, ty, kind, value, write, commit):
        info = fields[field]
        domain = (kind, info["storage"], info["key"] if kind == "map" else None, ty)
        site = dict(key=key, write=write, commit=commit)
        change = origin(value)
        if change and "sign" in change and (change["field"], change["key"]) == (field, key):
            site.update(read=change["read"], sign=change["sign"], amount=change["amount"])
        groups[domain].append(site)

    for i, effect in enumerate(effects):
        if isinstance(effect, Let) and RECORD_READ.fullmatch(effect.value):
            match = RECORD_READ.fullmatch(effect.value)
            if match[1] in sources and inputs.get(match[2]) == "Address":
                entries[effect.bind] = dict(source=sources[match[1]], key=match[2], read=i, updates=[])
            continue
        if isinstance(effect, effect_records.FieldSet):
            if effect.variable in entries:
                entry = entries[effect.variable]
                struct = sources_struct.get(entry["source"])
                ty = members.get(f"{struct}.{effect.member}")
                amounts = {n for n, t in inputs.items() if t == ty} | {
                    e.bind for e in effects[:i] if isinstance(e, effect_records.Opaque) and e.kind == "value"
                    and e.bind and local_types.get(e.bind) == ty}
                entry["updates"].append(ty and re.fullmatch(_INTEGER, ty)
                                        and record_update(effect.value, effect.variable, amounts))
            continue
        if isinstance(effect, MapSet) and effect.variable in records:
            field, commit = records[effect.variable]
            key = effect.index.removesuffix(".clone()")
            if i >= commit:
                continue
            if inputs.get(key) != "Address":
                return {}
            info = fields[field]
            entry = entries.get(effect.value)
            update = entry and len(entry["updates"]) == 1 and entry["updates"][0]
            struct = info["type"][len("Map<Address,"):-1]
            member = update[0] if update else None
            ty = members.get(f"{struct}.{member}") if member else struct
            site = dict(key=key, write=i, commit=commit)
            if update and entry["key"] == key and entry["source"] == field:
                site.update(read=entry["read"], sign=update[1], amount=update[2])
            record_groups.append((field, member, ty, site))
            continue
        if isinstance(effect, Let):
            match = _MAP_READ.fullmatch(effect.value)
            if match and match[1] in maps:
                field, ty, _ = maps[match[1]]
                if inputs.get(match[2]) == "Address" and _zero(match[3], ty):
                    origins[effect.bind] = dict(field=field, key=match[2], type=ty, read=i)
            else:
                origins[effect.bind] = origin(effect.value)
        elif isinstance(effect, MapSet) and effect.variable in maps:
            var = effect.variable
            field, ty, commit = maps[var]
            key = effect.index.removesuffix(".clone()")
            if i < commit and inputs.get(key) == "Address":
                record(field, key, ty, "map", effect.value, i, commit)
            elif i < commit:
                # A partial key set would make the frame's exclusion list wrong.
                return {}
        elif isinstance(effect, (Get, Set, Remove)):
            field = effect.field
            info = fields[field]
            ty = info["type"]
            map_type = re.fullmatch(r"Map<Address,(" + _INTEGER + r")>", ty)
            struct = re.fullmatch(r"Map<Address,([A-Z]\w*)>", ty)
            if struct and isinstance(effect, Get) and effect.default is None and effect.bind is not None:
                sources[effect.bind] = field
                sources_struct[field] = struct[1]
                commits = [(j, e) for j, e in enumerate(effects)
                           if isinstance(e, effect_records.Write) and e.field == field]
                if len(commits) == 1 and commits[0][0] > i and effect_records.value_of(commits[0][1]) == effect.bind:
                    records[effect.bind] = field, commits[0][0]
                continue
            if map_type and isinstance(effect, Get) and effect.default is None:
                # A local update matters only if this exact map returns to the
                # same field, once. Never infer persistence from Map.set alone.
                commits = [(j, e) for j, e in enumerate(effects)
                           if isinstance(e, effect_records.Write) and e.field == field]
                if len(commits) == 1 and effect.bind is not None:
                    j, final = commits[0]
                    var = effect.bind
                    if j > i and effect_records.value_of(final) == var:
                        maps[var] = field, map_type[1], j
            if not re.fullmatch(_INTEGER, ty):
                continue
            key = effect.address if effect.address is not None else info["key"]
            if isinstance(effect, Get):
                # A read returned without a binding cannot originate a later delta.
                if effect.bind is not None and _zero(effect.default or "0", ty):
                    origins[effect.bind] = dict(field=field, key=key, type=ty, read=i)
            else:
                kind = "address" if effect.address is not None else "slot"
                record(field, key, ty, kind, effect_records.value_of(effect) or "", i, i)
    # One domain per struct map. A reconciliation needs one updated member.
    by_field = defaultdict(list)
    for field, member, ty, site in record_groups:
        by_field[field].append((member, ty, site))
    for field, rows in by_field.items():
        info = fields[field]
        named = {(m, t) for m, t, _ in rows if m}
        if len(named) == 1 and all(m for m, _, _ in rows):
            (member, ty), = named
        else:
            member, ty = None, info["type"][len("Map<Address,"):-1]
            for _, _, site in rows:
                for k in ("read", "sign", "amount"):
                    site.pop(k, None)
        groups["map", info["storage"], info["key"], ty, member] = [site for _, _, site in rows]
    return groups


def wasm_exports(path):
    """Exported function names of a Wasm module, or None if it cannot be read."""
    try:
        data = Path(path).read_bytes()
    except OSError:
        return None
    if data[:8] != b"\0asm\x01\0\0\0":
        return None

    def byte(i):
        if i >= len(data):
            raise ValueError("truncated Wasm")
        return data[i]

    def leb(i):
        value = shift = 0
        while True:
            b = byte(i)
            i += 1
            value |= (b & 0x7F) << shift
            shift += 7
            if not b & 0x80:
                return value, i

    try:
        i, names = 8, []
        while i < len(data):
            section = byte(i)
            size, i = leb(i + 1)
            end = i + size
            if section == 7:
                count, i = leb(i)
                for _ in range(count):
                    length, i = leb(i)
                    if i + length > len(data):
                        raise ValueError("truncated Wasm")
                    name = data[i:i + length].decode()
                    kind = byte(i + length)
                    _, i = leb(i + length + 1)
                    if kind == 0:
                        names.append(name)
            i = end
        return names
    except (ValueError, UnicodeDecodeError):
        return None


def _custody(row, keys, self_auth=False):
    """The token moves of a method and the addresses that cannot be the contract, or None.

    A move needs an Address-argument token, Address-argument or contract
    holders and an integer argument or computed-local amount. At least one
    token must key the record. Any unrecognized cross-contract call declines.
    """
    inputs, local_types = row["inputs"], row.get("local_types", {})
    effects = effect_records.of(row)
    computed = {e.bind for e in effects if isinstance(e, (effect_records.Opaque, effect_records.TokenCall))
                and e.bind and re.fullmatch(_INTEGER, local_types.get(e.bind, ""))}
    if any(isinstance(e, effect_records.Opaque) and e.kind == "external_call" for e in effects):
        return None
    if row.get("untyped_client_calls", 0):
        # Some client call (another contract, a burn, an opaque helper) is not a typed move.
        return None
    moves, tokens = [], []
    holder = lambda a: a == effect_records.POOL or inputs.get(a) == "Address"
    for e in effects:
        if not isinstance(e, effect_records.TokenCall):
            continue
        if inputs.get(e.token) != "Address":
            return None
        tokens.append(e.token)
        args = e.operands()
        if e.method in ("transfer", "transfer_from"):
            src, dst, amount = args[-3:]
            if not (holder(src) and holder(dst)) or not (re.fullmatch(_INTEGER, inputs.get(amount, "")) or
                                                         amount in computed):
                return None
            moves.append(dict(token=e.token, src=src, dst=dst, amount=amount))
    if not moves or not set(keys) & {m["token"] for m in moves}:
        return None
    # A token call on the contract's own address is re-entry. Without __check_auth the contract
    # authorizes only as the direct invoker, which re-entry would also need.
    authorized = [e.address for e in effects if isinstance(e, effect_records.RequireAuth)] if self_auth else []
    return moves, list(dict.fromkeys(tokens + authorized))


def _entry_type(fields, storage, key):
    """The entry struct of the struct-valued map stored under this key."""
    for info in fields.values():
        if info["storage"] == storage and info["key"] == key:
            return info["type"][len("Map<Address,"):-1]
    return None


def _goals(row, fields, self_auth=False):
    pairs = defaultdict(list)
    for domain, sites in _updates(row, fields).items():
        kind, storage, field, ty = domain[:4]
        member = domain[4] if len(domain) > 4 else None
        keys = list(dict.fromkeys(s["key"] for s in sites))
        label = f"{storage} {field or kind}{'.' + member if member else ''} ({ty})"
        entries = f"{storage} {field or kind} ({_entry_type(fields, storage, field)})" if len(domain) > 4 else label
        scope = dict(kind=kind, storage=storage, field=field, value_type=ty,
                     key_type="storage_key" if kind == "slot" else "Address")
        if len(domain) > 4:
            # A struct-valued map: the frame keeps whole entries, balances read one member.
            scope["entry_type"] = _entry_type(fields, storage, field)
            if member:
                scope["member"] = member
        base = dict(domain="success", collection=scope, observations=sites)
        # lookup observes absence, whereas balance interprets absence as zero.
        frame = dict(forall="key", excluding=keys, eq=[{"lookup": "post"}, {"lookup": "pre"}])
        yield (dict(base, operation="storage_frame", relation=frame),
               f"Preserve every unrelated entry in {entries}, including absence. "
               f"Exclude the runtime keys of {', '.join(keys)}.")
        if kind == "map" and (len(domain) == 4 or member):
            custody = _custody(row, keys, self_auth)
            if custody:
                moves, distinct = custody
                relation = dict(forall="token", missing=0, arithmetic="Int", holder="current_contract_address",
                                eq=[{"sub": [{"balance": "post"}, {"balance": "pre"}]},
                                    {"custody_delta": "moves"}])
                listed = ", ".join(f"{m['token']} {m['src']}→{m['dst']} {m['amount']}" for m in moves)
                yield (dict(base, operation="record_tracks_custody", moves=moves, distinct_from_pool=distinct,
                            relation=relation),
                       f"Track custody: each {label} entry changes by the contract's net balance change of "
                       f"that token ({listed}). Include every move when tokens or holders coincide.")
        if not all("sign" in site for site in sites):
            continue
        terms = [{k: site[k] for k in ("key", "amount", "sign")} for site in sites]
        relation = dict(forall="key", missing=0, arithmetic="Int",
                        eq=[{"balance": "post"}, {"add": [{"balance": "pre"}, {"sum_matching_key": terms}]}])
        changes = ", ".join(f"{t['key']} {'+' if t['sign'] == 1 else '−'} {t['amount']}" for t in terms)
        yield (dict(base, operation="storage_reconciliation", relation=relation),
               f"Reconcile each {label} balance with its initial value and all matching changes "
               f"({changes}). Include every change when keys coincide.")
        coefficients = Counter()
        for term in terms:
            coefficients[term["amount"]] += term["sign"]
        changes_by_arg = tuple(sorted((arg, n) for arg, n in coefficients.items() if n))
        if not changes_by_arg:
            relation = dict(over="distinct_runtime_keys", missing=0, arithmetic="Int",
                            eq=[{"sum_balances": "post"}, {"sum_balances": "pre"}])
            yield (dict(base, operation="storage_conservation", relation=relation),
                   f"Preserve the total of {label} balances, counting each runtime key once.")
        elif kind in ("slot", "map") and len(domain) == 4:
            pairs[storage, ty, changes_by_arg].append((scope, sites))

    # A unique pairing with the same nonzero linear change can preserve an
    # existing aggregate equality. It says nothing about initial issuance.
    for (storage, ty, _), groups in pairs.items():
        by_kind = {s["kind"]: (s, sites) for s, sites in groups}
        if len(groups) != 2 or by_kind.keys() != {"slot", "map"}:
            continue
        balances, entries = by_kind["map"]
        _, slots = by_kind["slot"]
        if len({s["key"] for s in slots}) != 1:
            continue
        total = slots[0]["key"]
        scope = dict(kind="slot_and_map", storage=storage, total=total,
                     field=balances["field"], value_type=ty, key_type="Address")
        relation = dict(over="distinct_runtime_keys", missing=0, arithmetic="Int",
                        eq=[{"sub": [{"total": "post"}, {"total": "pre"}]},
                            {"sub": [{"sum_balances": "post"}, {"sum_balances": "pre"}]}])
        predicate = dict(operation="storage_total_reconciliation", domain="success", collection=scope,
                         observations=dict(total=slots, balances=entries), relation=relation)
        yield (predicate, f"Check that {storage} {total} changes by the same amount as the sum of "
               f"{balances['field']} entries ({ty}). Initial equality remains a separate goal.")


NO_STORAGE_EFFECTS = "extraction completed with no storage effects"


def _effect_free(analysis, name):
    """The whole method parsed, it names no storage field, and every effect is inert.

    Inert means a local binding, an authorization check, or an opaque value
    without any call or macro (a constant). Anything else, including TTL
    extensions and calls that could reach storage, is not effect-free.
    """
    if analysis is None or analysis["diagnostics"] != ["no typed storage fields found"] or analysis["fields"]:
        return False
    method = analysis["endpoints"].get(name, {})
    if method.get("status") == "blocked" or "effects" not in method:
        return False
    for e in method["effects"]:
        if e["op"] in ("let", "require_auth"):
            continue
        if (e["op"] == "opaque" and e.get("kind") == "value" and not e.get("helpers")
                and not re.search(r"[(!]", e.get("text", ""))):
            continue
        return False
    return True


def extract(source, name, closure, guarded=False):
    """The base inventory, a forwarded chain, then a helper-expanded inventory.

    Returns (analysis, forwarded chain, inlined chain). The earlier forms win,
    so methods inside the base subset keep their exact analyses.
    """
    analysis = storage_effects.extract(source, [name], address_keys=True)
    if analysis["status"] == "supported":
        return analysis, [], []
    if _effect_free(analysis, name):
        return dict(analysis, status="supported", diagnostics=[], effect_free=True), [], []
    forwarded = storage_helpers.forwarded(source, name, closure)
    if forwarded:
        return forwarded[0], forwarded[1], []
    # Token-calling helpers are spliced too when the result still parses, so
    # their transfers become typed custody effects; otherwise they stay opaque.
    expanded, chain = storage_helpers.extended(source, name, closure, tokens=True, guarded=guarded)
    if expanded and expanded["status"] == "supported":
        return expanded, [], chain
    expanded, chain = storage_helpers.extended(source, name, closure, guarded=guarded)
    if expanded and expanded["status"] == "supported":
        return expanded, [], chain
    if _effect_free(expanded, name):
        # Only a complete parse with no storage at all; a parse that stopped stays unsupported.
        return dict(expanded, status="supported", diagnostics=[], effect_free=True), [], chain
    reasons = expanded["diagnostics"] if expanded else [chain] if chain else []
    return dict(analysis, diagnostics=analysis["diagnostics"] + ["helper-expanded: " + r for r in reasons]), [], []


EVENT_GAPS = ("Generated #[contractevent] declarations are outside the helper closure. Events are not modeled; "
              "they publish and write no storage.")


LEG = ("The method runs one leg per batch entry ({leg}). The runner asserts that no two entries name one "
       "market ({citation}), so each market's storage changes in at most one leg, and a per-leg draft is "
       "the per-call draft for that market. Batch results and the batch event are not modeled.")


def _base_assumptions():
    return ["One successful call with live entries and no external modifications.",
            "Storage codecs preserve key equality. Address arguments may coincide.",
            "Numeric changes require checked arithmetic and a common accounting unit.",
            "Only direct storage effects are considered. SDK, host and token balance "
            "correspondence remain open."]


PATHS = ("The leg splits at guard-clause early returns into complementary paths, so the paths are "
         "exhaustive. Each draft holds on its stated path condition; conditions are source expressions and "
         "are not otherwise interpreted.")


def _path_rows(target, site, abi, pin, closure, leg, inlined, detail):
    """Keyed-member drafts per path of a multi-path leg; coverage records every path.

    Coverage is `complete` only if every path extracts and drafts; otherwise
    `partial`, and the failing paths carry their reasons. Partial coverage is
    never reported as settled for the method.
    """
    rows, report = [], []
    name = abi["name"]
    guards = site.get("guards", [])
    count = len(leg["paths"])
    for index, (analysis, conditions) in enumerate(leg["paths"]):
        entry = dict(index=index, conditions=conditions, drafts=0)
        report.append(entry)
        if analysis["status"] != "supported":
            entry.update(status="unsupported_effects", diagnostics=analysis["diagnostics"])
            continue
        row = analysis["endpoints"][name]
        expected = [(arg["name"], _abi_type(arg["type"])) for arg in abi["inputs"]]
        args = [(k, _row_type(v)) for k, v in row["inputs"].items()]
        vectors = [(n, t) for n, t in expected if n not in dict(args)]
        if not (len(vectors) == 1 and args == [(n, t) for n, t in expected if n in dict(args)]
                + [("entry", leg["entry_type"])]):
            entry.update(status="unsupported_or_mismatched_signature")
            continue
        deps = dict(abi_sha256=fingerprint(abi), method_sha256=pin, source_sha256=site["source_sha256"],
                    effects_sha256=fingerprint(analysis), closure_status=closure.get("status", "open"),
                    closure_sha256=closure.get("sha256"), inlined_helpers=inlined,
                    batch_leg={k: leg[k] for k in ("leg", "runner", "unique_markets", "entry_type")},
                    path=dict(index=index, of=count, conditions=conditions))
        if guards:
            deps["guards"] = [dict(attribute=g["attribute"], version=g["version"]) for g in guards]
        goals = list(keyed_drafts.goals(row, analysis["fields"]))
        entry["keyed_members"] = keyed_drafts.goals.reasons
        entry["status"] = "drafted" if goals else "no_supported_update"
        extra = opaque_assumptions(row, inlined) + [
            LEG.format(leg=leg["leg"], citation=leg["unique_markets"]), PATHS]
        for predicate, description in goals:
            predicate["path"] = dict(index=index, of=count, conditions=conditions)
            text = " and ".join(f"{'' if c['holds'] else 'not '}({c['condition']})" for c in conditions)
            key = fingerprint([target, predicate["collection"], predicate["operation"], index, conditions])
            item = dict(id=f"state-{predicate['operation']}-{key[:20]}", kind="accounting",
                        entrypoints=[target], predicate=predicate,
                        description=f"On path {index + 1}/{count} ({text or 'unconditional'}): {description}",
                        citation=f"{site['file']}#L{site['line']} sha256={site['source_sha256']} → "
                                 + " → ".join(h["citation"] for h in inlined),
                        source="inferred", intent="inferred", locked=False, status="open", proof="open",
                        correspondence="open", dependencies=deps, dependencies_sha256=fingerprint(deps),
                        assumptions=[f"#[{g['attribute']}] ({g['assumption']}): {g['precondition']}. The macro "
                                     f"check is outside the cited method; its {g['model']} correspondence is open."
                                     for g in guards] + _base_assumptions()[:-1] + [
                            "Inlined helper effects follow the cited sources. SDK, host and token balance "
                            "correspondence remain open."] + extra)
            item["sha256"] = fingerprint(item)
            rows.append(item)
            entry["drafts"] += 1
    detail["paths"] = report
    complete = all(e.get("status") == "drafted" for e in report)
    detail["path_coverage"] = "complete" if complete else "partial"
    detail["drafts"] = sum(e["drafts"] for e in report)
    detail["status"] = ("drafted" if complete else "drafted_partial_paths" if detail["drafts"]
                        else "unsupported_effects")
    if not complete:
        detail["diagnostics"] = [f"path {e['index'] + 1}/{count}: " + "; ".join(
            e.get("diagnostics") or e.get("keyed_members") or [e.get("status", "")])
            for e in report if e.get("status") != "drafted"]
    return rows


def extract_leg(source, name, closure, guarded):
    """The per-entry leg of a batch endpoint: (leg info, analysis, inlined chain) or (None, None, None).

    A leg with several paths returns the analysis list [(analysis, conditions)] in info["paths"] and
    analysis None.
    """
    found = storage_helpers.batch_leg(source, name, closure)
    if found is None:
        return None, None, None
    leg_source, info = found
    match = re.search(r"entry: (\w+)\)", leg_source)
    info = dict(info, entry_type=match[1] if match else None)
    analysis, chain = storage_helpers.extended(leg_source, name, closure, tokens=True, guarded=guarded,
                                               runner=info["runner"])
    if analysis is None and chain and "path-sensitive analysis is required" in chain:
        paths, chain = storage_helpers.extended_paths(leg_source, name, closure, tokens=True, guarded=guarded,
                                                      runner=info["runner"])
        if paths is not None:
            return dict(info, paths=paths), None, chain
    if analysis is None:
        return dict(info, reason=chain or "leg expansion declined"), None, None
    return info, analysis, chain


def opaque_assumptions(row, inlined):
    kinds = {e.kind for e in effect_records.of(row) if isinstance(e, effect_records.Opaque)}
    if any(isinstance(e, effect_records.TokenCall) for e in effect_records.of(row)):
        kinds.add("token_call")
    if inlined:
        kinds.add("inlined")
    if row.get("error_type"):
        kinds.add("result")
    return list(dict.fromkeys(ASSUMPTIONS[k] for k in ("inlined", "result", "guard", "branch", "value", "call",
                                                        "external_call", "token_call", "ttl", "event")
                              if k in kinds))


def _row_type(ty):
    """An extracted input type in _abi_type's form: scalar name, struct name, or container JSON."""
    if storage_effects._struct(ty):
        return ty
    if "<" in ty and not ty.startswith("Map<"):
        shape = storage_effects.abi_shape(ty)
        return json.dumps(shape, sort_keys=True) if shape is not None else ty
    return ty.lower()


def _abi_type(ty):
    """A scalar ABI type, or the name of a contracttype (`{"udt": {"name": ...}}`).

    Containers (vec, option, bytes_n, map) compare as canonical JSON, the same
    form _row_type gives an extracted container type."""
    if isinstance(ty, dict) and isinstance(ty.get("udt"), dict):
        return ty["udt"].get("name")
    if isinstance(ty, dict) and set(ty) <= {"vec", "option", "bytes_n", "map"} and len(ty) == 1:
        return json.dumps(ty, sort_keys=True)
    return ty


def infer(scan, resolutions, closures, selected=None):
    return analyze(scan, resolutions, closures, selected)[0]


def analyze(scan, resolutions, closures, selected=None):
    """Return sealed, source-cited drafts for straight-line methods with ABI-checked outputs."""
    inventory = _inventory(scan)
    targets = sorted(inventory if selected is None else set(selected))
    require(set(targets) <= inventory.keys(), "unknown storage candidate target")
    rows, coverage = [], {}
    self_auth = {}
    for package, project in scan["packages"].items():
        wasm = (project.get("wasm") or {}).get("path")
        exports = None
        if isinstance(wasm, str):
            path = Path(wasm)
            exports = wasm_exports(path if path.is_absolute() else Path(scan["workspace"]) / path)
        self_auth[package] = exports is not None and "__check_auth" not in exports
    for target in targets:
        detail = dict(status="unresolved_source", drafts=0, outputs=inventory[target].get("outputs"))
        coverage[target] = detail
        site = resolutions.get(target, {})
        if site.get("status") != "resolved":
            continue
        method = site["method"]
        pin = sha256(method.encode()).hexdigest()
        require(pin == site["method_sha256"], "changed storage candidate source")
        abi = inventory[target]
        name = abi["name"]
        detail["status"] = "invalid_abi"
        if not isinstance(abi.get("outputs"), list) or not isinstance(abi.get("inputs"), list):
            continue
        source = "pub " + method if site.get("trait_impl") and re.match(r"fn\b", method) else method
        closure = closures.get(target, {})
        sites = storage_helpers.observations(closure)
        if sites:
            detail["helper_effects"] = sites
        analysis, chain, inlined = extract(source, name, closure, bool(site.get("guards")))
        leg = None
        if analysis["status"] != "supported":
            leg, leg_analysis, leg_inlined = extract_leg(source, name, closure, bool(site.get("guards")))
            if leg is not None and leg.get("paths"):
                detail["leg"] = {k: v for k, v in leg.items() if k != "paths"}
                detail["inlined_helpers"] = leg_inlined
                rows.extend(_path_rows(target, site, abi, pin, closure, leg, leg_inlined, detail))
                continue
            if leg_analysis is not None and leg_analysis["status"] == "supported":
                analysis, inlined = leg_analysis, leg_inlined
                detail["leg"] = leg
            elif leg is not None:
                detail["leg"] = leg
                analysis = dict(analysis, diagnostics=analysis["diagnostics"] + [
                    "batch leg: " + d for d in (leg_analysis or {}).get("diagnostics", [leg.get("reason", "")])])
        if chain:
            detail["helper_calls"] = chain
        if inlined:
            detail["inlined_helpers"] = inlined
        if analysis["status"] != "supported":
            detail.update(status="unsupported_effects", diagnostics=analysis["diagnostics"])
            continue
        row = analysis["endpoints"][name]
        args = [(k, _row_type(v)) for k, v in row["inputs"].items()]
        detail["status"] = "unsupported_or_mismatched_signature"
        expected = [(arg["name"], _abi_type(arg["type"])) for arg in abi["inputs"]]
        if "leg" in detail:
            # The leg takes one batch element in place of the entries vector.
            vectors = [(n, t) for n, t in expected if n not in dict(args)]
            expected = [(n, t) for n, t in expected if n in dict(args)] + [("entry", detail["leg"]["entry_type"])]
            ok = len(vectors) == 1 and args == expected
        else:
            ok = storage_effects.matches_output(row, abi["outputs"]) and args == expected
        if not ok:
            continue
        deps = dict(abi_sha256=fingerprint(abi), method_sha256=pin, source_sha256=site["source_sha256"],
                    effects_sha256=fingerprint(analysis), closure_status=closure.get("status", "open"),
                    closure_sha256=closure.get("sha256"))
        detail["status"] = "no_supported_update"
        if analysis.get("effect_free"):
            # Nothing to draft, check or settle: the endpoint touches no storage.
            detail["diagnostics"] = [NO_STORAGE_EFFECTS]
            continue
        if chain:
            deps["helper_calls"] = chain
        guards = site.get("guards", [])
        if guards:
            # The literal method omits guard checks that run before it.
            deps["guards"] = [dict(attribute=g["attribute"], version=g["version"]) for g in guards]
            detail["assumptions"] = site["assumptions"]
        if inlined:
            deps["inlined_helpers"] = inlined
        extra = opaque_assumptions(row, inlined)
        if "leg" in detail:
            deps["batch_leg"] = {k: detail["leg"][k] for k in ("leg", "runner", "unique_markets", "entry_type")}
            extra.append(LEG.format(leg=detail["leg"]["leg"], citation=detail["leg"]["unique_markets"]))
        excluded = self_auth.get(target.split("::")[0], False)
        if excluded and any(isinstance(e, effect_records.TokenCall) for e in effect_records.of(row)):
            deps["self_auth_exclusion"] = True
        if inlined and any("::publish:" in g or "::spec_shaking_marker:" in g
                           for g in storage_helpers.closure_gaps(closure, bool(guards))[1]):
            extra.append(EVENT_GAPS)
        goals = list(_goals(row, analysis["fields"], deps.get("self_auth_exclusion", False)))
        goals += list(keyed_drafts.goals(row, analysis["fields"]))
        if keyed_drafts.goals.reasons:
            detail["keyed_members"] = keyed_drafts.goals.reasons
        if not goals and inlined:
            names = ", ".join(helper["path"] for helper in inlined)
            detail["diagnostics"] = [f"inlined storage helper {names} leaves no supported single-commit update"]
        for predicate, description in goals:
            if row["output"] is not None:
                predicate["result"] = dict(abi=abi["outputs"], expressions=row.get("result_expressions"))
            key = fingerprint([target, predicate["collection"], predicate["operation"]])
            item = dict(id=f"state-{predicate['operation']}-{key[:20]}", kind="accounting",
                        entrypoints=[target], predicate=predicate, description=description,
                        citation=f"{site['file']}#L{site['line']} sha256={site['source_sha256']}",
                        source="inferred", intent="inferred", locked=False, status="open",
                        proof="open", correspondence="open", dependencies=deps,
                        dependencies_sha256=fingerprint(deps),
                        assumptions=["One successful call with live entries and no external modifications.",
                                     "Storage codecs preserve key equality. Address arguments may coincide.",
                                     "Numeric changes require checked arithmetic and a common accounting unit.",
                                     "Only direct storage effects are considered. SDK, host and token balance "
                                     "correspondence remain open."])
            item["assumptions"][:0] = [f"#[{g['attribute']}] ({g['assumption']}): {g['precondition']}. "
                                       f"The macro check is outside the cited method; its {g['model']} "
                                       "correspondence is open." for g in guards]
            if inlined:
                item["citation"] += " → " + " → ".join(h["citation"] for h in inlined)
                item["assumptions"][-1] = ("Inlined helper effects follow the cited sources. "
                                           "SDK, host and token balance correspondence remain open.")
            item["assumptions"] += extra
            if predicate["operation"] == "record_tracks_custody":
                item["assumptions"] += CUSTODY_ASSUMPTIONS + [CUSTODY_SELF_CALL]
                authorized = [n for n in predicate["distinct_from_pool"]
                              if n not in {m["token"] for m in predicate["moves"]}]
                if authorized:
                    item["assumptions"].append(CUSTODY_SELF_AUTH.format(names=", ".join(authorized)))
                elif any(isinstance(e, effect_records.RequireAuth) for e in effect_records.of(row)):
                    item["assumptions"].append(CUSTODY_AUTH_ALIASES)
            if chain:
                item["citation"] += " → " + " → ".join(h["citation"] for h in chain)
                item["assumptions"][-1] = ("Forwarded arguments follow the cited direct calls. "
                                           "SDK, host and token balance correspondence remain open.")
            item["sha256"] = fingerprint(item)
            rows.append(item)
            detail["status"] = "drafted"
            detail["drafts"] += 1
    return rows, coverage
