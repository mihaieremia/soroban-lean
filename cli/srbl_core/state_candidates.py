"""Per-call storage postconditions from typed, ordered Rust effects.

These are draft goals. The signs in a goal describe the proposed accounting
relation, not the result of executing an SDK write. Multiple write sites can
have the same runtime key. A persisted map is its own accounting domain.
"""
from collections import Counter, defaultdict
from hashlib import sha256
import re

from . import effect_records, storage_effects, storage_helpers
from .effect_records import Get, Let, MapSet, Remove, Set
from .design import _inventory
from .evidence import fingerprint
from .execution import require


_INTEGER = r"[iu](?:32|64|128)"
_MAP_READ = re.compile(r"(\w+)\.get\((\w+)(?:\.clone\(\))?\)\.unwrap_or\((\w+)\)")
_BINARY = re.compile(r"(\w+)([+-])(\w+)")
_CHECKED = re.compile(r"(\w+)\.checked_(add|sub)\((\w+)\)\.unwrap\(\)")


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
    return groups


def _goals(row, fields):
    pairs = defaultdict(list)
    for (kind, storage, field, ty), sites in _updates(row, fields).items():
        keys = list(dict.fromkeys(s["key"] for s in sites))
        label = f"{storage} {field or kind} ({ty})"
        scope = dict(kind=kind, storage=storage, field=field, value_type=ty,
                     key_type="storage_key" if kind == "slot" else "Address")
        base = dict(domain="success", collection=scope, observations=sites)
        # lookup observes absence, whereas balance interprets absence as zero.
        frame = dict(forall="key", excluding=keys, eq=[{"lookup": "post"}, {"lookup": "pre"}])
        yield (dict(base, operation="storage_frame", relation=frame),
               f"Preserve every unrelated entry in {label}, including absence. "
               f"Exclude the runtime keys of {', '.join(keys)}.")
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
        elif kind in ("slot", "map"):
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


def infer(scan, resolutions, closures, selected=None):
    return analyze(scan, resolutions, closures, selected)[0]


def analyze(scan, resolutions, closures, selected=None):
    """Return sealed, source-cited drafts for straight-line methods with ABI-checked outputs."""
    inventory = _inventory(scan)
    targets = sorted(inventory if selected is None else set(selected))
    require(set(targets) <= inventory.keys(), "unknown storage candidate target")
    rows, coverage = [], {}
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
        analysis = storage_effects.extract(source, [name], address_keys=True)
        closure = closures.get(target, {})
        sites = storage_helpers.observations(closure)
        if sites:
            detail["helper_effects"] = sites
        chain = []
        if analysis["status"] != "supported":
            forwarded = storage_helpers.forwarded(source, name, closure)
            if forwarded:
                analysis, chain = forwarded
                detail["helper_calls"] = chain
        if analysis["status"] != "supported":
            detail.update(status="unsupported_effects", diagnostics=analysis["diagnostics"])
            continue
        row = analysis["endpoints"][name]
        args = [(k, v.lower()) for k, v in row["inputs"].items()]
        detail["status"] = "unsupported_or_mismatched_signature"
        if (not storage_effects.matches_output(row, abi["outputs"]) or
                args != [(arg["name"], arg["type"]) for arg in abi["inputs"]]):
            continue
        deps = dict(abi_sha256=fingerprint(abi), method_sha256=pin, source_sha256=site["source_sha256"],
                    effects_sha256=fingerprint(analysis), closure_status=closure.get("status", "open"),
                    closure_sha256=closure.get("sha256"))
        detail["status"] = "no_supported_update"
        if chain:
            deps["helper_calls"] = chain
        guards = site.get("guards", [])
        if guards:
            # The literal method omits guard checks that run before it.
            deps["guards"] = [dict(attribute=g["attribute"], version=g["version"]) for g in guards]
            detail["assumptions"] = site["assumptions"]
        for predicate, description in _goals(row, analysis["fields"]):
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
            if chain:
                item["citation"] += " → " + " → ".join(h["citation"] for h in chain)
                item["assumptions"][-1] = ("Forwarded arguments follow the cited direct calls. "
                                           "SDK, host and token balance correspondence remain open.")
            item["sha256"] = fingerprint(item)
            rows.append(item)
            detail["status"] = "drafted"
            detail["drafts"] += 1
    return rows, coverage
