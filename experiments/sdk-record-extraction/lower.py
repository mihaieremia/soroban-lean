"""Expand only the frozen registry's six field and variant descriptor constants.

This is a conditional LLBC transformation. It does not justify static lifetime
changes in general. No host call or Rust trait implementation is replaced.
"""
from copy import deepcopy


def require(ok, message):
    if not ok:
        raise ValueError(message)


def nodes(x):
    if isinstance(x, list):
        for v in x:
            yield from nodes(v)
    elif isinstance(x, dict):
        yield x
        for v in x.values():
            yield from nodes(v)


# (consumer, constant, initializer) in the pinned LLBC. Reordering or adding
# a use requires a new review. Includes the original promoted initializers.
USES = [(27, 23, 338), (28, 25, 351), (32, 28, 355),
        (338, 21, 328), (351, 24, 342), (355, 68, 523),
        (27, 21, 328), (28, 24, 342), (32, 68, 523)]
KEYS = ["balance", "owner", "rewards", "updated_at"]
CASES = ["Accounts", "TotalSupply"]


def initializer(data, gid):
    g = data["global_decls"][gid]
    require(g["def_id"] == gid and g["global_kind"] in ("NamedConst", "AnonConst"), "wrong constant")
    call, args = g["value"]["Untagged"][0]["Call"]
    require(not args and not any(call["generics"].values()), "generic initializer")
    fid = call["kind"]["Fun"]
    fun = data["fun_decls"][fid]
    body = fun["body"]["Structured"]
    require(fun["item_meta"]["is_local"] and body["locals"]["arg_count"] == 0, "external initializer")
    ops = body["body"]["statements"]
    require(ops[-1]["kind"] == "Return", "missing return")
    literals = []
    for op in ops[:-1]:
        k = op["kind"]
        require(isinstance(k, dict) and len(k) == 1, "unexpected operation")
        if "Assign" in k:
            dest, val = k["Assign"]
            require("Local" in dest["kind"] and set(val) in ({"Ref"}, {"Use"}, {"Aggregate"}),
                    "unexpected assignment")
            if "Ref" in val:
                ref = val["Ref"]
                require(ref["kind"] == "Shared", "mutable descriptor")
                place = ref["place"]["kind"]
                if "Global" in place:
                    lit = data["global_decls"][place["Global"]["id"]]
                    literals.append(lit["value"]["Untagged"][0]["Str"])
        elif "Call" in k:
            c = k["Call"]
            f = data["fun_decls"][c["call"]["func"]["Regular"]["kind"]["Fun"]]
            names = [e["Ident"][0] for e in f["item_meta"]["name"] if "Ident" in e]
            require(gid == 28 and names == ["core", "array", "as_slice"] and
                    c["on_unwind"]["statements"][0]["kind"] == "UndefinedBehavior", "unexpected call")
        else:
            require("StorageLive" in k or "StorageDead" in k, "unexpected initializer effect")
    expected = KEYS if gid in (21, 24) else CASES if gid == 68 else []
    require(literals == expected, "descriptor literals changed")
    return fid, body


def expand(doc):
    result = deepcopy(doc)
    data = result["translated"]
    require(not data["options"]["inline_anon_consts"], "blanket promoted inlining enabled")
    uid = max(x["id"] for x in nodes(data["fun_decls"]) if "comments_before" in x)
    trace = []
    selected = {gid for _, gid, _ in USES}
    # Snapshot all initializers before modifying even one consumer.
    initializers = {gid: (fid, deepcopy(body)) for gid in selected
                    for fid, body in [initializer(data, gid)]}
    for _ in range(2):
        for fn in filter(None, data["fun_decls"]):
            if not isinstance(fn["body"], dict):
                continue
            body = fn["body"]["Structured"]
            for block in [x for x in nodes(body["body"]) if "statements" in x]:
                rewritten = []
                for stmt in block["statements"]:
                    rewritten.append(stmt)
                    kind = stmt["kind"]
                    if not isinstance(kind, dict) or "Assign" not in kind:
                        continue
                    lhs, rhs = kind["Assign"]
                    use = rhs.get("Use", [{}])[0].get("Read", {}).get("kind", {}).get("Global")
                    if not use or use["id"] not in selected:
                        continue
                    gid = use["id"]
                    fid, init = initializers[gid]
                    require("Local" in lhs["kind"] and not any(use["generics"].values()),
                            "nonlocal constant destination")
                    trace.append((fn["def_id"], gid, fid))
                    loc = body["locals"]["locals"]
                    offset = len(loc) - 1
                    extra = deepcopy(init["locals"]["locals"][1:])
                    ops = deepcopy([s for s in init["body"]["statements"][:-1]
                                    if s["kind"] != {"StorageLive": 0}])
                    for item in nodes([extra, ops]):
                        if "Body" in item:
                            item["Body"] += body["bound_body_regions"]
                        if "Local" in item:
                            item["Local"] = item["Local"] + offset if item["Local"] else lhs["kind"]["Local"]
                        for tag in ("StorageLive", "StorageDead"):
                            if tag in item:
                                item[tag] += offset
                        if "comments_before" in item or "statements" in item:
                            uid += 1
                            item["id"] = uid
                    for local in extra:
                        local["index"] += offset
                    loc.extend(extra)
                    body["bound_body_regions"] += init["bound_body_regions"]
                    rewritten[-1:] = ops
                block["statements"] = rewritten
    require(trace == USES, "unexpected descriptor uses")
    require(not any("Global" in n and isinstance(n["Global"], dict) and
                    n["Global"].get("id") in selected for n in nodes(data["fun_decls"])),
            "descriptor use remains")
    return result, trace
