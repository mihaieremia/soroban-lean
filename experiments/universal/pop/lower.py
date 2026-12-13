"""Partial LLBC traversal. Function and local IDs are locked by the graph digest."""


def need(test, message):
    if not test:
        raise ValueError(message)


def target(k):
    return k["Call"]["call"]["func"]["Regular"]["kind"].get("Fun", -1)


def paths(todo, path=()):
    while todo:
        s, *todo = todo
        k = s["kind"]
        if k == "Return":
            yield path
            return
        if "Call" in k:
            path += (target(k),)
        if "Switch" in k:
            for b in k["Switch"]["branches"]:
                yield from paths(b["statements"] + todo, path)
            return
        # Auth tracker loop bodies are external transition parameters.
        if isinstance(k, str) or not set(k) <= {"Loop", "StorageLive", "StorageDead", "Call",
                                               "Assign", "Drop", "SetDiscriminant"}:
            raise ValueError(f"unsupported instruction {str(k)[:60]}")


def blocks(b):
    yield b
    for s in b:
        if "Switch" in s["kind"]:
            for arm in s["kind"]["Switch"]["branches"]:
                yield from blocks(arm["statements"])


def place(p):
    k = p["kind"]
    if "Local" in k:
        return (k["Local"],)
    if "Projection" in k:
        base, f = k["Projection"]
        return place(base) + (("*" if f == "Deref" else f["Field"][1]),)
    return ()


def edges(body):
    for b in blocks(body):
        for s in b:
            k = s["kind"]
            if "Assign" in k:
                dst, v = k["Assign"]
                if "Use" in v:
                    x = v["Use"][0]
                    if "Copy" in x or "Move" in x:
                        yield place(x["Move"] if "Move" in x else x["Copy"][0]), place(dst)


def lower(t):
    fs = t["fun_decls"]
    body = {i: fs[i]["body"]["Structured"]["body"]["statements"] for i in range(11, 17)}
    for i, file, line in [(11, "host/frame.rs", 455), (12, "host/frame.rs", 466),
                          (13, "host/frame.rs", 253), (14, "budget.rs", 1523),
                          (15, "budget/dimension.rs", 160), (16, "auth.rs", 1719)]:
        meta = fs[i]["item_meta"]
        span = meta["span"]["Untagged"]["data"]
        need(not meta["is_local"] and span["beg"]["line"] == line and
             t["files"][span["file_id"]]["name"]["Local"].endswith(
                 "/soroban-env-host-30.0.1/src/" + file), "wrong production function")
    for i, field, name in [(3, 2, "net_count"), (17, 3, "linear_mem_charged"), (27, 0, "storage"),
                           (27, 1, "events"), (27, 2, "auth"), (38, 2, "map"), (41, 1, "mem_bytes")]:
        need(t["type_decls"][i]["kind"]["Struct"][field]["name"] == name, "changed field")
    need({((15, 0), (16,)), ((16,), (17, "*", 2)), ((15, 1), (38,)), ((15, 2), (43,)),
          ((61, 3), (77,))} <= set(edges(body[13])), "wrong rollback point fields")
    need({((1, "*", 2), (4,)), ((2,), (5,)), ((3,), (1, "*", 2))} <= set(edges(body[15])),
         "wrong memory field")
    routes = {i: list(paths(b)) for i, b in body.items()}
    need(set(routes[11]) == {(12,)} and set(routes[14]) == {(59, 60, 29, 31), (59, 60, 29, 51, 15)}
         and routes[15] == [(61,)] and fs[61]["item_meta"]["name"][-1]["Ident"][0] == "saturating_sub",
         "refund changed")
    for p in routes[12]:
        if 13 in p:
            need(p.count(13) == 1 and p.index(34) < p.index(-1) < p.index(47) < p.index(13),
                 "wrong frame order")
            if 46 in p:
                need(p.index(42) < p.index(46) < p.index(47), "reload before persist")
            if 28 in p[p.index(13):]:
                need(p[p.index(13):][:3] == (13, 29, 28), "depth order")
    need(any(13 in p and 32 in p[p.index(13):] for p in routes[12]), "missing depth check")
    need(any(46 in p and 13 in p for p in routes[12]), "missing reload path")
    need([v["name"] for v in t["type_decls"][24]["kind"]["Enum"]] == ["None", "Some"],
         "option variants")
    constants = [s["kind"]["Assign"][1]["Use"][0].get("Const")
                 for s in body[12] if "Assign" in s["kind"] and "Use" in s["kind"]["Assign"][1]]
    need(any(c and "Value" in c and c["Value"][0] == 414 and c["Value"][1][0] == {"Bool": False}
             for c in constants), "wrong boolean constant")
    tests = 0
    for b in blocks(body[12]):
        for n, stmt in enumerate(b):
            k = stmt["kind"]
            if "Call" not in k or target(k) != 47:
                continue
            switch = next(row["kind"]["Switch"] for row in b[n+1:] if "Switch" in row["kind"])
            need(switch["data"]["scrutinee"]["Value"]["Move"]["kind"] == k["Call"]["dest"]["kind"] and
                 switch["data"]["fallback"] == 0 and
                 switch["data"]["branches"] == [[{"Deduplicated": 414}, 1]], "is_err arms")
            for idx, arm in enumerate(switch["branches"]):
                variants = {}
                for row in arm["statements"]:
                    step = row["kind"]
                    if "Assign" in step and "Aggregate" in step["Assign"][1]:
                        dst, val = step["Assign"]
                        variants[place(dst)] = val["Aggregate"][0]["Adt"][1]
                    if "Call" in step and target(step) == 13:
                        op = step["Call"]["call"]["args"][1]["Move"]
                        need(variants[place(op)] == 1 - idx, "wrong pop argument")
                        break
                else:
                    raise ValueError("missing pop")
            tests += 1
    need(tests > 0, "missing frame selection")

    def project(i, keep):
        return {tuple(j for j in p if j in keep) for p in routes[i]}

    auth = project(16, {62, 63, 65, 52, 66, 71})
    need((62, 63, 65, 52, 66, 71) in auth and (63, 65, 52, 66, 71) in auth, "auth order")
    traced = project(13, {50, 52, 53, 55, 57, 54, 16, 56, 14})
    expected = [(50, 52, 53, 55, 57, 54, 16, 56, 14), (50, 52, 54, 16, 56, 14)]
    need(set(expected) <= traced and all(any(q[:len(p)] == p for q in expected) for p in traced),
         "pop order changed")
    code = "import Frame\nnamespace Failure.Pop\n"
    tags = {52: "context", 53: "storage", 57: "events", 54: "manager", 56: "matched", 14: "refund"}
    for kind, revert in (("abortOps", True), ("commitOps", False)):
        path = max((p for p in traced if (57 in p) == revert), key=len)
        ops = []
        for j in path:
            if j in tags:
                ops.append(tags[j])
            if j == 16:
                ops.extend(["restore", "trackers"] if 57 in path else ["trackers"])
        code += "def " + kind + " : List Op := [" + ", ".join("." + x for x in ops + ["depth"]) + "]\n"
    return code + "end Failure.Pop\n", dict(arms=tests, paths={str(i): len(p) for i, p in routes.items()})
