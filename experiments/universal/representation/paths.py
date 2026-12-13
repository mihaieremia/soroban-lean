"""Audit typed field routes and bracketed Host clone in structured callback LLBC."""
from collections import Counter


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def lower(t):
    fs = t["fun_decls"]
    types = t["type_decls"]

    def field(i, j, expected):
        got = types[i]["kind"]["Struct"][j]["name"]
        require(got == expected, f"field {i}.{j} changed")
        return j

    caller = (field(5, 0, "ctx"), field(24, 0, "store"), field(35, 2, "data"))
    rc = (0, field(26, 0, "ptr"), field(70, 2, "value"))
    ledger = rc + (field(27, 2, "ledger"),)
    budget = rc + (field(27, 6, "budget"),)
    require(fs[508]["item_meta"]["name"][-1]["Ident"][0] == "try_borrow_mut_or_err",
            "expected exclusive access")

    def place(p, env):
        k = p["kind"]
        if "Local" in k:
            return env.get(k["Local"])
        if "Projection" in k:
            base, proj = k["Projection"]
            v = place(base, env)
            if proj == "Deref":
                return v
            if "Field" in proj:
                j = proj["Field"][1]
                if isinstance(v, dict):
                    return v.get(j)
                if isinstance(v, tuple):
                    return v + (j,)

    def operand(x, env):
        if "Move" in x:
            return place(x["Move"], env)
        if "Copy" in x:
            return place(x["Copy"][0], env)

    def value(x, env):
        if "Ref" in x:
            return place(x["Ref"]["place"], env)
        if "Use" in x:
            return operand(x["Use"][0], env)
        if "Aggregate" in x:
            return {i: operand(a, env) for i, a in enumerate(x["Aggregate"][1])}

    calls = {}
    counts = Counter()

    def visit(i, todo, env, events):
        while todo:
            stmt, *todo = todo
            k = stmt["kind"]
            if k == "Return":
                if i == 11:
                    require(events == ("clone", "drop"), "unbalanced Host lifetime")
                    counts["return"] += 1
                return env.get(0)
            if i == 11:
                require(isinstance(k, dict) and set(k) <=
                        {"Assign", "Call", "Drop", "StorageDead", "Switch", "StorageLive"},
                        "unsupported callback instruction")
            if isinstance(k, str):
                continue
            tag, x = next(iter(k.items()))
            if tag == "Switch":
                for b in x["branches"]:
                    visit(i, b["statements"] + todo, env.copy(), events)
                return
            if tag == "Assign":
                p, val = x
                if "Local" in p["kind"]:
                    env[p["kind"]["Local"]] = value(val, env)
            if tag == "Drop" and i == 11 and x["place"]["kind"] == {"Local": 2}:
                require(x["fn_ptr"]["kind"] == {"Fun": 69}, "changed Host destructor")
                events += ("drop",)
            if tag == "Drop" and i == 69:
                require(x["fn_ptr"]["kind"] == {"Fun": 542} and place(x["place"], env) == (0,),
                        "changed Rc destructor")
                counts["rc_drop"] += 1
            if tag != "Call":
                continue
            j = x["call"]["func"]["Regular"]["kind"].get("Fun")
            args = [operand(a, env) for a in x["call"]["args"]]
            v = None
            if j in (20, 42, 21, 43, 501, 503, 81, 73, 507):
                v = run(j, dict(enumerate(args, 1)))
            if j == 528:  # NonNull::as_ref, assuming valid aligned pointer
                v = args[0]
            if (i, j) in targets:
                want, idx = targets[i, j]
                got = args[idx]
                require(got == want, f"wrong route {i}->{j} {got}")
                calls[i, j] = got
            if i == 11:
                if j == 20:
                    require(v == caller, "wrong caller path")
                if j == 21:
                    require(v[0][0] == caller + (0, 0), "clone changed Rc pointer")
                    events += ("clone",)
                    v = caller
                if j in (25, 28, 29, 37):
                    require(events == ("clone",), "use outside clone scope")
            dest = x["dest"]["kind"]
            if "Local" in dest:
                env[dest["Local"]] = v

    def run(i, env):
        return visit(i, fs[i]["body"]["Structured"]["body"]["statements"], env, ())

    targets = {(11, j): (caller, int(j in (25, 37))) for j in (25, 28, 29, 37)}
    targets.update({(43, 502): (caller + (0, 0), 0), (515, 545): (ledger, 0),
                    (28, 82): (budget, 0), (25, 74): (budget, 0), (37, 499): (budget, 0),
                    (542, 571): ((), 0), (29, 285): ((), 0), (285, 515): ((), 0)})
    for i in (74, 82, 499):
        targets[i, 508] = (rc, 0)
    for i in (11, 515, 28, 25, 37, 74, 82, 499, 542, 29, 285):
        run(i, {2 if i in (25, 37) else 1: ()})
    run(69, {1: ()})
    require(counts["rc_drop"] == 1, "missing Rc destructor")
    require(run(540, {1: ()}) == (field(70, 0, "strong"),), "wrong strong count")
    for decl, expected in ((502, [529, 530, 531, 532, 533]), (535, [531]),
                           (571, [501, 535, 501, 534, 588])):
        stmts = fs[decl]["body"]["Structured"]["body"]["statements"]
        direct = [s["kind"]["Call"]["call"]["func"]["Regular"]["kind"].get("Fun")
                  for s in stmts if "Call" in s["kind"]]
        require([i for i in direct if i is not None] == expected, "changed Rc operations")
    require(calls.keys() == targets.keys(), f"missing edges {targets.keys() - calls.keys()}")
    require(counts["return"] > 0, "no callback returns")
    return {"branches": counts["return"], "edges": {f"{i}->{j}": list(path)
            for (i, j), path in sorted(calls.items())}}
