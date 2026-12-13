"""Normal control flow for the pinned tracing_enabled MIR, with symbolic borrows."""


def require(ok, message):
    if not ok:
        raise ValueError(message)


def project(data):
    d = data["translated"]
    funcs = d["fun_decls"]
    target, = [f for f in funcs if f and isinstance(f["body"], dict) and
               f["item_meta"]["name"][-1].get("Ident", [""])[0] == "tracing_enabled"]
    meta = target["item_meta"]
    span = meta["span"]["Untagged"]["data"]
    source, = [f for f in d["files"] if f and f["id"] == span["file_id"]]
    require(not meta["is_local"] and source["crate_name"] == "soroban_env_host"
            and source["name"]["Local"].endswith("/soroban-env-host-30.0.1/src/host.rs")
            and span["beg"]["line"] == 904, "unexpected tracing source")
    body = target["body"]["Structured"]["body"]
    # Typed references, projections, drop flags and constants are fixed by the
    # full MIR pin. This pass only interprets the normal edges, not unwinding.
    constants = {}

    def constant(c):
        if "Value" in c:
            idx, (val, _) = c["Value"]
            constants[idx] = val
            return val
        return constants[c["Deduplicated"]]

    def walk(todo, result=None):
        require(todo, "fallthrough without Return")
        stmt, *tail = todo
        kind = stmt["kind"]
        if kind == "Return":
            require(result is not None, "undefined return")
            return result
        op, = kind
        v = kind[op]
        if op in ("StorageLive", "StorageDead"):
            return walk(tail, result)
        if op == "Assign":
            local = v[0]["kind"]["Local"]
            if local in (16, 17, 0):
                bit = constant(v[1]["Use"][0]["Const"])["Bool"]
                if local == 0:
                    require(not bit, "unexpected true constant")
                    result = ".reject"
            else:
                require(local in (5, 3, 6, 9, 7, 11, 12, 15, 13), "unexpected assignment")
            return walk(tail, result)
        if op == "Call":
            call = v["call"]
            fun = funcs[call["func"]["Regular"]["kind"]["Fun"]]
            name = fun["item_meta"]["name"][-1]["Ident"][0]
            arg, = call["args"]
            signature = (arg["Move"]["kind"]["Local"], v["dest"]["kind"]["Local"], name)
            if signature in ((5, 4, "deref"), (9, 8, "deref"), (15, 14, "deref")):
                return walk(tail, result)
            if signature == (13, 0, "is_some"):
                return walk(tail, ".present")
            event = {(3, 2, "try_borrow"): "readDisable",
                     (11, 10, "try_borrow_trace_hook"): "readHook"}[signature]
            return f"(.emit .{event} {walk(tail, result)})"
        if op == "Drop":
            event = {6: "releaseDisable", 12: "releaseHook",
                     10: "dropHookError"}[v["place"]["kind"]["Local"]]
            return f"(.emit .{event} {walk(tail, result)})"
        require(op == "Switch", f"unsupported {op}")
        switch = v["data"]
        scrutinee = switch["scrutinee"]
        dest = {}
        if "Discriminant" in scrutinee:
            test = {2: "disableOk", 10: "hookOk"}[scrutinee["Discriminant"]["kind"]["Local"]]
            for c, idx in switch["branches"]:
                ty, variant = constant(c)["Discriminant"]
                require(ty["id"] == 10 and variant in (0, 1), "expected Result")
                dest[variant == 0] = idx
        else:
            require(scrutinee["Value"]["Move"]["kind"]["Local"] == 7, "unexpected predicate")
            test = "disabled"
            for c, idx in switch["branches"]:
                dest[constant(c)["Bool"]] = idx
        for cond in (True, False):
            dest.setdefault(cond, switch["fallback"])
        require(set(dest.values()) == set(range(len(v["branches"]))), "missing switch edge")
        arms = [walk(branch["statements"] + tail, result) for branch in v["branches"]]
        return f"(.branch .{test} {arms[dest[True]]} {arms[dest[False]]})"

    code = walk(body["statements"])
    return ("import TraceFlow\nnamespace TraceFlow\ndef extracted : Code :=\n  " + code +
            "\nend TraceFlow\n#assert_module_standard_axioms\n")
