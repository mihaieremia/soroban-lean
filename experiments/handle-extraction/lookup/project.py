"""Checked structural projection, restricted to the pinned Charon LLBC.

Validate the register edges and all branch targets used by Projection.lean.in.
Payloads, borrows, generic calls, error effects and drops are abstracted at
the boundaries documented in README.md. The entire input is also locked.
"""


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def path(item):
    return "::".join(part["Ident"][0] if "Ident" in part else "_"
                     for part in item["item_meta"]["name"])


def place(node):
    k = node["kind"]
    if "Local" in k:
        return str(k["Local"])
    if "Global" in k:
        return "g" + str(k["Global"]["id"])
    parent, field = k["Projection"]
    return place(parent) + ("*" if field == "Deref" else "." + str(field["Field"][1]))


def arg(x):
    return place(x["Move"] if "Move" in x else x["Copy"][0])


def ops(block):
    return [s["kind"] for s in block["statements"]
            if not ("StorageLive" in s["kind"] or "StorageDead" in s["kind"])]


def emit(d, template):
    require([t["key"] for t in d["target_information"]] == ["x86_64-unknown-linux-gnu"], "target")
    files = {f["id"]: f for f in d["files"] if f}

    def body(i, name, line, source):
        f = d["fun_decls"][i]
        meta = f["item_meta"]
        span = meta["span"]["Untagged"]["data"]
        require(path(f) == name and not meta["is_local"] and span["beg"]["line"] == line
                and files[span["file_id"]]["name"]["Local"].endswith("/soroban-env-host-30.0.1/src/" + source),
                "production body " + name)
        return ops(f["body"]["Structured"]["body"])

    def variant(tid, vid):
        return d["type_decls"][tid]["kind"]["Enum"][vid]

    def value(v):
        [(_, n)] = v["discriminant"].values()
        return int(n)

    def decode(ad):
        return variant(ad[0]["id"], ad[1])

    def assignment(block, reg):
        [rhs] = [op["Assign"][1] for op in block if "Assign" in op and place(op["Assign"][0]) == reg]
        return rhs

    def constructor(block, reg):
        adt, args = assignment(block, reg)["Aggregate"]
        return decode(adt["Adt"]), list(map(arg, args))

    def error(block, reg, kind, code):
        a, b = constructor(block, kind)[0], constructor(block, code)[0]
        require(calls(block)[-1][:3] == (reg, "err", ["26" if reg == "25" else "65" if reg == "64" else "11",
                                                       kind, code]), "error arguments")
        v, args = constructor(block, "0")
        require(v["name"] == "Err" and args == [reg], "error propagation")
        return f".hostError {value(a)} {value(b)}"

    def calls(block):
        result = []
        for op in block:
            if "Call" not in op:
                continue
            c = op["Call"]
            kind = c["call"]["func"]["Regular"]["kind"]
            if "Fun" in kind:
                name = path(d["fun_decls"][kind["Fun"]]).split("::")[-1]
            else:
                tr, method = kind["Trait"]
                t = d["trait_decls"][tr["Untagged"]["trait_decl_ref"]["id"]]
                name = t["methods"][method]["skip_binder"]["name"]
            args = list(map(arg, c["call"]["args"]))
            result.append((place(c["dest"]), name, args[:3] if name == "err" else args))
        return result

    def flow(block, edges):
        for dest, src in edges.items():
            val = assignment(block, dest)
            actual = "&" + place(val["Ref"]["place"]) if "Ref" in val else arg(val["Use"][0])
            require(actual == src, "register " + dest)

    def switch(block, reg, idx=0):
        sw = [op["Switch"] for op in block if "Switch" in op][idx]
        scrutinee = sw["data"]["scrutinee"]
        source = place(scrutinee["Discriminant"]) if "Discriminant" in scrutinee else arg(scrutinee["Value"])
        require(source == reg, "switch register " + reg)
        return sw

    def branches(sw):
        return [(decode(raw["Untagged"][0]["Discriminant"]), ops(sw["branches"][i]))
                for raw, i in sw["data"]["branches"]]

    def split_result(block, reg):
        sw = switch(block, reg)
        [(c, yes), (b, no)] = branches(sw)
        require(c["name"] == "Continue" and b["name"] == "Break" and sw["data"]["fallback"] is None,
                "result switch " + reg)
        [(dst, method, [arg0])] = calls(no)
        require(dst == "0" and method == "from_residual", "propagate residual")
        temp = arg(assignment(no, arg0)["Use"][0])
        flow(no, {temp: reg + ".0"})
        return yes

    check = body(23, "soroban_env_host::host::_::check_obj_integrity", 813, "host.rs")
    flow(check, {"3": "&1*", "4": "2", "6": "&2", "7": "&1*"})
    require(calls(check) == [("0", "visit_obj_untyped", ["3", "4", "5"])]
            and list(map(arg, assignment(check, "5")["Aggregate"][1])) == ["6", "7"], "callback capture")
    visit = body(54, "soroban_env_host::host_object::_::visit_obj_untyped", 473, "host_object.rs")
    flow(visit, {"6": "&1*"})
    require(calls(visit) == [("5", "charge_budget", ["6", "7", "8"]), ("4", "branch", ["5"])]
            and constructor(visit, "8")[0]["name"] == "None", "charge")
    cost = constructor(visit, "7")[0]
    require(cost["name"] == "VisitObject" and value(cost) == 5, "visit cost")
    paid = split_result(visit, "4")
    flow(paid, {"15": "&1*"})
    require(calls(paid) == [("14", "try_borrow_objects", ["15"]), ("13", "branch", ["14"])], "borrow")
    access = split_result(paid, "13")
    flow(access, {"18": "13.0", "12": "18", "20": "2", "22": "&19", "24": "21"})
    require(calls(access) == [("19", "into", ["20"]), ("21", "get_handle", ["22"]),
                              ("23", "is_relative_object_handle", ["24"])], "handle flow")
    parity = switch(access, "23")
    [(test, target)] = parity["data"]["branches"]
    require(test["Untagged"][0] == {"Bool": False} and target == 1
            and parity["data"]["fallback"] == 0, "relative branch")
    rel, absolute = map(ops, parity["branches"])
    relative_error = error(rel, "25", "27", "28")
    flow(absolute, {"44": "&12", "42": "&43*", "40": "&41*", "46": "21"})
    require(calls(absolute) == [("43", "deref", ["44"]), ("41", "deref", ["42"]),
                                ("45", "handle_to_index", ["46"]), ("39", "get", ["40", "45"])],
            "Ref -> Vec -> Slice.get")
    option = switch(absolute, "39")
    [(some, found)] = branches(option)
    require(some["name"] == "Some" and option["data"]["fallback"] == 1
            and option["data"]["branches"][0][1] == 0, "lookup result")
    flow(found, {"47": "39.0", "48": "3", "50": "&47*"})
    require(calls(found) == [("0", "call_once", ["48", "49"])]
            and list(map(arg, assignment(found, "49")["Aggregate"][1])) == ["50"], "callback")
    missing = ops(option["branches"][1])
    require(calls(missing) == [("53", "as_val", ["54"]), ("51", "get_payload", ["52"]),
                               ("57", "try_from_val", ["58", "59"]), ("56", "branch", ["57"])],
            "error payload")
    missing_error = error(split_result(missing, "56"), "64", "66", "67")
    callback = body(60, "soroban_env_host::host::_::check_obj_integrity::_::call_once", 815, "host.rs")
    flow(callback, {"3": "2.0", "5": "3", "8": "&1.0*"})
    require(calls(callback) == [("7", "to_val", ["8"]), ("6", "get_tag", ["7"])]
            and list(map(arg, assignment(callback, "4")["Aggregate"][1])) == ["5", "6"]
            and constructor(callback, "0")[0]["name"] == "Ok", "tag and tuple")
    cases = switch(callback, "4.0*")
    require(cases["data"]["fallback"] is None, "nonexhaustive object cases")
    tags, mismatches = {}, set()
    for kind, branch in branches(cases):
        inner = switch(branch, "4.1")
        [(tag, good)] = branches(inner)
        require(not good and inner["data"]["fallback"] == 1, "tag success")
        mismatches.add(error(ops(inner["branches"][1]), "10", "12", "13"))
        require(kind["name"] not in tags, "duplicate object variant")
        tags[kind["name"]] = value(tag)
    require(len(tags) == 16 and len(mismatches) == 1, "variant coverage")
    replacements = {"@COST@": cost["name"], "@REL@": relative_error, "@MISS@": missing_error,
                    "@MISMATCH@": mismatches.pop(),
                    "@CASES@": "\n".join(f"  | .{k} => {v}" for k, v in tags.items())}
    for key, text in replacements.items():
        require(key in template, "missing projection placeholder " + key)
        template = template.replace(key, text)
    return template, tags
