"""Decode normal structured control flow from the pinned x.3 dispatch MIR."""
from collections import Counter

CALLBACK = "soroban_env_host::vm::dispatch::get_ledger_sequence"
CALLS = {
    6: ("tracing_enabled", "entryTracing"),
    12: ("trace_env_call", "entryOk"),
    22: ("return_fuel_to_host", "refundOk"),
    32: ("charge_budget", "chargeOk"),
    42: ("get_ledger_sequence", "getterOk"),
    46: ("tracing_enabled", "exitTracing"),
    56: ("trace_env_ret", "exitOk"),
    65: ("augment_err_result", "augmentedOk"),
    72: ("check_env_arg", "checkOk"),
    81: ("marshal_relative_from_self", "marshalOk"),
    108: ("try_mut", "lookupOk"),
    116: ("add_fuel_to_vm", "refillOk"),
}
RESIDUALS = {"entryOk": "entryFailure", "refundOk": "refundFailure", "chargeOk": "chargeFailure",
             "exitOk": "exitFailure", "checkOk": "checkFailure", "marshalOk": "marshalFailure",
             "lookupOk": "lookupFailure", "refillOk": "refillFailure"}
STEPS = {41: "moveCaller", 40: "someCaller", 39: "wrap", 45: "borrow", 44: "reborrow",
         42: "invokeGetter", 109: "borrowForLookup", 108: "lookup"}


def require(test, message):
    if not test:
        raise ValueError(message)


def walk(v, key):
    if isinstance(v, list):
        for x in v:
            yield from walk(x, key)
    elif isinstance(v, dict):
        for k, x in v.items():
            if k == key:
                yield x
            yield from walk(x, key)


def name(f):
    return "::".join(x["Ident"][0] for x in f["item_meta"]["name"] if "Ident" in x)


def literals(data):
    # Charon uses different deduplication spaces for types, spans and constants.
    result = {}
    for value in walk(data, "Value"):
        if (isinstance(value, list) and len(value) == 2 and isinstance(value[1], list)
                and value[1] and isinstance(value[1][0], dict)):
            item = value[1][0]
            if "Bool" in item or "Discriminant" in item:
                require(value[0] not in result, "duplicate switch literal")
                result[value[0]] = item
    return result


def decode(data, table, info):
    branches = {}
    family = None
    for literal, arm in info["branches"]:
        value = table[literal["Deduplicated"]] if "Deduplicated" in literal else literal["Value"][1][0]
        if "Bool" in value:
            tag, case = "Bool", value["Bool"]
        else:
            ty, idx = value["Discriminant"]
            decl = data["type_decls"][ty["id"]]
            tag = name(decl)
            case = decl["kind"]["Enum"][idx]["name"]
        require(family in (None, tag) and case not in branches, "mixed switch cases")
        family = tag
        branches[case] = arm
    fallback = info["fallback"]
    if family == "Bool":
        require(set(branches) == {False} and fallback is not None, "unexpected bool switch")
        return family, fallback, branches[False]
    if family == "soroban_wasmi::value::Value":
        require(set(branches) == {"I64"} and fallback is not None, "unexpected ABI switch")
        return family, branches["I64"], fallback
    yes, no = {"core::result::Result": ("Ok", "Err"),
               "core::ops::control_flow::ControlFlow": ("Continue", "Break")}[family]
    require(set(branches) == {yes, no} and fallback is None, "incomplete enum switch")
    return family, branches[yes], branches[no]


def lower(data):
    table = literals(data)
    fn, = [f for f in data["fun_decls"] if f and name(f) == CALLBACK
           and isinstance(f["body"], dict) and "Ident" in f["item_meta"]["name"][-1]]
    body = fn["body"]["Structured"]["body"]
    counts = Counter()

    def assign(v, idx, rhs):
        refs = list(walk(rhs, "Local"))
        if idx in (49, 67, 87, 79) or idx in (17, 18, 28, 29, 36, 37, 62, 63, 76, 77,
                                                  85, 86, 111, 112, 121, 122):
            src, = refs
            v[idx] = v[src]
            if idx == 87:
                require(v[idx] == "marshalOk" and list(walk(rhs, "Field")) == [[0, 0]],
                        "ABI result did not come from successful marshalling")
                v[idx] = "isI64"
        elif idx == 68:
            adt, fields = rhs["Aggregate"]
            ty, variant, _ = adt["Adt"]
            decl = data["type_decls"][ty["id"]]
            require(name(decl) == "core::result::Result", "pending result")
            case = decl["kind"]["Enum"][variant]["name"]
            src, = refs
            require(len(fields) == 1 and (case, src) in {("Ok", 89), ("Err", 91), ("Err", 104)},
                    "unknown result operand")
            v[idx] = {89: "success", 91: "badSignature", 104: "escalated"}[src]
        elif idx == 0:
            require(refs == [68] and "Use" in rhs, "unexpected return source")
            v[0] = v[68]

    def call(v, stmt):
        c = stmt["call"]
        idx = stmt["dest"]["kind"]["Local"]
        full = name(data["fun_decls"][c["func"]["Regular"]["kind"]["Fun"]])
        args = list(walk(c["args"], "Local"))
        if idx in CALLS:
            method, site = CALLS[idx]
            require(full.endswith("::" + method), "wrong operation supplying a branch")
            if idx == 65:
                require(v[args[1]] == "getterOk", "wrong augmentation input")
            v[idx] = site
        elif full in ("core::result::branch", "core::result::map_err"):
            v[idx] = v[args[0]]
        elif idx == 0:
            require(full == "core::result::from_residual", "wrong early exit")
            v[idx] = RESIDUALS[v[args[0]]]
        return idx

    def project(statements, values):
        v = values.copy()
        steps = []
        for pos, statement in enumerate(statements):
            k = statement["kind"]
            if k == "Return":
                counts[v[0]] += 1
                node = ("stop", v[0])
                break
            if "Switch" in k:
                sw = k["Switch"]
                info = sw["data"]
                src, = walk(info["scrutinee"], "Local")
                family, yes, no = decode(data, table, info)
                if src == 129:
                    require(family == "Bool" and {yes, no} == {0, 1}, "drop-flag discriminant")
                    # The normal edges differ only by a possible drop. Project both
                    # and require identical caller operations and return disposition.
                    a, b = [project(arm["statements"] + statements[pos + 1:], v)
                            for arm in sw["branches"]]
                    require(a == b, "drop flag affects caller selection")
                    node = a
                    break
                site = v[src]
                expected = ("Bool" if site in ("entryTracing", "exitTracing") else
                            "core::result::Result" if site in ("getterOk", "augmentedOk") else
                            "soroban_wasmi::value::Value" if site == "isI64" else
                            "core::ops::control_flow::ControlFlow")
                require(expected == family and {yes, no} == {0, 1} and len(sw["branches"]) == 2,
                        "wrong switch operand")
                def child(i):
                    return project(sw["branches"][i]["statements"] + statements[pos + 1:], v)
                node = ("branch", site, child(yes), child(no))
                break
            if "Call" in k:
                idx = call(v, k["Call"])
            elif "Assign" in k:
                dest, rhs = k["Assign"]
                idx = dest["kind"]["Local"]
                assign(v, idx, rhs)
            else:
                require(isinstance(k, dict) and set(k) <= {"Drop", "StorageLive", "StorageDead"},
                        "unsupported normal operation")
                continue
            if idx in STEPS:
                steps.append(STEPS[idx])
        else:
            raise ValueError("normal edge falls through")
        for op in reversed(steps):
            node = ("step", op, node)
        return node

    return project(body["statements"], {}), counts


def emit(node):
    names, lines = {}, []

    def render(x):
        if x not in names:
            op, item, *children = x
            args = "".join(" " + render(arg) for arg in children)
            key = "node" + str(len(names))
            names[x] = key
            lines.append(f"def {key} : Code := .{op} .{item}{args}")
        return names[x]

    root = render(node)
    return ("import Selection\nnamespace CallerSelect.Projected\n" + "\n".join(lines)
            + f"\ndef program := {root}\nend CallerSelect.Projected\n")
