"""Checked structural projections for the original LLBC before loan abstraction."""
from collections import Counter


def require(ok, message):
    if not ok:
        raise ValueError(message)


def walk(node, key):
    if isinstance(node, dict):
        for k, v in node.items():
            if k == key:
                yield v
            yield from walk(v, key)
    elif isinstance(node, list):
        for v in node:
            yield from walk(v, key)


def name(f):
    return "::".join(x["Ident"][0] for x in f["item_meta"]["name"] if "Ident" in x)


def method(data, path, source, line):
    f, = [f for f in data["fun_decls"] if f and name(f) == path
          and isinstance(f["body"], dict) and "Structured" in f["body"]
          and "Ident" in f["item_meta"]["name"][-1]]
    meta = f["item_meta"]
    span = meta["span"]["Untagged"]["data"]
    file = data["files"][span["file_id"]]
    require(not meta["is_local"] and file["name"]["Local"].endswith(source)
            and span["beg"]["line"] == line, "incorrect production source")
    return f["body"]["Structured"]["body"]


def local(place):
    return place["kind"]["Local"]


def deref(place):
    base, op = place["kind"]["Projection"]
    require(op == "Deref", "dereference expected")
    return base


def field(place, variant):
    base, op = place["kind"]["Projection"]
    require(op == {"Field": [variant, 0]}, "wrong field")
    return base


def reference(assign, kind):
    ref = assign["Ref"]
    require(ref["kind"] == kind, "mutability changed")
    return ref["place"]


def aggregate(data, rhs, ty, variant):
    adt, fields = rhs["Aggregate"]
    decl, vid, active = adt["Adt"]
    require(name(data["type_decls"][decl["id"]]) == ty and vid == variant
            and active is None, "incorrect constructor")
    operand, = fields
    return local(operand["Move"])


def borrow_chain(data):
    block = method(data, "soroban_env_common::vmcaller_env::try_mut",
                   "/soroban-env-common-30.0.1/src/vmcaller_env.rs", 45)
    statements = block["statements"]
    require([list(s["kind"]) for s in statements[:4]] ==
            [["StorageLive"], ["StorageLive"], ["Assign"], ["Switch"]], "entry operations")
    p, borrow = statements[2]["kind"]["Assign"]
    require(local(p) == 2 and local(deref(field(reference(borrow, "Mut"), None))) == 1, "caller field")
    switch = statements[3]["kind"]["Switch"]
    info = switch["data"]
    require(local(deref(info["scrutinee"]["Discriminant"])) == 2 and info["fallback"] is None,
            "wrong discriminant place")
    cases = {}
    for value, arm in info["branches"]:
        ty, variant = value["Untagged"][0]["Discriminant"]
        decl = data["type_decls"][ty["id"]]
        require(name(decl) == "core::option::Option", "wrong discriminant type")
        cases[decl["kind"]["Enum"][variant]["name"]] = arm
    require(set(cases) == {"Some", "None"}, "invalid match")
    arm = switch["branches"][cases["Some"]]["statements"]
    ops = [s["kind"] for s in arm if not ("StorageLive" in s["kind"] or "StorageDead" in s["kind"])]
    require(len(ops) == 4 and ops[-1] == "Return", "success path changed")
    first, second, result = [s["Assign"] for s in ops[:-1]]
    require(local(first[0]) == 3 and local(deref(field(reference(first[1], "Mut"), 1))) == 2,
            "Some payload reference")
    require(local(second[0]) == 4 and local(deref(reference(second[1], "TwoPhaseMut"))) == 3,
            "payload reborrow")
    require(local(result[0]) == 0 and aggregate(data, result[1], "core::result::Result", 0) == 4,
            "return reference")
    return [local(p), local(first[0]), local(second[0]), local(result[0])]


def abstract(data):
    found = set()
    for decl in filter(None, data["type_decls"]):
        ty = name(decl)
        if ty in ("soroban_wasmi::func::caller::Caller", "soroban_env_common::vmcaller_env::VmCaller"):
            region, = decl["generics"]["regions"]
            require(region["mutability"] == "Mutable", "wrong loan type")
            region["mutability"] = "Shared"
            found.add(ty)
    require(len(found) == 2, "missing loan types")


def paths(data):
    root = method(data, "soroban_env_host::vm::dispatch::get_ledger_sequence",
                  "/soroban-env-host-30.0.1/src/vm/dispatch.rs", 305)
    watched = {39, 40, 41, 44, 45, 109}

    def action(k):
        if "Assign" in k:
            dest, rhs = k["Assign"]
            if not set(walk(k, "Local")) & watched:
                return None
            i = local(dest)
            if i == 41 and local(rhs["Use"][0]["Move"]) == 1:
                return "moveCaller"
            if i == 40 and aggregate(data, rhs, "core::option::Option", 1) == 41:
                return "someCaller"
            if i == 39 and aggregate(data, rhs, "soroban_env_common::vmcaller_env::VmCaller", None) == 40:
                return "wrap"
            if i == 45 and local(reference(rhs, "Mut")) == 39:
                return "borrow"
            if i == 44 and local(deref(reference(rhs, "TwoPhaseMut"))) == 45:
                return "reborrow"
            if i == 109 and local(reference(rhs, "TwoPhaseMut")) == 39:
                return "borrowForLookup"
            raise ValueError("unexpected access to a caller local")
        if "Call" in k:
            call = k["Call"]["call"]
            fun = name(data["fun_decls"][call["func"]["Regular"]["kind"]["Fun"]])
            if fun == "soroban_env_host::host::get_ledger_sequence":
                require([local(a["Move"]) for a in call["args"]] == [43, 44], "getter arguments")
                return "invokeGetter"
            if fun == "soroban_env_common::vmcaller_env::try_mut":
                require([local(a["Move"]) for a in call["args"]] == [109], "lookup argument")
                return "lookup"
            require(not set(walk(call, "Local")) & watched, "caller escaped")
            require(not set(walk(k["Call"]["dest"], "Local")) & watched, "caller overwritten")
        elif "Drop" in k:
            require(not set(walk(k["Drop"]["place"], "Local")) & watched, "caller dropped")
        else:
            require("StorageLive" in k or "StorageDead" in k, "unexpected caller operation")
        return None

    def execute(block, partial):
        for st in block["statements"]:
            k = st["kind"]
            if k == "Return":
                for p in partial:
                    yield p, True
                return
            if "Switch" in k:
                require(not set(walk(k["Switch"]["data"], "Local")) & watched, "caller inspected")
                rest = []
                for branch in k["Switch"]["branches"]:
                    for p, returned in execute(branch, partial):
                        if returned:
                            yield p, True
                        else:
                            rest.append(p)
                partial = rest
            else:
                op = action(k)
                if op:
                    partial = [p + (op,) for p in partial]
        for p in partial:
            yield p, False

    census = Counter()
    for p, done in execute(root, [()]):
        require(done, "unterminated path")
        census[p] += 1
    return census


def generate(census):
    lines = ["([" + ", ".join("." + op for op in p) + "], " + str(n) + ")" for p, n in census.items()]
    return """namespace CallerFlow
inductive Step where
  | moveCaller | someCaller | wrap | borrow | reborrow | invokeGetter | borrowForLookup | lookup
  deriving DecidableEq, BEq

def traces : List (List Step × Nat) :=
  [""" + ",\n   ".join(lines) + "]\nend CallerFlow\n"
