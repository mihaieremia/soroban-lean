"""Restrict a pinned Charon body to the one reachable disabled-fuel conversion."""
import re


def emit(raw):
    common = "soroban_env_common."
    host = "soroban_env_host.host.error.HostError"
    closure = "soroban_env_host.vm.fuel_refillable.FuelRefillableCallerAHost.fuel_consumed.closure"
    names = {common + x for x in (
        "val.Val", "val.Tag", "val.TAG_BITS", "val.MINOR_BITS", "val.Val.from_body_and_tag",
        "val.Val.from_major_minor_and_tag", "error.Error", "error.Error.from_major_minor",
        "error.Error.from_type_and_code", "error.Error.Insts.CoreConvertFromError",
        "error.Error.Insts.CoreConvertFromError.from")}
    names.update((host, host+".Insts.CoreConvertFrom.from", closure,
                  closure+".Insts.CoreOpsFunctionFnOnceTupleHostError.call_once"))
    out = ["import Alignment\nopen Aeneas Aeneas.Std Result ControlFlow Error\n"
           "noncomputable section\nnamespace DisabledExtract\nvariable {D : Type}"]
    for block in raw.split("\n\n"):
        m = re.search(r"^(?:def|structure|inductive)\s+(\S+)", block, re.M)
        if m and m[1] in names:
            names.remove(m[1])
            out.append(block)
    if names:
        raise ValueError(names)
    text = "\n\n".join(out)
    # Share the already compiled parent enums. StoreProjection has only Store.
    text, n = re.subn(r"^  \| soroban_wasmi.error.Error.\w+ _ => fail panic\n", "", text, flags=re.M)
    if n != 8:
        raise ValueError("unexpected number of non-Store error cases")
    for item in ("stellar_xdr.generated", "soroban_wasmi.store.FuelError", "soroban_wasmi.error.Error"):
        text = text.replace(item, "srbl_host30."+item)
    text = text.replace(host+" where", host+" (D : Type) where").replace(
        "soroban_env_host.host.error.DebugInfo", "D").replace("Result "+host, "Result ("+host+" D)")
    return text+"\n\nend DisabledExtract\n#assert_module_standard_axioms\n"


def guard(ok, message):
    if not ok:
        raise ValueError(message)


def name(decl):
    return "::".join(p["Ident"][0] for p in decl["item_meta"]["name"] if "Ident" in p)


def specialize(data):
    """Specialize only the canonical pinned MIR. Keep both input guards and fail on other paths."""
    from copy import deepcopy
    data = deepcopy(data)
    tr = data["translated"]
    for f in tr["fun_decls"]:
        if f and isinstance(f["body"], dict):
            f["item_meta"]["is_local"] = True
    f = tr["fun_decls"][32]
    span = f["item_meta"]["span"]["Untagged"]["data"]
    guard(name(f) == "soroban_env_common::error::from" and
          tr["files"][span["file_id"]]["name"]["Local"].endswith(
              "/soroban-env-common-30.0.1/src/error.rs") and span["beg"]["line"] == 217, "wrong From")

    def variant(type_id, expected, tag, constructor):
        decl = tr["type_decls"][type_id]
        v = decl["kind"]["Enum"][tag]
        guard(name(decl) == expected and v["name"] == constructor and v["id"] == tag, "variant")

    variant(18, "soroban_wasmi::error::Error", 6, "Store")
    variant(19, "soroban_wasmi::store::FuelError", 0, "FuelMeteringDisabled")

    def select(block, index, local, ty, tag, target):
        switch = block["statements"][index]["kind"]["Switch"]
        d = switch["data"]
        scrutinee = d["scrutinee"]["Discriminant"]
        guard(scrutinee["kind"] == {"Local": local} and scrutinee["ty"]["Untagged"]["Adt"]["id"] == ty,
              "wrong switch operand")
        routes = {}
        for case, dest in d["branches"]:
            adt, i = case["Untagged"][0]["Discriminant"]
            guard(adt["id"] == ty and i not in routes, "switch cases")
            routes[i] = dest
        guard(routes.get(tag, d["fallback"]) == target, "wrong path")
        return switch["branches"]

    root = f["body"]["Structured"]["body"]
    outer = select(root, 26, 1, 18, 6, 4)
    store = outer[4]
    target, value = store["statements"][1]["kind"]["Assign"]
    src, field = value["Use"][0]["Move"]["kind"]["Projection"]
    guard(target["kind"] == {"Local": 7} and src["kind"] == {"Local": 1}
          and field == {"Field": [6, 0]}, "wrong payload")
    inner = select(store, 2, 7, 19, 0, 1)
    disabled = inner[1]
    # The moved field does not change the outer discriminant. Only two new
    # nullary constructors escape to the packing call. No borrow of local 1.
    stmts = disabled["statements"]
    for idx, local, ty, tag, expected, ctor in (
        (2, 19, 41, 1, "stellar_xdr::generated::sc_error_type::ScErrorType", "WasmVm"),
        (4, 20, 42, 6, "stellar_xdr::generated::sc_error_code::ScErrorCode", "InvalidAction")):
        variant(ty, expected, tag, ctor)
        dest, val = stmts[idx]["kind"]["Assign"]
        agg, fields = val["Aggregate"]
        adt, disc, field = agg["Adt"]
        guard(dest["kind"] == {"Local": local} and adt["id"] == ty and disc == tag
              and field is None and not fields, "wrong constructor")
    call = stmts[5]["kind"]["Call"]["call"]
    guard(name(tr["fun_decls"][call["func"]["Regular"]["kind"]["Fun"]]) ==
          "soroban_env_common::error::from_type_and_code" and
          [a["Move"]["kind"] for a in call["args"]] == [{"Local": 19}, {"Local": 20}]
          and stmts[5]["kind"]["Call"]["dest"]["kind"] == {"Local": 0}, "wrong packing call")
    cleanup = select(disabled, 8, 1, 18, 6, 0)[0]["statements"]
    guard([st["kind"] for st in cleanup] ==
          [{"StorageDead": i} for i in [*range(29, 20, -1), 1]] + ["Return"], "wrong cleanup")

    # Preserve the selected original instructions through Return. Other arms
    # are explicit rejection markers, not semantics for non-disabled errors.
    def reject(branch, n):
        template = root["statements"][0]
        unwind = dict(template, id=n+1, kind="UnwindResume")
        panic = {"name": [{"Ident": ["unsupported", 0]}],
                 "on_unwind": {"span": branch["span"], "id": n+2, "statements": [unwind]}}
        branch["statements"] = [dict(template, id=n, kind={"Panic": panic})]

    for i, br in enumerate(outer):
        if i != 4:
            reject(br, 10000 + 3*i)
    reject(inner[0], 11000)
    root["statements"] = root["statements"][:27]
    store["statements"] = store["statements"][:3]
    disabled["statements"] = stmts[:8] + cleanup
    return data
