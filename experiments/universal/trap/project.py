"""Checked normal-path projection of Wasmi boxes and Soroban error dispatch."""
import json
import re


def require(ok, message):
    if not ok:
        raise ValueError(message)


def name(f):
    return "::".join(i["Ident"][0] for i in f["item_meta"]["name"] if "Ident" in i)


def program(data):
    d = data["translated"]
    binding(d)
    core = "/wasmi_core-0.13.0/src/"
    wasmi = "/soroban-wasmi-29.0.0/src/"
    down = "/downcast-rs-1.2.1/src/lib.rs"
    std = "/rustc/library/core/src/"
    boxed = "/rustc/library/alloc/src/boxed/convert.rs"

    def body(file, line, method, macro=None):
        blocks = []
        for f in filter(None, d["fun_decls"]):
            meta = f["item_meta"]
            if meta["name"][-1].get("Ident") != [method, 0]:
                continue
            origin = meta["span"]["Untagged"]
            span = origin["data"]
            src = d["files"][span["file_id"]]["name"]["Local"]
            if src.endswith(file) and span["beg"]["line"] == line:
                require(not meta["is_local"] and isinstance(f["body"], dict), "opaque " + method)
                if macro:
                    m = origin["generated_from_span"]
                    require(d["files"][m["file_id"]]["name"]["Local"].endswith(down)
                            and m["beg"]["line"] == macro, "wrong macro origin")
                blocks.append(f["body"]["Structured"]["body"])
        block, = blocks
        return block

    def kinds(block, key):
        return [s["kind"][key] for s in block["statements"] if key in s["kind"]]

    def sequence(block):
        for s in block["statements"]:
            k = s["kind"]
            if "Call" in k:
                fn = k["Call"]["call"]["func"].get("Regular", {}).get("kind", {}).get("Fun")
                yield name(d["fun_decls"][fn]).split("::")[-1] if fn is not None else "dyn"
            if "Switch" in k:
                for arm in k["Switch"]["branches"]:
                    yield from sequence(arm)

    def verify(block, calls):
        require(list(sequence(block)) == calls.split(), "wrong call order")

    def rhs(block, local):
        val, = [v for k, v in kinds(block, "Assign") if k["kind"] == {"Local": local}]
        return val

    def moved(block, local):
        return rhs(block, local)["Use"][0]["Move"]["kind"]

    def variant(block, local):
        ty, index, _ = rhs(block, local)["Aggregate"][0]["Adt"]
        return d["type_decls"][ty["id"]]["kind"]["Enum"][index]["name"]

    def values(block, local):
        return [v["Move"]["kind"]["Local"] for v in rhs(block, local)["Aggregate"][1]]

    def call_arg(c):
        return c["call"]["args"][0]["Move"]["kind"]["Local"]

    def move_into(block, local, source):
        require(moved(block, local) == {"Local": source}, "wrong payload move")

    def vtable(block, target):
        dyn, = [c["call"]["func"]["Dynamic"] for c in kinds(block, "Call")
                if "Dynamic" in c["call"]["func"]]
        place = dyn[0]["Read"]
        fields = []
        while "Projection" in place["kind"]:
            place, step = place["kind"]["Projection"]
            if isinstance(step, dict):
                fields.append(step["Field"][1])
        tables = {}
        for ty in filter(None, d["type_decls"]):
            if ty["item_meta"]["name"][-1].get("Builtin") == ["VTable", 0]:
                tables[name(ty)] = ty
        slots = ["wasmi_core::host_error::HostError", "downcast_rs::DowncastSync", "downcast_rs::Downcast"]
        resolved = [tables[t]["kind"]["Struct"][i]["name"]
                    for t, i in zip(slots, reversed(fields), strict=True)]
        require(resolved == ["super_trait_2", "super_trait_0", target], "unexpected dynamic call")

    ops = []
    packed = body(core+"trap.rs", 185, "from")
    verify(packed, "new with_reason")
    new, reason = kinds(packed, "Call")
    move_into(packed, call_arg(new), 1)
    ops.append(".boxPayload")
    source, = values(packed, call_arg(reason))
    cast, operand = rhs(packed, source)["UnaryOp"]
    require("VTable" in cast["Cast"]["Unsize"][1] and operand["Move"]["kind"] == new["dest"]["kind"],
            "wrong host erasure")
    ops.append(".erase")
    require(variant(packed, call_arg(reason)) == "Host", "wrong reason")
    ops.append(".hostReason")
    box = body(core+"trap.rs", 95, "with_reason")
    verify(box, "new")
    new, = kinds(box, "Call")
    move_into(box, call_arg(new), 1)
    require(values(box, 0) == [new["dest"]["kind"]["Local"]], "lost reason")
    ops.append(".boxReason")
    tagged = body(wasmi+"engine/mod.rs", 587, "host")
    require(variant(tagged, 0) == "Host", "wrong tag")
    move_into(tagged, values(tagged, 0)[1], 2)
    ops.append(".tag")
    untag = body(wasmi+"engine/mod.rs", 595, "into_trap")
    sw, = kinds(untag, "Switch")
    for b, i in ((untag, 0), (sw["branches"][1], 1)):
        origin, field = moved(b, moved(b, 0)["Local"])["Projection"]
        require(origin["kind"] == {"Local": 1} and field == {"Field": [i, i]}, "wrong tag payload")
    ops.append(".untag")
    vm = body(wasmi+"error.rs", 58, "from")
    require(variant(vm, 0) == "Trap", "wrong VM error")
    move_into(vm, values(vm, 0)[0], 1)
    ops.append(".vmError")
    verify(body(core+"trap.rs", 167, "trap_code"), "trap_code")
    for line, method, arm, op in [(85, "trap_code", "InstructionTrap", ".probeInstruction"),
                                  (76, "into_host", "Host", ".intoHost")]:
        b = body(core+"trap.rs", line, method)
        switch = kinds(b, "Switch")[0]
        ty, index = switch["data"]["branches"][0][0]["Value"][1][0]["Discriminant"]
        require(d["type_decls"][ty["id"]]["kind"]["Enum"][index]["name"] == arm
                and switch["data"]["fallback"] == 1 and variant(switch["branches"][1], 0) == "None"
                and variant(b, 0) == "Some", "incorrect trap classification")
        ops.append(op)
    verify(body(core+"trap.rs", 140, "downcast"), "into_host and_then map")
    verify(body(core+"trap.rs", 146, "call_once"), "downcast ok")
    verify(body(std+"option.rs", 1539, "and_then"), "dyn")
    verify(body(std+"option.rs", 1160, "map"), "dyn")
    verify(body(std+"result.rs", 709, "ok"), "")
    is_type = body(core+"host_error.rs", 60, "is", 250)
    verify(is_type, "dyn is")
    vtable(is_type, "method_as_any")
    verify(body(down, 192, "as_any"), "")
    ops.append(".asAny")
    verify(body(std+"any.rs", 196, "is"), "of dyn eq")
    verify(body(std+"any.rs", 142, "type_id"), "of")
    ops.append(".checkIdentity")
    dynamic = body(core+"host_error.rs", 60, "downcast", 256)
    verify(dynamic, "is dyn downcast unwrap")
    vtable(dynamic, "method_into_any")
    verify(body(down, 190, "into_any"), "")
    ops.append(".intoAny")
    checked = body(boxed, 336, "downcast")
    verify(checked, "is downcast_unchecked")
    for b in (dynamic, checked):
        switch, = kinds(b, "Switch")
        require(switch["data"]["scrutinee"]["Value"]["Move"]["kind"] == kinds(b, "Call")[0]["dest"]["kind"]
                and variant(switch["branches"][1], 0) == "Err" and variant(b, 0) == "Ok",
                "wrong downcast branches")
    verify(body(boxed, 367, "downcast_unchecked"), "is into_raw_with_allocator from_raw_in")
    ops.append(".checkBox")
    _, _, unwrap_arg, unwrap = kinds(dynamic, "Call")
    require(call_arg(unwrap) == unwrap_arg["dest"]["kind"]["Local"] and
            values(dynamic, 0) == [unwrap["dest"]["kind"]["Local"]], "wrong unwrap argument")
    ops.append(".unwrap")
    extract = body(core+"trap.rs", 147, "call_once")
    src, deref = moved(extract, 0)["Projection"]
    origin, member = moved(extract, src["kind"]["Local"])["Projection"]
    require(deref == "Deref" and origin["kind"] == {"Local": 2} and member == {"Field": [None, 0]},
            "wrong returned payload")
    ops.append(".moveOut")
    return ops


def meter(source):
    raw, = re.findall(r"^fn vm::<impl [^\n]*>::metered_func_call\(.*?^\}", source, re.M | re.S)
    # Normalize only the path above the pinned registry crate.
    return re.sub(r"/[^\s]+/soroban-env-host-30\.0\.1/src/", "/soroban-env-host-30.0.1/src/", raw)


def caller(raw):
    """Check the compiled post-Func::call success/failure edges and diagnostic operands."""
    blocks = dict(re.findall(r"^    bb(\d+): \{(.*?)^    \}", raw, re.M | re.S))

    def row(block, *expected):
        body = blocks[str(block)]
        for term in expected:
            require(term in body, f"bb{block} missing {term}")

    require("debug func_sym => _3;" in raw and "debug host => _2;" in raw,
            "wrong host or function symbol")
    row(53, "_82 = soroban_wasmi::Func::call", "return: bb54,")
    row(54, "drop(_86)", "return: bb55,")
    row(55, "return: bb56,")
    row(56, "_102 = ", "try_borrow_mut_or_err(move _103)", "return: bb57,")
    row(57, "_101 = ", "::branch(move _102)", "return: bb58,")
    row(58, "discriminant(_101)", "0: bb59, 1: bb60,")
    row(59, "(_101 as Continue)", "return: bb61,")
    row(60, "_106 = copy ((_101 as Break)", "::from_residual(copy _106)")
    row(61, "_97 = ", "::return_fuel_to_host(copy _98, copy _2)", "return: bb62,")
    row(62, "_96 = ", "::branch(move _97)", "return: bb63,")
    row(63, "discriminant(_96)", "0: bb64, 1: bb65,")
    row(64, "drop(_100)", "return: bb67,")
    row(65, "_109 = move ((_96 as Break)", "::from_residual(copy _109)")
    row(67, "discriminant(_82)", "1: bb68,")
    row(68, "_111 = move ((_82 as Err)", "discriminant(_111)", "8: bb70,")
    row(70, "_113 = move ((_111 as Trap).0:", "_115 = &_113;",
        "_114 = soroban_wasmi::wasmi_core::Trap::trap_code(move _115)", "return: bb71,")
    row(71, "discriminant(_114)", "1: bb72, 0: bb78,")
    row(78, "_133 = move _113;",
        "_132 = soroban_wasmi::wasmi_core::Trap::downcast::<host::error::HostError>(move _133)",
        "return: bb79,")
    row(79, "discriminant(_132)", "1: bb80, 0: bb84,")
    row(80, "_135 = move ((_132 as Some).0: host::error::HostError)",
        "_141 = soroban_env_common::Symbol::to_val(copy _3)", "return: bb81,")
    row(81, "_143 = &(_135.0: soroban_env_common::Error);",
        "_142 = soroban_env_common::Error::to_val(move _143)", "return: bb82,")
    row(82, "_139 = &_140;", "_138 = copy _139 as &[soroban_env_common::Val]",
        "::log_diagnostics(copy _2, move _137, move _138)", "return: bb83,")
    row(83, "_144 = move _135;",
        "_0 = std::result::Result::<soroban_env_common::Val, host::error::HostError>::Err(move _144)",
        "goto -> bb116")
    msg, = re.findall(r'_137 = const "([^"\n]*)";', blocks["80"])
    args, = re.findall(r'_140 = \[([^\]]+)\];', blocks["82"])
    return msg, [{'_141': '.symbol', '_142': '.code'}[arg.removeprefix('move ')]
                 for arg in args.split(', ')]


def generate(data, raw):
    ops = program(data)
    msg, fields = caller(raw)
    return f"""import TrapModel

namespace TrapTransport

def validation : List Op :=
  [{", ".join(ops[:7])},
   {", ".join(ops[7:])}]

def diagnostic : String := {json.dumps(msg)}

def fields : List Field := [{", ".join(fields)}]

end TrapTransport
"""


def binding(d):
    """Check that the wrapper's payload, trait implementation and requested type agree."""
    def local(label):
        f, = [f for f in d["fun_decls"] if f and f["item_meta"]["is_local"]
              and name(f) == "srbl_trap::" + label]
        call, = [s["kind"]["Call"] for s in f["body"]["Structured"]["body"]["statements"]
                 if "Call" in s["kind"]]
        regular = call["call"]["func"]["Regular"]
        callee = d["fun_decls"][regular["kind"]["Fun"]]
        return f, callee, regular["generics"]

    wrap, constructor, generics = local("wrap")
    _, take, target = local("take")
    payload, = wrap["signature"]["inputs"]
    ident, ty = payload["Value"]
    host = d["type_decls"][ty["Adt"]["id"]]
    require(name(host) == "soroban_env_host::host::error::HostError", "wrong concrete error type")
    require(name(constructor) == "wasmi_core::trap::from"
            and name(take) == "wasmi_core::trap::downcast"
            and generics["types"] == target["types"] == [{"Deduplicated": ident}],
            "constructor and downcast have different types")
    proof, = generics["trait_refs"]
    key, impl = proof["skip_binder"]["Value"]
    same, = target["trait_refs"]
    require(same["skip_binder"] == {"Deduplicated": key}, "different trait instance")
    instance = d["trait_impls"][impl["kind"]["TraitImpl"]["id"]]
    trait = instance["impl_trait"]
    span = instance["item_meta"]["span"]["Untagged"]["data"]
    src = d["files"][span["file_id"]]
    require(src["name"]["Local"].endswith("/soroban-env-host-30.0.1/src/vm.rs")
            and span["beg"]["line"] == 46 and not instance["is_negative"]
            and name(d["trait_decls"][trait["id"]]) == "wasmi_core::host_error::HostError"
            and trait["generics"]["types"] == generics["types"], "wrong HostError implementation")
