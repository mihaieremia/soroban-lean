"""Checked structural projections for the pinned Charon registration and callback."""
import json
from collections import Counter

TARGET = "soroban_env_host::vm::dispatch::get_ledger_sequence"
REGISTRY = "soroban_env_host::vm::func_info::HOST_FUNCTIONS"
PHASES = """data clone tracing_enabled trace_env_call return_fuel_to_host charge_budget
get_ledger_sequence trace_env_ret augment_err_result check_env_arg marshal_relative_from_self
try_mut add_fuel_to_vm error""".split()
CORE = {"core::array::as_slice", "core::convert::into", "core::result::branch",
        "core::result::from_residual", "core::result::map_err"}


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


def method(data, full, file, line):
    f, = [x for x in data["fun_decls"] if x and name(x) == full
          and isinstance(x["body"], dict) and "Structured" in x["body"]
          and "Ident" in x["item_meta"]["name"][-1]]
    meta = f["item_meta"]
    span = meta["span"]["Untagged"]["data"]
    src = data["files"][span["file_id"]]
    require(not meta["is_local"] and src["crate_name"] == "soroban_env_host"
            and src["name"]["Local"].endswith("/soroban-env-host-30.0.1/src/vm/" + file)
            and span["beg"]["line"] == line, "wrong production source")
    return f


def traces(data):
    callback = method(data, TARGET, "dispatch.rs", 305)
    calls = Counter()
    for c in walk(callback["body"], "Call"):
        calls[name(data["fun_decls"][c["call"]["func"]["Regular"]["kind"]["Fun"]])] += 1

    def execute(block, paths):
        # Ignore unwinding edges. Follow every syntactic branch without assuming
        # any branch is feasible or a call succeeds.
        for statement in block["statements"]:
            k = statement["kind"]
            if k == "Return":
                for path in paths:
                    yield path, True
                return
            if "Call" in k:
                fid = k["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]
                full = name(data["fun_decls"][fid])
                if full not in CORE:
                    phase = full.split("::")[-1]
                    require(phase in PHASES and full.startswith("soroban_"), "unknown phase")
                    paths = [p + (phase,) for p in paths]
            elif "Switch" in k:
                continuing = []
                for branch in k["Switch"]["branches"]:
                    for path, returned in execute(branch, paths):
                        if returned:
                            yield path, True
                        else:
                            continuing.append(path)
                paths = continuing
            else:
                require(isinstance(k, dict) and set(k) <= {"StorageLive", "StorageDead", "Assign", "Drop"},
                        "unsupported normal-path statement")
        for path in paths:
            yield path, False

    paths = []
    for path, returned in execute(callback["body"]["Structured"]["body"], [()]):
        require(returned, "callback path falls through")
        paths.append(path)
    return paths, calls


def emit(paths, registration):
    rows = ",\n   ".join("[" + ", ".join("." + p for p in path) + "]" for path in paths)
    phases = " | ".join(PHASES)
    mod, export, arity, dispatch = registration
    return f"""namespace Callback
inductive Phase where
  | {phases}
  deriving DecidableEq, BEq

def registration : String × String × Nat × String :=
  ({json.dumps(mod)}, {json.dumps(export)}, {arity}, {json.dumps(dispatch)})

def paths : List (List Phase) :=
  [{rows}]
end Callback
"""


def relative_roots(translated):
    # Input is serialized with --no-dedup-serialized-ast. Only the two U32Val
    # bodies are requested. Other function bodies must not enter this proof.
    methods = {"absolute_to_relative", "marshal_relative_from_self"}
    for f in filter(None, translated["fun_decls"]):
        meta = f["item_meta"]
        path = meta["name"]
        suffix = path[-1].get("Ident", [""])[0]
        if suffix in methods and "Impl" in path[-2]:
            span = meta["span"]["Untagged"]["data"]
            file = translated["files"][span["file_id"]]
            require(file["name"]["Local"].endswith("/soroban-env-host-30.0.1/src/vm/dispatch.rs")
                    and span["beg"]["line"] == 140 and not meta["is_local"]
                    and isinstance(f["body"], dict) and "Structured" in f["body"], "U32Val impl")
            meta["is_local"] = True
            methods.remove(suffix)
        else:
            f["body"] = "Opaque"
    require(not methods, "missing relative conversion")


def relative_lean(raw):
    # Keep both bodies and replace unreachable externals with parameters.
    prefix = "soroban_env_common.num.U32Val.Insts.Soroban_env_hostVmDispatchRelativeObjectConversion."
    parts = []
    for method in ["absolute_to_relative", "marshal_relative_from_self"]:
        key = "def\n  " + prefix + method + "\n"
        require(raw.count(key) == 1, method)
        parts.append(key + raw.split(key)[1].split("\n\n")[0])
    body = "\n\n".join(parts)
    cvt = ("(wasmi_core.trap.Trap.Insts.CoreConvertFrom\n"
           "      soroban_env_host.host.error.HostError.Insts.Wasmi_coreHost_errorHostError)")
    require(body.count(cvt) == 1 and "sorry" not in body and "axiom" not in body, "unexpected relative body")
    body = body.replace(cvt, "trapFrom").replace("soroban_env_host.host.Host", "HostTy")
    body = body.replace("soroban_env_host.host.error.HostError", "ErrorTy").replace("wasmi_core.trap.Trap", "TrapTy")
    body = body.replace(prefix + "absolute_to_relative\n      self host", prefix + "absolute_to_relative (ErrorTy := ErrorTy)\n      self host")
    return """import Marshal
open Aeneas Aeneas.Std Result
namespace srbl_host30
variable {HostTy ErrorTy TrapTy : Type} (trapFrom : core.convert.From TrapTy ErrorTy)
""" + body + "\nend srbl_host30\n"


def registration(data):
    registry = method(data, REGISTRY, "func_info.rs", 150)
    static, = [g for g in data["global_decls"] if g and g["item_meta"]["name"][-1] == {"Ident": ["HOST_FUNCTIONS", 0]}]
    require(static["value"]["Value"][1][0]["Call"][0]["kind"]["Fun"] == registry["def_id"], "static initializer")
    strings = {}
    for g in filter(None, data["global_decls"]):
        value = g.get("value")
        if isinstance(value, dict) and "Value" in value:
            idx, payload = value["Value"]
            if "Str" in payload[0]:
                strings[idx] = payload[0]["Str"]

    def literal(rhs):
        g = data["global_decls"][rhs["Ref"]["place"]["kind"]["Global"]["id"]]
        v = g["value"]
        return strings[v["Deduplicated"] if "Deduplicated" in v else v["Value"][0]]

    def locals_of(f):
        local = {}
        for lhs, rhs in walk(f["body"], "Assign"):
            require(lhs["kind"]["Local"] not in local, "non-unique assignment")
            local[lhs["kind"]["Local"]] = rhs
        return local

    fields = locals_of(registry)
    rows, = [v["Aggregate"][1] for v in fields.values() if "Aggregate" in v and "Array" in v["Aggregate"][0]]
    keys = []
    matches = []
    for pos, ref in enumerate(rows):
        adt, row = fields[ref["Move"]["kind"]["Local"]]["Aggregate"]
        require(name(data["type_decls"][adt["Adt"][0]["id"]]) ==
                "soroban_env_host::vm::func_info::HostFuncInfo", "registration type")
        mod, export, arity, closing, low, high = row
        key = tuple(literal(fields[p["Move"]["kind"]["Local"]]) for p in (mod, export))
        keys.append(key)
        if key == ("x", "3"):
            matches.append((pos, arity, closing, low, high))
    (position, arity, closing, low, high), = matches
    require(len(keys) == len(set(keys)), "duplicate host registration")
    for bound in (low, high):
        kind, payload = fields[bound["Move"]["kind"]["Local"]]["Aggregate"]
        require(kind["Adt"][1] == 0 and not payload, "unexpected protocol bound")
    zero, = [v["Value"][1][0] for v in walk(registry["body"], "Const")
             if "Value" in v and v["Value"][0] == arity["Const"]["Deduplicated"]]
    require(zero["Integer"]["Unsigned"] == ["U32", "0"], "nonzero arity")
    cast, fn = fields[closing["Move"]["kind"]["Local"]]["UnaryOp"]
    require(cast == {"Cast": "FnDefToFnPtr"}, "function pointer expected")
    f = data["fun_decls"][fn["Const"]["Value"][1][0]["FnDef"]["kind"]["Fun"]]
    require(f["item_meta"]["name"][-2:] ==
            [{"Builtin": ["Closure", position]}, {"Builtin": ["ClosureAsFn", 0]}], "registration closure")
    for expected in [REGISTRY + "::call_once", REGISTRY + "::call_mut", REGISTRY + "::call",
                     "soroban_wasmi::linker::func_wrap"]:
        call, = walk(f["body"], "Call")
        next_f = data["fun_decls"][call["call"]["func"]["Regular"]["kind"]["Fun"]]
        require(name(next_f) == expected, "registration chain")
        if expected.endswith("func_wrap"):
            values = locals_of(f)
            _, module, export, callback = call["call"]["args"]
            def arg(v):
                place = values[v["Move"]["kind"]["Local"]]["Ref"]["place"]["kind"]
                return literal(values[place["Projection"][0]["kind"]["Local"]])
            key = arg(module), arg(export)
            require(key == keys[position], "linker strings differ")
            target = name(data["fun_decls"][callback["Const"]["Value"][1][0]["FnDef"]["kind"]["Fun"]])
            require(target == TARGET, "wrong linker target")
            return (*key, int(zero["Integer"]["Unsigned"][1]), target), position, len(rows)
        f = next_f
