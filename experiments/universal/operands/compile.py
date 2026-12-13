"""Generate typed Lean expressions from the pinned callback's normal edges."""
from dataclasses import dataclass
import json
from pathlib import Path
import sys
from textwrap import indent

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "selection"))
from lower import CALLBACK, CALLS, RESIDUALS, STEPS, decode, literals, name, require, walk


@dataclass(frozen=True)
class Expr:
    lean: str
    source: str = ""
    trap: str = "id"
    exit: str = ""


def constant(table, value):
    if "Deduplicated" in value:
        return table[value["Deduplicated"]]
    return value["Value"][1][0]


def global_value(data, gid):
    globals_ = data["global_decls"]
    table = {g["value"]["Value"][0]: g["value"]["Value"][1][0]
             for g in globals_ if g and isinstance(g["value"], dict) and "Value" in g["value"]}
    value = constant(table, globals_[gid]["value"])
    if "Str" in value:
        return Expr(json.dumps(value["Str"]))
    fn = data["fun_decls"][value["Call"][0]["kind"]["Fun"]]
    first, ret = walk(fn["body"], "Assign")
    require(first[0]["kind"] == {"Local": 1} and ret[0]["kind"] == {"Local": 0}
            and ret[1]["Ref"]["place"]["kind"] == {"Local": 1}, "unsupported promoted constant")
    if "Aggregate" in first[1]:
        ty, items = first[1]["Aggregate"]
        require("Array" in ty and items == [], "nonempty diagnostic argument list")
        return Expr("[]")
    return global_value(data, first[1]["Ref"]["place"]["kind"]["Global"]["id"])


def place(data, env, ref):
    k = ref["kind"]
    if "Local" in k:
        return env[k["Local"]]
    if "Global" in k:
        return global_value(data, k["Global"]["id"])
    parent, op = k["Projection"]
    value = place(data, env, parent)
    if op == "Deref":
        return value
    variant, field = op["Field"]
    require(field == 0, "unexpected projected field")
    if variant is None:
        require(value.source == "augmentedOk", "unexpected error code projection")
        return Expr(f"(o.code {value.lean})")
    return env[(value.lean, variant)]


def operand(data, env, item):
    if "Move" in item:
        return place(data, env, item["Move"])
    if "Copy" in item:
        return place(data, env, item["Copy"][0])
    if "Read" in item:
        return place(data, env, item["Read"])
    raise ValueError("unexpected operand")


def assign(data, table, env, dst, rhs):
    if "Use" in rhs:
        op = rhs["Use"][0]
        if "Const" in op:
            return Expr("true" if constant(table, op["Const"])["Bool"] else "false")
        return operand(data, env, op)
    if "Ref" in rhs:
        return place(data, env, rhs["Ref"]["place"])
    if "UnaryOp" in rhs:
        require(dst == 51 and "Cast" in rhs["UnaryOp"][0], "unexpected debug cast")
        return operand(data, env, rhs["UnaryOp"][1])
    adt, fields = rhs["Aggregate"]
    ty, variant, _ = adt["Adt"]
    decl = data["type_decls"][ty["id"]]
    type_name = name(decl)
    case = decl["kind"]["Enum"][variant]["name"] if variant is not None else None
    args = [operand(data, env, f) for f in fields]
    if type_name == CALLBACK:
        i = decl["item_meta"]["name"][-1]["Builtin"]
        require(i[0] == "Closure" and not args, "unexpected residual conversion")
        return Expr(["o.hostTrap", "o.lookupTrap", "o.hostTrap"][i[1]])
    if type_name == "stellar_xdr::generated::contract_cost_type::ContractCostType":
        require(case == "DispatchHostFunction", "unexpected charge")
        return Expr(".dispatchHostFunction")
    if type_name == "core::option::Option":
        return Expr("none" if case == "None" else f"(some {args[0].lean})")
    if type_name in ("soroban_env_common::vmcaller_env::VmCaller", ""):
        x, = args
        return x
    if type_name == "wasmi_core::trap::TrapCode":
        require(case == "BadSignature", "wrong trap code")
        return Expr("o.badSignature", exit="badSignature")
    if type_name == "core::result::Result":
        x, = args
        if dst == 48:
            return Expr(f"(.{'ok' if case == 'Ok' else 'error'} {x.lean})")
        require(dst == 68 and (case == "Ok" or x.exit in ("badSignature", "escalated")),
                "unknown pending outcome")
        return Expr(x.lean, exit="success" if case == "Ok" else x.exit)
    raise ValueError(f"unknown aggregate {type_name}")


def call(data, env, op):
    dst = op["dest"]["kind"]["Local"]
    fn = op["call"]["func"]["Regular"]["kind"]["Fun"]
    full = name(data["fun_decls"][fn])
    args = [operand(data, env, a) for a in op["call"]["args"]]
    if full in ("core::array::as_slice", "core::result::branch"):
        env[dst], = args
    elif full == "core::convert::into":
        v, = args
        env[dst] = v if v.exit == "badSignature" else Expr(f"(o.hostTrap {v.lean})", exit="escalated")
    elif full == "core::result::map_err":
        r, convert = args
        env[dst] = Expr(r.lean, r.source, convert.lean)
    elif full == "core::result::from_residual":
        e, = args
        require(dst == 0, "unexpected early return")
        env[dst] = Expr(e.lean, exit=RESIDUALS[e.source])
    else:
        method = full.split("::")[-1]
        if dst in CALLS:
            expected, source = CALLS[dst]
            require(expected == method, "changed call site")
        else:
            require(method in ("data", "clone", "error"), "unexpected effect")
            source = ""
        symbol = f"r{dst}"
        trap = "id" if method == "marshal_relative_from_self" else "o.hostTrap"
        env[dst] = Expr(symbol + ".1", source, trap)
        if method in ("get_ledger_sequence", "return_fuel_to_host", "add_fuel_to_vm"):
            # A mutable parameter returns its updated value next to the result.
            # The first two places are read by later instructions.
            index = {"get_ledger_sequence": 39, "return_fuel_to_host": 1, "add_fuel_to_vm": 105}[method]
            env[index] = Expr(symbol + ".2.1")
            next_state = symbol + ".2.2"
        else:
            next_state = symbol + ".2"
        text = f"let {symbol} := o.{method} " + " ".join(a.lean for a in args) + " " + env["state"]
        env["state"] = next_state
        return dst, text
    return dst, None


def render(data):
    table = literals(data)
    fn, = [f for f in data["fun_decls"] if f and name(f) == CALLBACK
           and isinstance(f["body"], dict) and "Ident" in f["item_meta"]["name"][-1]]

    def block(statements, init):
        env = init.copy()
        context = []
        for pos, st in enumerate(statements):
            k = st["kind"]
            if k == "Return":
                x = env[0]
                if x.exit == "success":
                    expr = f".done {x.lean} {env['state']}"
                else:
                    require(x.exit, "unresolved return")
                    expr = f".failed .{x.exit} {x.lean} {env['state']} (by decide)"
                break
            if "Switch" in k:
                sw = k["Switch"]
                info = sw["data"]
                tag, yes, no = decode(data, table, info)
                scrut = info["scrutinee"]
                x = (place(data, env, scrut["Discriminant"]) if "Discriminant" in scrut
                     else operand(data, env, scrut["Value"]))
                def branch(idx, bindings):
                    return block(sw["branches"][idx]["statements"] + statements[pos+1:], env | bindings)
                if x.lean in ("true", "false"):
                    expr = branch(yes if x.lean == "true" else no, {})
                    break
                site = x.source
                if tag == "soroban_wasmi::value::Value":
                    site = "isI64"
                    ok, err = "i64 bits", "other"
                    y = branch(yes, {(x.lean, 1): Expr("bits")})
                    n = branch(no, {})
                elif tag == "Bool":
                    ok, err = "true", "false"
                    y, n = branch(yes, {}), branch(no, {})
                else:
                    ok, err = f"ok v_{site}", f"error e_{site}"
                    y = branch(yes, {(x.lean, 0): Expr(f"v_{site}", site)})
                    error = f"e_{site}"
                    if tag == "core::ops::control_flow::ControlFlow" and x.trap != "id":
                        error = f"({x.trap} {error})"
                    n = branch(no, {(x.lean, 1): Expr(error, site)})
                require(site, "unbound switch")
                if tag == "Bool":
                    expr = (f"if {x.lean} then .yes .{site} (\n" + indent(y, "  ") +
                            f")\nelse .no .{site} (\n" + indent(n, "  ") + ")")
                else:
                    expr = (f"match {x.lean} with\n| .{ok} => .yes .{site} (\n" + indent(y, "  ") +
                            f")\n| .{err} => .no .{site} (\n" + indent(n, "  ") + ")")
                break
            if "Call" in k:
                dst, binding = call(data, env, k["Call"])
                if binding:
                    context.append(("let", binding))
            elif "Assign" in k:
                dest, rhs = k["Assign"]
                dst = dest["kind"]["Local"]
                env[dst] = assign(data, table, env, dst, rhs)
            else:
                require(isinstance(k, dict) and set(k) <= {"StorageLive", "StorageDead", "Drop"}, "unsupported op")
                continue
            if dst in STEPS:
                context.append(("step", STEPS[dst]))
        else:
            raise ValueError("unterminated block")
        for kind, text in reversed(context):
            expr = text + "\n" + expr if kind == "let" else f".step .{text} (\n" + indent(expr, "  ") + ")"
        return expr

    text = block(fn["body"]["Structured"]["body"]["statements"], {1: Expr("caller"), "state": "initial"})
    return """import Operands
namespace CallbackOperands
open CallerSelect
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def generated {S H C E T : Type} (o : Ops S H C E T) (caller : C) (initial : S) :
    Execution S T Projected.program :=
""" + indent(text, "  ") + "\nend CallbackOperands\n#assert_module_standard_axioms\n"
