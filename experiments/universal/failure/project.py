"""Checked projection of each callback branch after augmentation of a body error."""
import re


def require(ok, message):
    if not ok:
        raise ValueError(message)


def abstract(raw):
    # Both opaque types are merely transported, never inspected or constructed.
    # Generalize the *types*, keeping all generated expressions.
    for ty in ["soroban_env_host.host.error.DebugInfo", "soroban_env_host.host.Host"]:
        raw, n = re.subn(r'/-- \[[^\n]*\]\n[^\n]*\n[^\n]*\n(?:    Visibility: public -/\n)?'
                         r'@\[rust_type "[^\n]*"\]\naxiom ' + re.escape(ty) + r' : Type', '', raw)
        require(n == 1, "unexpected opaque type")
    raw = raw.replace('structure soroban_env_host.host.error.HostError where',
                      'structure soroban_env_host.host.error.HostError (D : Type) where')
    raw = re.sub(r'\bsoroban_env_host\.host\.error\.HostError(?=[)\n])',
                 '(soroban_env_host.host.error.HostError D)', raw)
    raw = raw.replace('Option soroban_env_host.host.error.DebugInfo', 'Option D')
    raw = raw.replace(': soroban_env_host.host.Host)', ': H)')
    require("axiom " not in raw and "sorry" not in raw, "opaque dependencies")
    return raw.replace('namespace srbl_failure', 'namespace srbl_failure\nvariable {D H : Type}')


def walk(node):
    if isinstance(node, dict):
        yield node
        for v in node.values():
            yield from walk(v)
    elif isinstance(node, list):
        for v in node:
            yield from walk(v)


def name(f):
    return "::".join(i["Ident"][0] for i in f["item_meta"]["name"] if "Ident" in i)


def projection(original):
    d = original["translated"]
    target = "soroban_env_host::vm::dispatch::get_ledger_sequence"
    f, = [f for f in d["fun_decls"] if f and name(f) == target
          and "Ident" in f["item_meta"]["name"][-1] and isinstance(f["body"], dict)]
    span = f["item_meta"]["span"]["Untagged"]["data"]
    src = d["files"][span["file_id"]]
    require(not f["item_meta"]["is_local"] and src["crate_name"] == "soroban_env_host"
            and src["name"]["Local"].endswith("/soroban-env-host-30.0.1/src/vm/dispatch.rs")
            and span["beg"]["line"] == 305, "wrong production callback")
    discriminants = {}
    for node in walk(d):
        pair = node.get("Value")
        if (isinstance(pair, list) and len(pair) == 2 and isinstance(pair[1], list)
                and pair[1] and isinstance(pair[1][0], dict) and "Discriminant" in pair[1][0]):
            ty, tag = pair[1][0]["Discriminant"]
            variants = d["type_decls"][ty["id"]]["kind"]["Enum"]
            discriminants[pair[0]] = variants[tag]["name"]

    def arm(switch, var, expected):
        data = switch["data"]
        require(data["scrutinee"]["Discriminant"]["kind"] == {"Local": var}
                and data["fallback"] is None, "unexpected tested value")
        arms = {}
        for key, i in data["branches"]:
            index = key["Deduplicated"] if "Deduplicated" in key else key["Value"][0]
            arms[discriminants[index]] = switch["branches"][i]
        require(set(arms) == set(expected) and len(data["branches"]) == 2, "wrong variants")
        return arms

    def calls(block):
        return [s["kind"]["Call"] for s in block["statements"] if "Call" in s["kind"]]

    def callee(c):
        return name(d["fun_decls"][c["call"]["func"]["Regular"]["kind"]["Fun"]])

    def dest(c):
        return c["dest"]["kind"]["Local"]

    def arg(c, i=0):
        return c["call"]["args"][i]["Move"]["kind"]["Local"]

    def rhs(block, local):
        v, = [s["kind"]["Assign"][1] for s in block["statements"]
              if "Assign" in s["kind"] and s["kind"]["Assign"][0]["kind"] == {"Local": local}]
        return v

    def moved(block, local):
        return rhs(block, local)["Use"][0]["Move"]["kind"]

    def field(place, local, variant):
        src, proj = place["Projection"]
        require(src["kind"] == {"Local": local} and proj == {"Field": [variant, 0]},
                "wrong payload source")

    def splitting(block):
        sw, = [s["kind"]["Switch"] for s in block["statements"] if "Switch" in s["kind"]]
        return sw

    def residual(block, branch):
        convert, = calls(block)
        require(callee(convert) == "core::result::from_residual" and dest(convert) == 0,
                "residual is not returned")
        field(moved(block, moved(block, arg(convert))["Local"]), dest(branch), 1)
        return ".residual"

    def stage(block, seq, saved, op):
        run, mapped, branch = seq
        require([callee(c) for c in seq] == [op, "core::result::map_err", "core::result::branch"]
                and arg(mapped) == dest(run) and arg(branch) == dest(mapped), "broken status flow")
        arms = arm(splitting(block), dest(branch), ["Continue", "Break"])
        passed = arms["Continue"]
        failed = residual(arms["Break"], branch)
        if op.endswith("::try_mut"):
            next_op = "soroban_env_host::vm::fuel_refillable::FuelRefillable::add_fuel_to_vm"
            nested = stage(passed, calls(passed), saved, next_op)
            return f"(.caller {nested} {failed})"
        require(not calls(passed) and moved(passed, 0) == {"Local": saved}, "lost pending trap")
        return f"(.refill .pending {failed})"

    def error_arm(block, aug):
        slice_, error, into, *rest = calls(block)
        require([callee(c) for c in (slice_, error, into)] == [
            "core::array::as_slice", "soroban_env_host::host::error::error", "core::convert::into"],
            "unexpected escalation")
        copied = rhs(block, arg(error, 1))["Use"][0]["Copy"][0]["kind"]
        host_error = copied["Projection"][0]["kind"]["Local"]
        field(copied, host_error, None)
        field(moved(block, host_error), dest(aug), 1)
        require(moved(block, arg(into)) == {"Local": dest(error)}, "wrong trap conversion")
        saved, = [s["kind"]["Assign"][0]["kind"]["Local"] for s in block["statements"]
                  if "Assign" in s["kind"] and "Aggregate" in s["kind"]["Assign"][1]
                  and s["kind"]["Assign"][1]["Aggregate"][0]["Adt"][1] == 1]
        _, values = rhs(block, saved)["Aggregate"]
        require(moved(block, values[0]["Move"]["kind"]["Local"]) == {"Local": dest(into)},
                "wrong pending error")
        return stage(block, rest, saved, "soroban_env_common::vmcaller_env::try_mut")

    trees = []
    for block in walk(f["body"]["Structured"]["body"]):
        if "statements" not in block:
            continue
        for i, s in enumerate(block["statements"]):
            if "Call" in s["kind"]:
                c = s["kind"]["Call"]
                if callee(c) == "soroban_env_host::host::augment_err_result":
                    sw = splitting(dict(statements=block["statements"][i+1:]))
                    arms = arm(sw, dest(c), ["Ok", "Err"])
                    trees.append(error_arm(arms["Err"], c))
    require(len(trees) == 4, "incomplete augmentation sites")
    return """import FailureTail
namespace Failure

def extracted : List Tail := [
  """ + ",\n  ".join(trees) + "]\nend Failure\n"
