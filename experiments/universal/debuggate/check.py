"""Check x.3 diagnostic gate and event guard lifetime against the frozen LLBC."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from escalation.check import llbc
from extension import replay
from failure.project import walk, name
from schedule.check import require, sha

IMPORTS = ("escalation", "tracecells", "shadow")


def extract(d, layout):
    host, = (t for t in filter(None, layout["type_decls"])
             if name(t) == "soroban_env_host::host::HostImpl")
    fields = [a["name"] for a in host["kind"]["Struct"]]
    bools = {}
    for node in walk(d):
        v = node.get("Value")
        if (isinstance(v, list) and len(v) == 2 and isinstance(v[1], list)
                and v[1] and isinstance(v[1][0], dict) and "Bool" in v[1][0]):
            bools[v[0]] = v[1][0]["Bool"]

    def body(file, line, terminal):
        found = []
        for f in filter(None, d["fun_decls"]):
            if name(f).split("::")[-1] != terminal:
                continue
            loc = f["item_meta"]["span"]["Untagged"]["data"]
            path = d["files"][loc["file_id"]]["name"].get("Local", "")
            if loc["beg"]["line"] == line and path.endswith("/soroban-env-host-30.0.1/src/" + file):
                found.append(f["body"]["Structured"]["body"])
        block, = found
        return block

    def kinds(block, key):
        return [s["kind"][key] for s in block["statements"] if key in s["kind"]]

    def normalize(place):
        if "Projection" in place:
            base, op = place["Projection"]
            require(op == "Deref", "unexpected projection")
            return deref(base["kind"]["Local"])
        return place

    def assign(block, dest):
        rhs, = [v for dst, v in kinds(block, "Assign") if normalize(dst["kind"]) == dest]
        return rhs

    def local(index):
        return {"Local": index}

    def deref(index):
        return {"Projection": [{"kind": local(index)}, "Deref"]}

    def field(block, dest):
        target = assign(block, local(dest))["Ref"]["place"]["kind"]["Projection"][1]
        return fields[target["Field"][1]]

    def bit(block, dest):
        return bools[assign(block, dest)["Use"][0]["Const"]["Deduplicated"]]

    def ops(block):
        values = []
        for s in block["statements"]:
            k = s["kind"]
            if "Call" in k:
                call = k["Call"]
                idx = call["call"]["func"]["Regular"]["kind"]["Fun"]
                values.append(name(d["fun_decls"][idx]).split("::")[-1])
            elif "Drop" in k:
                values.append("drop" + str(k["Drop"]["place"]["kind"].get("Local", "proj")))
            elif "Switch" in k:
                values.append("branch")
            elif "Assign" in k and "Projection" in k["Assign"][0]["kind"]:
                values.append("write")
        return " ".join(values)

    def arm(sw, target, variant):
        data = sw["data"]
        (key, i), = data["branches"]
        ty, tag = key["Value"][1][0]["Discriminant"]
        actual = d["type_decls"][ty["id"]]["kind"]["Enum"][tag]["name"]
        require(normalize(data["scrutinee"]["Discriminant"]["kind"]) == target and actual == variant,
                "unexpected discriminant")
        require(data["fallback"] != i and not ops(sw["branches"][data["fallback"]]),
                "unexpected fallback effect")
        return sw["branches"][i]

    outer = body("host.rs", 695, "with_debug_mode_allowing_new_objects")
    require(field(outer, 5) == "diagnostic_level", "level selection")
    require(ops(outer).startswith("deref try_borrow_or_err branch "), "level borrow")
    shared = arm(kinds(outer, "Switch")[0], local(4), "Ok")
    require(ops(shared) == "deref branch branch drop8", "level release")
    test, cond = kinds(shared, "Switch")
    require(bit(arm(test, deref(10), "Debug"), local(9)) and
            not bit(test["branches"][test["data"]["fallback"]], local(9)), "level polarity")
    (key, i), = cond["data"]["branches"]
    require(not bools[key["Deduplicated"]] and not ops(cond["branches"][i]) and
            cond["data"]["scrutinee"]["Value"]["Move"]["kind"] == local(9), "debug branch")
    active = cond["branches"][cond["data"]["fallback"]]
    require(ops(active) == "deref try_borrow_mut branch budget_ref with_shadow_mode deref try_borrow_mut branch",
            "shadow call order")
    require(field(active, 13) == field(active, 25) == "disable_tracing", "trace selection")
    enter, leave = kinds(active, "Switch")
    first = arm(enter, local(12), "Ok")
    last = arm(leave, local(24), "Ok")
    require(ops(first) == "deref_mut write drop16" and ops(last) == "deref_mut write drop28",
            "trace release")
    require(bit(first, deref(17)) and not bit(last, deref(29)), "trace polarity")
    err = body("host/error.rs", 284, "call_once")
    require(field(err, 4) == "events" and
            ops(err).startswith("deref try_borrow_mut branch maybe_get_debug_info"), "event selection")
    acquired = arm(kinds(err, "Switch")[0], local(3), "Ok")
    require(ops(acquired) == "deref_mut record_err_diagnostics drop7", "event release")
    return dict(level=ops(shared), debug=ops(active), enter=ops(first), leave=ops(last),
                writes=[bit(first, deref(17)), bit(last, deref(29))], events=ops(acquired))


def inputs(bundle):
    diag = json.loads((HERE.parent / "failure/diagnostic-pins.json").read_bytes())["mir"]
    state = json.loads((HERE.parent / "state/pins.json").read_bytes())["mir"]
    d = llbc(bundle / "diagnostics/diag.llbc", diag)["translated"]
    layout = llbc(bundle / "replay/state/state.llbc", state)["translated"]
    projection = extract(d, layout)
    fields, = (t["kind"]["Struct"] for t in filter(None, layout["type_decls"])
               if name(t) == "soroban_env_host::host::HostImpl")
    for idx, why in ((7, "event selection"), (9, "level selection"), (13, "trace selection")):
        old = fields[idx]["name"]
        fields[idx]["name"] = "other"
        try:
            extract(d, layout)
        except ValueError as ex:
            require(str(ex) == why, str(ex))
        else:
            raise ValueError("missed field control")
        finally:
            fields[idx]["name"] = old
    return dict(projection=projection, diagnostic=diag, state=state,
                runner=sha(Path(__file__).read_bytes()))


def check(delivery, out):
    current = inputs(delivery.parent)
    require(json.loads((HERE / "pins.json").read_bytes())["inputs"] == current, "input drift")
    pins = replay(HERE, delivery, out, "DebugGate", b"eventFlag := s.eventFlag + 1",
                  b"eventFlag := s.eventFlag", "DebugGate.guard", imports=IMPORTS, failure="Tactic `rfl` failed")
    report = dict(format="srbl-x3-debuggate-v1", status="conditional_segment", pins=pins,
                  production_import_equivalence="open",
                  assumptions=["Freshly built delivery, escalation, tracecells and shadow modules.",
                               "Shared and exclusive RefCell rules inherited from state and writeback.",
                               "Closed stage, budget and insertion effects on the remaining payload.",
                               "No unwinding or leaking guards. Drop of borrow errors is inert."],
                  negative_controls=["events field", "diagnostic_level field", "disable_tracing field",
                                     "omitted event release"],
                  open=["Host heap representation and payload adapters for staged work and event insertion."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--delivery", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.delivery.resolve(), args.out.resolve()))
