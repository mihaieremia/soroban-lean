"""Checked structural projection for the pinned normal LLBC blocks only."""
from copy import deepcopy


def require(ok, message):
    if not ok:
        raise ValueError(message)


def body(d, index):
    return d["fun_decls"][index]["body"]["Structured"]["body"]


def stmts(b):
    return [s["kind"] for s in b["statements"]]


def calls(b):
    return [k["Call"] for k in stmts(b) if "Call" in k]


def ids(b):
    return [c["call"]["func"]["Regular"]["kind"].get("Fun") for c in calls(b)]


def args(c):
    return c["call"]["args"]


def moved(x):
    return x["Move"]["kind"]["Local"]


def assignment(b, local):
    value, = [k["Assign"][1] for k in stmts(b) if "Assign" in k and
              k["Assign"][0]["kind"] == {"Local": local}]
    return value


def literal(x):
    if x == {"Const": {"Deduplicated": 239}}:
        return 1  # checked definition in the caller
    tag, num = x["Const"]["Value"][1][0]["Integer"]["Unsigned"]
    require(tag == "U64", "size width")
    return int(num)


def success(b, returns):
    sw, = [k["Switch"] for k in stmts(b) if "Switch" in k]
    ok, err = sw["branches"]
    require(sw["data"]["branches"] == [[{"Deduplicated": 232}, 0],
                                      [{"Deduplicated": 233}, 1]], "branch polarity")
    require(ids(err) == [22] and calls(err)[0]["dest"]["kind"] == {"Local": 0}
            and ("Return" in stmts(err) or not returns), "error propagation")
    branch = calls(b)[1 if returns else 2]
    require(sw["data"]["scrutinee"]["Discriminant"]["kind"] == branch["dest"]["kind"]
            and args(branch)[0]["Move"] == calls(b)[0 if returns else 1]["dest"], "branch source")
    return ok


def variant(d, b, local, typ):
    adt, values = assignment(b, local)["Aggregate"]
    decl, i, _ = adt["Adt"]
    require(decl["id"] == typ, "enum type")
    return d["type_decls"][typ]["kind"]["Enum"][i]["name"], list(map(moved, values))


def project(d):
    sw, = [s["Switch"] for s in stmts(body(d, 11)) if "Switch" in s]
    require(list(map(ids, sw["branches"])) == [[24, 21], [20]] and ids(body(d,25)) == [24], "record closure")
    record = body(d, 24)
    require(ids(record) == [28, 21, 29] and not ids(success(record, True)), "charge before push")
    order = [next(iter(k)) for k in stmts(record) if "Call" in k or "Switch" in k]
    require(order == ["Call", "Call", "Switch", "Call"], "guarded insertion")
    count = args(calls(record)[0])[0]
    require(count["Const"]["Value"][0] == 239 and literal(count) == 1, "single event")
    require(variant(d, record, 14, 8) == ("FromSuccessfulCall", []), "event status")
    pair, values = assignment(record, 12)["Aggregate"]
    require(pair["Adt"][0]["builtin"] == "Tuple" and list(map(moved, values)) == [13, 14]
            and moved(assignment(record, 13)["Use"][0]) == 3
            and list(map(moved, args(calls(record)[2]))) == [11, 12], "event tuple")
    require(assignment(record, 3)["Use"][0]["Move"]["kind"]["Projection"][1] == {"Field": [None, 0]}
            and assignment(record, 11)["Ref"]["place"]["kind"]["Projection"][0]["kind"]
            ["Projection"][1] == {"Field": [None, 1]}, "event and vector captures")

    first = body(d, 28)
    second = success(first, False)
    last = success(second, False)
    require([ids(first), ids(second), ids(last)] ==
            [[None, 31, 21], [None, 32, 21], [31]], "short-circuit bulk order")
    require(literal(args(calls(first)[1])[0]) == 1, "container count")
    for block, local, index in [(second, 12, 1), (last, 18, 0)]:
        require(moved(args(calls(block)[index])[0]) == local and
                assignment(block, local)["Use"][0]["Copy"][0]["kind"] == {"Local": 1},
                "item count")
    require(ids(body(d, 45)) == [59, 59], "pair declared size")
    extra = literal(args(calls(body(d, 45))[1])[1])
    event, status, vector = (literal(assignment(body(d, i), 0)["Use"][0]) for i in [46, 47, 58])
    pair_size = min(2**64 - 1, event + status + extra)
    kinds = {}
    for i in (31, 32):
        block = body(d, i)
        require(ids(block) == [None, 39, 41] and
                list(map(moved, args(calls(block)[2]))) == [24, 27, 28] and
                variant(d, block, 28, 16) == ("Some", [29]) and
                calls(block)[1]["dest"]["kind"] == {"Local": 29} and
                moved(args(calls(block)[1])[0]) == 30 and
                assignment(block, 30)["Use"][0]["Copy"][0]["kind"] == {"Local": 1},
                "charge Some(count.saturating_mul(size))")
        kinds[i] = variant(d, block, 27, 49)[0]
    schedule = [(kinds[ids(b)[i]], size) for b, i, size in
                [(first, 1, vector), (second, 1, pair_size), (last, 0, pair_size)]]
    items = ", ".join(f"(.{k}, {n}#u64)" for k, n in schedule)
    return schedule, """import InputCost
namespace EventPush
open Aeneas.Std srbl_host30 stellar_xdr.generated.contract_cost_type
def requests : List (ContractCostType × U64) :=
  [""" + items + """]
def append {α : Type} (xs : List α) (e : α) := xs ++ [e]
end EventPush
#assert_module_standard_axioms
"""


def controls(d):
    for index, slot, replacement in [(24, 2, 28), (28, 1, 32)]:
        altered = deepcopy(d)
        calls(body(altered, index))[slot]["call"]["func"]["Regular"]["kind"]["Fun"] = replacement
        try:
            project(altered)
        except ValueError:
            continue
        raise ValueError("mutated projection accepted")
