"""Follow the budget Rc allocation, counter and value places through structured LLBC."""
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("ledger_execution", HERE.parent / "state/lower.py")
executor = module_from_spec(spec)
spec.loader.exec_module(executor)
Adt, Test, require = executor.Adt, executor.Test, executor.require

# The checker pins the actual LLBC bodies, spans and method names for these IDs.
EXECUTED = {11, 12, 21, 22, 23, 24, 25, 28, 32, 33, 35, 36, 38, 47, 48, 49, 72, 86, 87}
EXTERNAL = {26, 44, 50, 51, 53, 67, 68, 69, 71}


@dataclass(frozen=True)
class Place:
    """Path inside the same live allocation. Projection never copies cell contents."""
    path: tuple = ()

    def field(self, variant, slot):
        require(variant is None, "enum projection on a shared place")
        return Place((*self.path, slot))


COUNTER = Place((2, 0))
VALUE = Place((2, 1))


class PathRun(executor.Path):
    def __init__(self, doc, free, bulk):
        super().__init__(doc, readable=0 if free else 1, present=False)
        self.free, self.bulk = free, bulk
        self.place = "before"
        self.flag = Test("flag = 0")

    def const(self, value):
        raw = self.constants[value["Deduplicated"]] if "Deduplicated" in value else value["Value"][1]
        item, _ = raw
        if "Unsigned" in item.get("Integer", {}):
            require(item["Integer"]["Unsigned"] == ["U64", "1"], "single iteration")
            return "1#u64"
        return super().const(value)

    def value(self, expr, env):
        if "Ref" in expr and expr["Ref"]["kind"] == "TwoPhaseMut":
            require(self.flag == "(0 - 1)", "two-phase borrow without RefMut")
            return self.value(expr["Ref"]["place"], env)
        if "BinaryOp" in expr:
            op, x, y = expr["BinaryOp"]
            a, b = self.value(x, env), self.value(y, env)
            if op == {"Sub": "Panic"} and a == 0 and b == 1 and self.free:
                return "(0 - 1)"
            if op == {"Add": "Panic"} and a == "(0 - 1)" and b == 1 and self.free:
                return "((0 - 1) + 1)"
            raise ValueError(f"unhandled arithmetic {op} {a} {b}")
        return super().value(expr, env)

    def block(self, fn, block, env):
        for row in block["statements"]:
            stmt = row["kind"]
            if "Drop" in stmt and "Trait" in stmt["Drop"]["fn_ptr"]["kind"]:
                require(fn == 33 and self.value(stmt["Drop"]["place"], env) == Adt(32, None, ()),
                        "only the zero-capture map_err closure may drop trivially")
                continue
            if fn == 49 and "Switch" in stmt:
                data = stmt["Switch"]["data"]
                require(len(data["branches"]) == 1 and self.const(data["branches"][0][0]) == 0
                        and data["fallback"] is not None, "borrow test is not a zero switch")
            ret = super().block(fn, {"statements": [row]}, env)
            if ret is not None:
                return ret
        return None

    def trait(self, fn, args):
        if fn == 33:
            return self.call(48, args)
        if fn == 25:
            return self.call(36, args)
        raise ValueError(f"unexpected trait {fn}")

    def call(self, fn, args):
        self.visited.append(fn)
        if fn in EXECUTED:
            block = self.data["fun_decls"][fn]["body"]["Structured"]["body"]
            ret = self.block(fn, block, dict(enumerate(args, 1)))
            require(isinstance(ret, executor.Returned), f"missing return in {fn}")
            return ret.value
        if fn in (50, 51, 53, 67):
            require(len(args) == 1 and isinstance(args[0], Place), f"bad pointer {fn} {args}")
            return args[0]
        if fn == 69:
            require(args == (COUNTER,), "Cell::get address")
            return self.flag
        if fn == 71:
            require(args[0] == COUNTER, "Cell::replace address")
            old, self.flag = self.flag, args[1]
            self.events.append(("flag", self.flag))
            return old
        if fn == 68:
            require([x.ty for x in args] == [36, 37], "error enum types")
            names = [self.data["type_decls"][x.ty]["kind"]["Enum"][x.variant]["name"] for x in args]
            require(names == ["Context", "InternalError"], "conflicting borrow error")
            return "error"
        if fn == 44:
            require(args == ("error",), "error conversion")
            return "error"
        if fn == 26:
            ptr, ty, count, input_arg = args
            require(ptr == VALUE and self.flag == "(0 - 1)" and self.place == "before",
                    "mutable receiver is not the borrowed budget value")
            require(ty == "ty" and input_arg == "input", "unexpected cost arguments")
            self.place = "after"
            self.events.append(("charge", count, self.flag))
            return "reply"
        raise ValueError(f"unknown call {fn} {args}")

    def execute(self):
        rc = Adt(6, None, (Place(), "phantom", "alloc"))
        obj = Adt(1, None, (rc,))
        args = (obj, "ty", "n", "input") if self.bulk else (obj, "ty", "input")
        result = self.call(12 if self.bulk else 11, args)
        return result


def layout(data):
    for ty, fields in ((1, ["_0"]), (6, ["ptr", "phantom", "alloc"]),
                       (18, ["strong", "weak", "value"]), (7, ["borrow", "value"]),
                       (14, ["value", "borrow", "marker"]), (25, ["borrow"])):
        actual = data["type_decls"][ty]["kind"]["Struct"]
        require([f["name"] for f in actual] == fields, f"place layout changed: {ty}")


def lower(doc):
    layout(doc["translated"])
    visits = {}
    definitions = []
    for bulk in (True, False):
        name = "bulk" if bulk else "single"
        acquire, reject = [PathRun(doc, free, bulk) for free in (True, False)]
        require(acquire.execute() == "reply", "inner result not returned")
        conflict = Adt(12, 1, (Adt(13, None, ("error", Adt(11, 0, ()))),))
        require(reject.execute() == conflict and not reject.events and reject.place == "before",
                "borrow failure is not effect-free")
        require(acquire.condition == reject.condition == "flag = 0", "incorrect signed test")
        lock, write, release = acquire.events
        require(lock[0] == release[0] == "flag" and write[0] == "charge" and
                lock[1] == write[2] and acquire.flag == release[1] and acquire.place == "after",
                "bad mutable guard lifetime")
        require(write[1] == ("n" if bulk else "1#u64"), "iterations changed")
        visits[name] = dict(acquired=acquire.visited, conflict=reject.visited)
        count = " (n : U64)" if bulk else ""
        definitions.append(f"""
def {name} (heap : Heap) (p : Nat) (ty : ContractCostType){count} :
    Result (Status × Heap) :=
  let flag := (heap p).flag
  if {acquire.condition} then do
    let locked := setFlag heap p {lock[1]}
    let (reply, updated) ← (locked p).value.charge ty {write[1]} none
    let written := setValue locked p updated
    Result.ok (reply, setFlag written p {release[1]})
  else Result.ok (.Err ProductionFlow.conflict, heap)
""")
    visited = {n for paths in visits.values() for ids in paths.values() for n in ids}
    require(visited == EXECUTED | EXTERNAL, "unused dependency")
    return """import LiveHeap
namespace BudgetWriteback
open Aeneas Aeneas.Std srbl_host30 ProductionMeter
open stellar_xdr.generated.contract_cost_type
""" + "".join(definitions) + """
end BudgetWriteback
#assert_module_standard_axioms
""", visits
