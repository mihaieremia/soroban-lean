"""Refine the five fixed payload callbacks through their concrete MemCmp requests."""
from project_compare import Adt, Compare, ORDERS, OUTCOMES, PAYLOADS, Returned, require

# Wrapper, comparison, layout, size_of, declared-size initializer, derived Ord::cmp.
FIXED = [(351, 407, 52, 473, 501, 476), (352, 408, 53, 480, 504, 482),
         (354, 410, 59, 486, 510, 488), (507, 519, 89, 524, 534, 526),
         (509, 522, 20, 529, 563, 531)]
TAGS = [0, 1, 7, 6, 6]


class Fixed(Compare):
    def __init__(self, doc):
        super().__init__(doc)
        sizes = {}
        for ty in self.data["type_decls"]:
            if ty is None:
                continue
            for layout in ty["layout"]:
                if layout["key"] != "x86_64-unknown-linux-gnu":
                    continue
                chosen = layout["value"]["size"]["chosen"]
                if "Value" in chosen and "Constant" in chosen["Value"][1]:
                    ident, expr = chosen["Value"]
                    sizes[ident] = expr["Constant"]
        self.layout = {}
        for _, _, kind, size, _, _ in FIXED:
            chosen = self.data["type_decls"][kind]["layout"][0]["value"]["size"]["chosen"]
            ident = chosen["Value"][0] if "Value" in chosen else chosen["Deduplicated"]
            self.layout[size] = self.const(sizes[ident])

    def value(self, expr, env):
        if "BinaryOp" in expr and expr["BinaryOp"][0] == "Le":
            _, a, b = expr["BinaryOp"]
            size, limit = self.value(a, env), self.value(b, env)
            require(size <= limit, "native layout exceeds declared size")
            self.bounds.append([size, limit])
            return True
        return super().value(expr, env)

    def call(self, fn, args):
        if fn in self.layout:
            require(not args, "unexpected size_of arguments")
            return self.layout[fn]
        if fn == 281:
            budget, cost, param = args
            require(budget == "budget" and cost == Adt(322, 3, ()) and
                    self.data["type_decls"][322]["kind"]["Enum"][3]["name"] == "MemCmp",
                    "wrong comparison charge")
            size, = param.fields
            require(param == Adt(323, 1, (size,)), "missing byte count")
            field = self.events[-1]
            self.trace.append([field, "charge", size])
            if self.decisions[field] == "error":
                return Adt(46, 1, (field + " error",))
            return Adt(46, 0, (Adt(0, None, ()),))
        for wrapper, compare, _, _, init, order in FIXED:
            field = PAYLOADS[wrapper]
            if fn == order:
                require(args == (("probe", field), ("key", field)), "wrong Ord arguments")
                self.trace.append([field, "cmp"])
                return ORDERS[self.decisions[field]]
            if fn in (wrapper, compare, init):
                if fn == wrapper:
                    self.events.append(field)
                self.visited.append(fn)
                body = self.data["fun_decls"][fn]["body"]["Structured"]["body"]
                result = self.block(fn, body, dict(enumerate(args, 1)))
                require(isinstance(result, Returned), "no fixed result")
                return result.value
        return super().call(fn, args)

    def fixed(self, tag, field, outcome):
        self.trace, self.bounds = [], []
        outcomes = {"contract": "eq", "key": "eq", "durability": "eq", field: outcome}
        row = self.execute(tag, tag, outcomes)
        require(row["result"] == (field + " error" if outcome == "error" else outcome),
                "incorrect fixed comparison result")
        trace = [step for step in self.trace if step[0] == field]
        require([step[1] for step in trace] == (["charge"] if outcome == "error" else ["charge", "cmp"]),
                "wrong comparison sequence")
        size, declared = self.bounds[1 if field == "durability" else 0]
        require(declared == trace[0][2], "wrong byte count")
        return dict(field=field, outcome=outcome, size=size, declared=declared, operations=trace)


def generate_fixed(doc):
    program = Fixed(doc)
    rows = []
    code = """import CompareProof
namespace SorobanUniversal.LedgerAccess.Compare
open SorobanLean.Host

def memCmp : Part → Option Nat
  | .key => none
"""
    for tag, (wrapper, *_) in zip(TAGS, FIXED, strict=True):
        field = PAYLOADS[wrapper]
        cases = [program.fixed(tag, field, outcome) for outcome in OUTCOMES]
        rows.extend(cases)
        amount, = {r["declared"] for r in cases}
        code += f"  | .{field} => some {amount}\n"
    code += """
def billedField {S : Type} (pay : Nat → S → Except HostError Unit × S)
    (ord : Part → Ordering) (compareVal : S → StateResult S) : FieldCmp S :=
  fun p s =>
    match memCmp p with
    | none => compareVal s
    | some bytes =>
      let result := pay bytes s
      match result.1 with
      | .error e => (.error e, result.2)
      | .ok () => (.ok (ord p), result.2)
end SorobanUniversal.LedgerAccess.Compare
"""
    return code, rows
