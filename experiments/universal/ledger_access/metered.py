"""Re-specialize the concrete footprint MeteredOrdMap::get and charge_access."""
from project import ACCESS, UNIT, Adt, Decision, Returned, require

GET = 285
MAP = Adt(149, None, ("entries",))
FOUND = Adt(255, 0, ("index",))
ABSENT = Adt(255, 1, ("insertion",))
BOUNDARIES = {
    332: "soroban_env_host::host::metered_map::find",
    281: "soroban_env_host::budget::charge",
    290: "soroban_env_host::budget::as_budget",
    335: "alloc::vec::deref",
    336: "core::slice::get",
    280: "core::num::saturating_mul",
    412: "core::num::saturating_add",
}
ENTRY = 200
BODIES = {ENTRY, 286, 82, GET, 187, 334, 35, 333, 51, 409, 420, 421, 424,
          126, 206, 291, 252, 275, 326, 361, 52, 197, 411}
CASES = ("search_error", "missing", "charge_error", "out_of_bounds", "read", "write")


class Lookup(Decision):
    def call(self, fn, args):
        self.visited.append(fn)
        if fn in BODIES:
            body = self.data["fun_decls"][fn]["body"]["Structured"]["body"]
            ret = self.block(fn, body, dict(enumerate(args, 1)))
            require(isinstance(ret, Returned), f"missing result at {fn}")
            return ret.value
        if fn == 332:
            require(args == (MAP, "key", "budget"), "wrong search arguments")
            self.events.append("find")
            if self.path == "search_error":
                return Adt(257, 1, ("search error",))
            return Adt(257, 0, (ABSENT if self.path == "missing" else FOUND,))
        if fn == 290:
            require(args == ("budget",), "wrong budget")
            return "budget"
        if fn in (280, 412):
            x, y = args
            require(0 <= x < 2**64 and 0 <= y < 2**64, "out-of-range input")
            return min(2**64 - 1, x * y if fn == 280 else x + y)
        if fn == 281:
            budget, cost, param = args
            require(budget == "budget" and cost == Adt(322, 2, ()) and
                    self.data["type_decls"][322]["kind"]["Enum"][2]["name"] == "MemCpy",
                    "wrong access cost")
            size, = param.fields
            require(param == Adt(323, 1, (size,)), "missing byte count")
            self.events.append("charge")
            self.charge = size
            if self.path == "charge_error":
                return Adt(46, 1, ("charge error",))
            return Adt(46, 0, (UNIT,))
        if fn == 335:
            require(args == ("entries",), "wrong storage vector")
            return "slice"
        if fn == 336:
            require(args == ("slice", "index"), "wrong read position")
            self.events.append("slice")
            if self.path == "out_of_bounds":
                return Adt(345, 0, ())
            pair = Adt(251, None, ("stored key", ACCESS[int(self.path == "write")]))
            return Adt(345, 1, (pair,))
        raise ValueError(f"unresolved call {fn}")

    def execute(self, path):
        self.path = path
        self.visited, self.events, self.charge = [], [], None
        result = self.call(GET, (MAP, "key", "budget"))
        get_calls = self.visited
        get_events = self.events
        charge = self.charge
        decisions = []
        # Re-run the enclosing Rust method with the lookup body inlined for
        # both concrete requests. Check there is exactly one metered lookup
        # and the access guard itself performs no other metered operations.
        for request in ACCESS:
            self.visited, self.events, self.charge = [], [], None
            raw = self.call(ENTRY, (Adt(62, None, (MAP,)), "key", request, "budget"))
            require(self.visited.count(GET) == 1 and self.events == get_events and self.charge == charge,
                    "lookup trace differs in caller")
            if result.variant == 1:
                require(raw == Adt(46, 1, result.fields), "caller changed lookup error")
                outcome = "propagated_error"
            elif raw == Adt(46, 0, (UNIT,)):
                outcome = "allowed"
            else:
                denial = 5 << 32 | 3 << 8 | 3
                payload = Adt(7, None, (Adt(23, None, (Adt(3, None, (denial,)),)), Adt(161, 0, ())))
                require(raw == Adt(46, 1, (payload,)), "unexpected access error")
                outcome = "denied"
            decisions.append(dict(request=request.variant, outcome=outcome, calls=self.visited))
        word = 7 << 32 | 4 << 8 | 3
        error = Adt(7, None, (Adt(23, None, (Adt(3, None, (word,)),)), Adt(161, 0, ())))
        results = {
            Adt(328, 1, ("search error",)): ".error searchError",
            Adt(328, 1, ("charge error",)): ".error chargeError",
            Adt(328, 1, (error,)): ".error internalError",
            Adt(328, 0, (Adt(326, 0, ()),)): ".ok none",
            Adt(328, 0, (Adt(326, 1, (ACCESS[0],)),)): ".ok (some .read)",
            Adt(328, 0, (Adt(326, 1, (ACCESS[1],)),)): ".ok (some .write)",
        }
        require(result in results, f"unexpected map outcome {result}")
        return dict(case=path, events=get_events, charge=charge, result=results[result],
                    calls=get_calls, decisions=decisions)


def project(doc):
    program = Lookup(doc)
    paths = {p: program.execute(p) for p in CASES}
    require(set().union(*(d["calls"] for p in paths.values() for d in p["decisions"])) == BODIES | set(BOUNDARIES),
            "missing lookup body")
    for fn in BODIES | set(BOUNDARIES):
        decl = doc["translated"]["fun_decls"][fn]
        name = "::".join(part["Ident"][0] for part in decl["item_meta"]["name"] if "Ident" in part)
        require(not decl["item_meta"]["is_local"] and decl["def_id"] == fn, "wrong origin")
        if fn in BOUNDARIES:
            require(name == BOUNDARIES[fn], "changed lookup boundary")
        else:
            require("Structured" in decl["body"], f"opaque body {fn}")
    for path, row in paths.items():
        expected = {"missing": ["denied", "denied"], "read": ["allowed", "denied"],
                    "write": ["allowed", "allowed"]}.get(path, ["propagated_error"] * 2)
        require([d["outcome"] for d in row["decisions"]] == expected, "caller and access model disagree")
        events = ["find"]
        if path not in ("search_error", "missing"):
            events.append("charge")
            if path != "charge_error":
                events.append("slice")
        require(events == row["events"], f"changed event order on {path}")
    charge, = {p["charge"] for p in paths.values() if p["charge"] is not None}
    result = {k: v["result"] for k, v in paths.items()}
    text = f"""import AccessProof

namespace SorobanUniversal.LedgerAccess
open SorobanLean.Host

def lookup {{S : Type}} (search : Except HostError (Option Nat) × S)
    (pay : Nat → S → Except HostError Unit × S) (slot : Nat → Option Access) :
    Except HostError (Option Access) × S :=
  match search.1 with
  | .error searchError => ({result['search_error']}, search.2)
  | .ok none => ({result['missing']}, search.2)
  | .ok (some index) =>
    let charged := pay {charge} search.2
    match charged.1 with
    | .error chargeError => ({result['charge_error']}, charged.2)
    | .ok () =>
      let internalError := HostError.hostError 4 7
      match slot index with
      | none => ({result['out_of_bounds']}, charged.2)
      | some .read => ({result['read']}, charged.2)
      | some .write => ({result['write']}, charged.2)
end SorobanUniversal.LedgerAccess
"""
    return text, list(paths.values())
