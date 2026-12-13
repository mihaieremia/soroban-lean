"""Refine find and its search charge for every 64-bit leading-zero result."""
from metered import Lookup, Adt, MAP, FOUND, ABSENT, UNIT, Returned, require

ROUTES = ("charge_error", "comparison_error", "comparison_miss", "missing", "found")
FIND_BODIES = {332, 377, 35, 278}
ENTRY = 332


class Search(Lookup):
    def block(self, fn, block, env):
        for s in block["statements"]:
            command = s["kind"]
            if isinstance(command, dict) and "Call" in command:
                call = command["Call"]
                if call["call"]["func"]["Regular"]["kind"] == {"Fun": 379}:
                    # Exclusive borrow of the closure's captured err. Pass it
                    # back after the external search, before the next switch.
                    args = tuple(self.value(a, env) for a in call["call"]["args"])
                    require(args == ("slice", Adt(368, None, (Adt(320, 0, ()), "budget", "key"))),
                            "unexpected comparator environment")
                    self.events.append("binary_search")
                    if self.path in ("comparison_error", "comparison_miss"):
                        env[12] = Adt(320, 1, ("comparison error",))
                    env[call["dest"]["kind"]["Local"]] = ABSENT if self.path in ("missing", "comparison_miss") else FOUND
                    continue
            ret = super().block(fn, {"statements": [s]}, env)
            if ret is not None:
                return ret

    def value(self, expr, env):
        if "UnaryOp" in expr:
            op, operand = expr["UnaryOp"]
            if self.value(operand, env) == "length":
                require(op == {"Cast": {"Scalar": {"Integer": {"Unsigned": "U64"}}}},
                        "unexpected length conversion")
                return "length as u64"
        return super().value(expr, env)

    def call(self, fn, args):
        if fn in FIND_BODIES:
            body = self.data["fun_decls"][fn]["body"]["Structured"]["body"]
            ret = self.block(fn, body, dict(enumerate(args, 1)))
            require(isinstance(ret, Returned), "no search return")
            return ret.value
        if fn == 408:
            require(args == ("entries",), "wrong vector length")
            return "length"
        if fn == 328:
            require(args == ("length as u64",), "wrong length")
            return self.clz
        if fn in (109, 256):
            a, b = args
            return max(0, a - b) if fn == 109 else min(2**32 - 1, a + b)
        if fn == 378:
            require(args == ("entries",), "wrong search operand")
            return "slice"
        return super().call(fn, args)

    def evaluate(self, path, clz):
        self.events, self.visited = [], []
        self.path, self.clz = path, clz
        self.charge = None
        result = self.call(ENTRY, (MAP, "key", "budget"))
        cases = {
            Adt(257, 1, ("charge error",)): ".error chargeError",
            Adt(257, 1, ("comparison error",)): ".error comparisonError",
            Adt(257, 0, (ABSENT,)): ".ok none",
            Adt(257, 0, (FOUND,)): ".ok (some index)",
        }
        require(self.events == (["charge"] if path == "charge_error" else ["charge", "binary_search"]),
                "wrong search event order")
        return self.charge, cases[result]


def project_search(doc):
    search = Search(doc)
    rows = {path: [search.evaluate(path, z) for z in range(65)] for path in ROUTES}
    costs = []
    for z in range(65):
        cost, = {values[z][0] for values in rows.values()}
        costs.append(cost)
    outcomes = {}
    for path, values in rows.items():
        outcome, = {v[1] for v in values}
        outcomes[path] = outcome
    require(outcomes["comparison_error"] == outcomes["comparison_miss"], "search failed to retain error")
    text = f"""import MeteredProof
namespace SorobanUniversal.LedgerAccess
open SorobanLean.Host

def searchCharge (z : Fin 65) : Nat := ({costs} : List Nat)[z.val]?.getD 0

def search {{S : Type}} (z : Fin 65) (state : S)
    (pay : Nat → S → Except HostError Unit × S)
    (compare : S → Except HostError (Option Nat) × S) :
    Except HostError (Option Nat) × S :=
  let billed := pay (searchCharge z) state
  match billed.1 with
  | .error chargeError => ({outcomes['charge_error']}, billed.2)
  | .ok () =>
    let binary := compare billed.2
    match binary.1 with
    | .error comparisonError => ({outcomes['comparison_error']}, binary.2)
    | .ok none => ({outcomes['missing']}, binary.2)
    | .ok (some index) => ({outcomes['found']}, binary.2)
end SorobanUniversal.LedgerAccess
"""
    return text, costs
