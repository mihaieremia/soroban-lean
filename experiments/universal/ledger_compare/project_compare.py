"""Path-specialize the concrete footprint comparator in pinned structured LLBC."""
from pathlib import Path
import sys
import itertools

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "ledger_access"))
from project import Adt, Decision, Returned, require
# The shared evaluator imports its own state directory first. Restore access helpers.
sys.path.insert(0, str(HERE.parent / "ledger_access"))

# These declaration IDs refer only to this monomorphized, locked translation.
CLOSURE = 467
CMP = 377
BODIES = {CLOSURE, CMP, 216, 120, 35, 126, 206, 291, 252, 275, 333, 378, 52, 197, 491,
          294, 51, 299, 300, 295, 296, 297, 298, 353, 409, 217, 483, 484, 485}
PAYLOADS = {351: "account", 352: "trustline", 354: "code",
            507: "contract", 508: "key", 509: "durability"}
PRIMITIVES = {119: "alloc::rc::deref", 355: "core::cmp::impls::cmp", 379: "core::option::is_some",
              400: "core::borrow::borrow", 336: "core::option::Option"}
TAGS = ("Account", "Trustline", "Offer", "Data", "ClaimableBalance",
        "LiquidityPool", "ContractData", "ContractCode", "ConfigSetting", "Ttl")
ORD = ("lt", "eq", "gt")
OUTCOMES = (*ORD, "error")
ORDERS = {k: Adt(286, i, ()) for i, k in enumerate(ORD)}
UNSUPPORTED = Adt(7, None, (Adt(23, None, (Adt(3, None, ((7 << 32 | 3 << 8 | 3),)),)),
                            Adt(161, 0, ())))
EMPTY = Adt(320, 0, ())


def ledger(tag, side):
    if tag == 6:
        payload = Adt(58, None, tuple((side, field) for field in ("contract", "key", "durability")))
    else:
        payload = (side, {0: "account", 1: "trustline", 7: "code"}.get(tag, "unsupported"))
    return Adt(15, tag, (payload,))


class Compare(Decision):
    def const(self, expr):
        raw = self.constants[expr["Deduplicated"]] if "Deduplicated" in expr else expr["Value"][1]
        if "Integer" in raw[0] and "Signed" in raw[0]["Integer"]:
            return int(raw[0]["Integer"]["Signed"][1])
        return super().const(expr)

    def block(self, fn, block, env):
        for row in block["statements"]:
            kind = row["kind"]
            if fn == CLOSURE and isinstance(kind, dict) and "Assign" in kind:
                lhs, rhs = kind["Assign"]
                if "Projection" in lhs["kind"]:
                    place, op = lhs["kind"]["Projection"]
                    require(op == "Deref" and self.value(place, env) == EMPTY and self.error == EMPTY,
                            "unexpected error write")
                    self.error = self.value(rhs, env)
                    continue
            ret = super().block(fn, {"statements": [row]}, env)
            if ret is not None:
                return ret

    def call(self, fn, args):
        self.visited.append(fn)
        if fn in BODIES:
            body = self.data["fun_decls"][fn]["body"]["Structured"]["body"]
            ret = self.block(fn, body, dict(enumerate(args, 1)))
            require(isinstance(ret, Returned), "no comparison result")
            return ret.value
        if fn in (119, 400):
            key, = args
            require(key.ty == 15, "not a ledger reference")
            return key
        if fn == 355:
            a, b = args
            return ORDERS["lt" if a < b else "eq" if a == b else "gt"]
        if fn == 379:
            require(args == (self.error,), "unexpected option check")
            return self.error.variant == 1
        if fn == 336:
            require(args == (EMPTY,), "nontrivial captured error drop")
            return None
        if fn in PAYLOADS:
            field = PAYLOADS[fn]
            require(args == ("budget", ("probe", field), ("key", field)), "wrong comparison operand")
            self.events.append(field)
            outcome = self.decisions[field]
            if outcome == "error":
                return Adt(288, 1, (field + " error",))
            return Adt(288, 0, (ORDERS[outcome],))
        raise ValueError(f"unresolved function {fn}")

    def execute(self, a, b, decisions, prior=False):
        self.visited, self.events = [], []
        self.error = Adt(320, 1, ("prior",)) if prior else EMPTY
        self.decisions = decisions
        closure = Adt(371, None, (self.error, "budget", ledger(b, "key")))
        probe = Adt(404, None, (Adt(251, None, (ledger(a, "probe"), "permission")),))
        order = self.call(CLOSURE, (closure, probe))
        require(order in ORDERS.values(), "unexpected closure order")
        if self.error == EMPTY:
            outcome = ORD[order.variant]
        else:
            require(order == ORDERS["eq"] and self.error.variant == 1, "wrong error termination")
            error, = self.error.fields
            outcome = "unsupported" if error == UNSUPPORTED else error
        return dict(a=a, b=b, prior=prior, result=outcome, events=self.events,
                    visited=self.visited, decisions=decisions)


def evaluate(doc):
    program = Compare(doc)
    rows = []
    for a, b in itertools.product(range(len(TAGS)), repeat=2):
        fields = {0: ["account"], 1: ["trustline"], 6: ["contract", "key", "durability"],
                  7: ["code"]}.get(a, []) if a == b else []
        for outputs in itertools.product(OUTCOMES, repeat=len(fields)):
            rows.append(program.execute(a, b, dict(zip(fields, outputs))))
        rows.append(program.execute(a, b, {}, prior=True))
    return rows
