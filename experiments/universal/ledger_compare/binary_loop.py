"""Recover symbolic branches of binary_search_by_pre_rust_182 from LLBC."""
from project_compare import Adt, Compare, CLOSURE, ORD, ORDERS, Returned, require

BINARY = 399
MID = "(left + (size / 2))"
NEXT = f"({MID} + 1)"


class Loop(Compare):
    def value(self, expr, env):
        if "BinaryOp" in expr:
            op, x, y = expr["BinaryOp"]
            a, b = self.value(x, env), self.value(y, env)
            if op == "Lt":
                require((a, b) == ("left", "right"), "wrong loop guard")
                return self.order is not None
            if op == "Eq":
                require((a, b) == (2, 0), "unexpected zero check")
                return a == b
            if op == {"Div": "UB"}:
                require((a, b) == ("size", 2), "wrong midpoint divisor")
                return f"({a} / {b})"
        return super().value(expr, env)

    def call(self, fn, args):
        if fn in (498, 499, 500):
            require(not args, "unexpected promoted operands")
            body = self.data["fun_decls"][fn]["body"]["Structured"]["body"]
            return self.block(fn, body, {}).value
        if fn == 469:
            require(args == ("slice",), "wrong length")
            return "length"
        if fn in (323, 241):
            a, b = args
            op = "+" if fn == 323 else "-"
            # The Lean arithmetic theorem discharges these nonoverflow obligations.
            self.arithmetic.append([op, a, b])
            return Adt(0, None, (f"({a} {op} {b})", False))
        if fn == 346:
            require(args == ("slice", MID), "wrong probe index")
            return "at midpoint"
        if fn == 470:
            require(args == ("at midpoint",), "wrong unwrap")
            return "probe"
        if fn == CLOSURE:
            require(args == ("callback", Adt(404, None, ("probe",))), "wrong callback operands")
            self.probes += 1
            return ORDERS[self.order]
        if fn == 339:
            a, b = args
            require(a in ORDERS.values() and b in ORDERS.values(), "non-ordering equality")
            return a == b
        raise ValueError(f"unexpected search call {fn}")

    def block(self, fn, block, env):
        for row in block["statements"]:
            kind = row["kind"]
            if isinstance(kind, dict) and "Loop" in kind:
                require((env[3], env[5], env[6]) == ("length", 0, "length"), "incorrect search start")
                env.update({3: "size", 5: "left", 6: "right"})
                value = self.block(fn, kind["Loop"], env)
                if value == "break":
                    continue
                return value
            if kind == {"Continue": 0}:
                return Returned(("next", env[5], env[6], env[3]))
            if kind == {"Break": 0}:
                return "break"
            ret = super().block(fn, {"statements": [row]}, env)
            if ret is not None:
                return ret

    def execute_branch(self, order):
        self.arithmetic, self.probes, self.order = [], 0, order
        body = self.data["fun_decls"][BINARY]["body"]["Structured"]["body"]
        value = self.block(BINARY, body, {1: "slice", 2: "callback"}).value
        require(self.probes == int(order is not None), "wrong number of comparisons")
        if isinstance(value, Adt):
            require(value.ty == 255 and value.variant in (0, 1), "unexpected loop result")
            result = ("found", "missing")[value.variant] + " " + value.fields[0]
        else:
            result = " ".join(value)
        return dict(order=order, arithmetic=self.arithmetic, result=result)


def branches(doc):
    program = Loop(doc)
    rows = [program.execute_branch(order) for order in (None, *ORD)]
    expected = [[], [["+", "left", "(size / 2)"], ["+", MID, 1], ["-", "right", NEXT]],
                [["+", "left", "(size / 2)"]],
                [["+", "left", "(size / 2)"], ["-", MID, "left"]]]
    require([r["arithmetic"] for r in rows] == expected, "different arithmetic obligations")
    return rows
