"""Compile a closed JSON expression language to a source theorem signature.

User names are lookup keys only. Numeric observations are lifted to mathematical
integers before arithmetic. A predicate can observe only explicit inputs and
outputs of the extracted function, never an implicit ledger or event trace.
"""
from dataclasses import dataclass
import operator
import re

from .execution import CheckError, require


_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_SHIM = "soroban_sdk_aeneas_shim."
_COLLECTIONS = {
    "bytes": ("Bytes", "u8"),
    "vec": ("Vec Std.U32", "u32"),
    "map": ("Map Std.U32 Std.U32", "entry"),
}
_COMPARE = {"eq": "=", "ne": "≠", "le": "≤", "lt": "<", "ge": "≥", "gt": ">"}
_REVERSE = {"lt": "gt", "le": "ge", "gt": "lt", "ge": "le"}
_ARITH = {"add": "+", "sub": "-", "mul": "*", "div": "/", "mod": "%"}
_FAILURES = ("panic", "integerOverflow", "divisionByZero", "assertionFailure",
             "arrayOutOfBounds", "maximumSizeExceeded")


def _name(value):
    require(isinstance(value, str) and _NAME.fullmatch(value), "invalid typed rule identifier")
    return value


def _type(ty):
    if ty == {"vec": {"element_type": "u32"}}:
        return "vec"
    if ty == {"map": {"key_type": "u32", "value_type": "u32"}}:
        return "map"
    if ty == {"option": {"value_type": "u32"}}:
        return "option"
    require(isinstance(ty, str) and re.fullmatch(r"[ui](32|64|128)|bool|bytes", ty),
            "unsupported typed rule ABI type")
    return ty


def _lean_type(ty):
    if ty in _COLLECTIONS:
        return _SHIM + _COLLECTIONS[ty][0]
    if ty == "option":
        return "Option Std.U32"
    return "Bool" if ty == "bool" else "Std." + ty.upper()


@dataclass(frozen=True)
class _Term:
    sort: str
    text: str

    def expect(self, sort):
        require(self.sort == sort, f"expected {sort}, found {self.sort}")
        return self.text


def _observe(ty, text):
    if ty in _COLLECTIONS or ty in ("entry", "option"):
        return _Term(ty, text)
    if ty == "bool":
        return _Term("prop", f"({text} = true)")
    return _Term("int", f"({text}.val : Int)")


class _Compiler:
    def __init__(self, args, outputs):
        self.args = {name: _observe(ty, f"a{i}") for i, (name, ty) in enumerate(args.items())}
        self.results = [_observe(ty, "r" if len(outputs) == 1 else f"r.{i + 1}")
                        for i, ty in enumerate(outputs)]
        self.limits = {}
        self.excluded = {}
        for name, ty in args.items():
            if re.fullmatch(r"[ui]\d+", ty):
                size = 1 << (int(ty[1:]) - (ty[0] == "i"))
                self.limits[self.args[name].text] = (0 if ty[0] == "u" else -size, size - 1)
        self.variables = {}
        self.used = set()
        self.nodes = 0
        self.post = False
        self.result_used = False

    def guard(self, op, left, n):
        """Intersect simple conjunctive bounds. More complex domains need separate review."""
        if left not in self.limits or type(n) is not int:
            return
        lo, hi = self.limits[left]
        if op in ("eq", "ge", "gt"):
            lo = max(lo, n + (op == "gt"))
        if op in ("eq", "le", "lt"):
            hi = min(hi, n - (op == "lt"))
        excluded = self.excluded.setdefault(left, set())
        if op == "ne":
            excluded.add(n)
        require(hi - lo + 1 > sum(lo <= x <= hi for x in excluded), "empty typed rule domain")
        self.limits[left] = lo, hi

    def expr(self, node, path, depth=0, guard=False, expected=None):
        """Locate the original failing JSON expression without changing its diagnostic."""
        try:
            term = self._expr(node, path, depth, guard)
            if expected:
                term.expect(expected)
            return term
        except CheckError as error:
            if not hasattr(error, "typed_path"):
                error.typed_path = path
            raise

    def _expr(self, node, path, depth, guard):
        self.nodes += 1
        require(depth <= 32 and self.nodes <= 512, "typed rule exceeds expression limits")
        if type(node) is int:
            require(node.bit_length() <= 256, "integer literal exceeds 256 bits")
            return _Term("int", f"({node} : Int)")
        if type(node) is bool:
            require(not guard or node, "empty typed rule domain")
            return _Term("prop", str(node))
        require(isinstance(node, dict) and len(node) == 1, "expected one typed expression operator")
        op, value = next(iter(node.items()))
        require(isinstance(op, str), "expected operator name")

        def child(item, index=None, conjunct=False, expected=None):
            location = path + (op,) + (() if index is None else (index,))
            return self.expr(item, location, depth + 1, guard and conjunct, expected)

        if op in ("arg", "old"):
            require(_name(value) in self.args, "unknown ABI argument")
            return self.args[value]
        if op in ("result", "new"):
            require(self.post, "precondition references a result")
            if op == "result":
                require(value is True and len(self.results) == 1, "expected a single result")
                value = 0
            require(type(value) is int and 0 <= value < len(self.results), "invalid result index")
            self.result_used = True
            return self.results[value]
        if op == "var":
            require(_name(value) in self.variables, "unknown quantifier variable")
            self.used.add(value)
            return self.variables[value]
        if op in ("forall", "exists"):
            require(isinstance(value, dict) and value.keys() == {"in", "as", "where"},
                    "expected in, as and where")
            seq = child(value["in"], "in")
            require(seq.sort in _COLLECTIONS, "expected a collection")
            name = _name(value["as"])
            require(name not in self.variables and name not in self.args, "variable shadows a name")
            symbol = f"q{len(self.variables)}"
            self.variables[name] = _observe(_COLLECTIONS[seq.sort][1], symbol)
            predicate = child(value["where"], "where", expected="prop").text
            require(name in self.used, "unused quantifier variable")
            self.used.remove(name)
            del self.variables[name]
            quant = "∀" if op == "forall" else "∃"
            return _Term("prop", f"({quant} {symbol} ∈ {seq.text}, {predicate})")
        if op in ("key", "value"):
            entry = child(value, expected="entry").text
            return _observe("u32", entry + (".1" if op == "key" else ".2"))
        if op == "len":
            seq = child(value)
            require(seq.sort in _COLLECTIONS, "expected a collection")
            return _Term("int", f"({seq.text}.length : Int)")
        if op == "is_some":
            return _Term("prop", f"({child(value, expected='option').text}.isSome = true)")
        if op in ("first", "last"):
            seq = child(value, expected="vec").text
            return _Term("option", seq + (".head?" if op == "first" else ".getLast?"))
        if op == "not":
            return _Term("prop", f"(¬ {child(value, expected='prop').text})")
        if op in ("and", "or"):
            require(isinstance(value, list) and 2 <= len(value) <= 512, "expected at least two predicates")
            sep = " ∧ " if op == "and" else " ∨ "
            terms = (child(v, i, op == "and", "prop").text for i, v in enumerate(value))
            return _Term("prop", "(" + sep.join(terms) + ")")
        require(op in _COMPARE or op in _ARITH or op in ("at", "implies", "min", "max"),
                "unsupported typed expression")
        require(isinstance(value, list) and len(value) == 2, "expected two operands")

        def operands(left, right):
            return child(value[0], 0, expected=left).text, child(value[1], 1, expected=right).text

        if op == "at":
            seq, index = operands("vec", "int")
            return _Term("option", f"(if {index} < 0 then none else {seq}[{index}.toNat]?)")
        if op == "implies":
            premise, conclusion = operands("prop", "prop")
            return _Term("prop", f"({premise} → {conclusion})")
        if op in _COMPARE:
            a, b = child(value[0], 0), child(value[1], 1)
            if a.sort != b.sort or (a.sort != "int" and op not in ("eq", "ne")):
                error = CheckError("incompatible comparison operands")
                error.operand_sorts = (a.sort, b.sort)
                raise error
            require(a != b, "identical comparison operands")
            if guard:
                if all(type(v) in (int, bool) for v in value):
                    require(getattr(operator, op)(*value), "empty typed rule domain")
                self.guard(op, a.text, value[1])
                self.guard(_REVERSE.get(op, op), b.text, value[0])
            return _Term("prop", f"({a.text} {_COMPARE[op]} {b.text})")
        x, y = operands("int", "int")
        if op in ("min", "max"):
            return _Term("int", f"({op} {x} {y})")
        if op in ("div", "mod"):
            # Only completed preconditions may justify a variable divisor.
            # Guards inside disjunctions and implications do not narrow limits.
            low = self.limits.get(y, (-1, 0))[0]
            positive = low > 0 or (low == 0 and 0 in self.excluded.get(y, ()))
            require((type(value[1]) is int and value[1] > 0) or (self.post and positive),
                    "expected a positive literal or guarded positive argument divisor")
        return _Term("int", f"({x} {_ARITH[op]} {y})")


def compile_parts(rule: dict, abi: dict) -> dict:
    """Expose the exact guards and postcondition for checked artifact transfer."""
    require(isinstance(rule, dict) and rule.keys() - {"requires"} in ({"ensures"}, {"fails"}),
            "expected one of ensures or fails and optional requires")
    require(isinstance(abi, dict) and isinstance(abi.get("inputs"), list)
            and isinstance(abi.get("outputs"), list) and len(abi["outputs"]) == 1,
            "expected inputs and a single ABI output")
    args = {}
    for arg in abi["inputs"]:
        require(isinstance(arg, dict), "invalid ABI input")
        name = _name(arg.get("name"))
        require(name not in args, "duplicate ABI argument")
        args[name] = _type(arg.get("type"))
    output, = abi["outputs"]
    if isinstance(output, dict) and output.keys() == {"tuple"}:
        pair = output["tuple"]
        require(isinstance(pair, dict) and pair.keys() == {"value_types"}
                and isinstance(pair["value_types"], list) and len(pair["value_types"]) == 2,
                "expected a result pair")
        outputs = list(map(_type, pair["value_types"]))
    else:
        outputs = [_type(output)]
    compiler = _Compiler(args, outputs)
    env = _SHIM + "Env" if any(ty in _COLLECTIONS for ty in (*args.values(), *outputs)) else "soroban_sdk.env.Env"
    binders = [f"(env : {env})"] + [f"(a{i} : {_lean_type(ty)})" for i, ty in enumerate(args.values())]
    call = " ".join(["{root}", "env"] + [f"a{i}" for i in range(len(args))])
    requires = rule.get("requires", [])
    require(isinstance(requires, list), "expected a list of preconditions")
    conditions = [compiler.expr(item, ("requires", i), guard=True, expected="prop").text
                  for i, item in enumerate(requires)]
    if "fails" in rule:
        require(rule["fails"] in _FAILURES, "unsupported Aeneas failure")
        conclusion = f"{call} = Result.fail .{rule['fails']}"
    else:
        ensures = rule["ensures"]
        require(isinstance(ensures, list) and ensures, "expected nonempty postconditions")
        compiler.post = True
        post = " ∧ ".join(compiler.expr(item, ("ensures", i), expected="prop").text
                            for i, item in enumerate(ensures))
        require(compiler.result_used, "postcondition ignores the returned value")
        conclusion = f"{call} ⦃ r => {post} ⦄"
    body = " → ".join([*conditions, conclusion])
    return dict(proposition=f"∀ {' '.join(binders)}, {body}", conditions=conditions,
                failure=rule.get("fails"), postcondition=post if "ensures" in rule else None)


def compile_rule(rule: dict, abi: dict) -> dict:
    """Return a proposition for automatic.propose or raise CheckError."""
    return {"proposition": compile_parts(rule, abi)["proposition"]}
