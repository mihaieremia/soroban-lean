"""Specialize the pinned structured LLBC borrow path to an immutable getter.

Enumerate the two possible outcomes of BorrowRef::new's signed comparison
and both ledger discriminants. Execute the helper bodies, including drops,
on symbolic fields. No sampling of the counter or the ledger payload.
"""
from dataclasses import dataclass
import json


def require(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Adt:
    ty: int
    variant: int | None
    fields: tuple

    def field(self, variant, slot):
        require(variant == self.variant, "wrong variant projection")
        return self.fields[slot]


@dataclass(frozen=True)
class Test:
    condition: str


@dataclass(frozen=True)
class Returned:
    value: object


def literals(node, table):
    """Charon interns constants and types in a shared table."""
    if isinstance(node, dict):
        val = node.get("Value")
        if isinstance(val, list) and len(val) == 2 and isinstance(val[0], int) and isinstance(val[1], list):
            table[val[0]] = val[1]
        for x in node.values():
            literals(x, table)
    elif isinstance(node, list):
        for x in node:
            literals(x, table)


# The named methods are checked again by source and line in the runner.
CALLS = {21, 23, 24, 26, 27, 30, 33, 34, 35, 37, 42, 43, 44, 46, 47, 50, 51, 56, 65}


class Path:
    def __init__(self, doc, readable, present):
        self.data = doc["translated"]
        self.constants = {}
        literals(doc, self.constants)
        self.flag = "flag"
        self.readable = readable
        self.ledger = Adt(5, int(present), ("li",) if present else ())
        self.condition = None
        self.events = []
        self.visited = []

    def const(self, value):
        raw = self.constants[value["Deduplicated"]] if "Deduplicated" in value else value["Value"][1]
        item, _ = raw
        if "Bool" in item:
            return item["Bool"]
        if "Integer" in item:
            ty, num = item["Integer"]["Signed"]
            require(ty == "Isize", "expected isize")
            return int(num)
        if "Discriminant" in item:
            ty, variant = item["Discriminant"]
            return (ty["id"], variant)
        if "Str" in item:
            return item["Str"]
        if "Call" in item:
            func, args = item["Call"]
            require(not args, "unexpected promoted arguments")
            return self.call(func["kind"]["Fun"], ())
        raise ValueError(f"unhandled constant {item}")

    def value(self, expr, env):
        if "kind" in expr:
            return self.value(expr["kind"], env)
        if "Local" in expr:
            return env[expr["Local"]]
        if "Projection" in expr:
            base, field = expr["Projection"]
            obj = self.value(base, env)
            return obj if field == "Deref" else obj.field(*field["Field"])
        if "Global" in expr:
            return self.const(self.data["global_decls"][expr["Global"]["id"]]["value"])
        if "Const" in expr:
            return self.const(expr["Const"])
        for key in ("Move", "Read"):
            if key in expr:
                return self.value(expr[key], env)
        for key in ("Copy", "Use"):
            if key in expr:
                return self.value(expr[key][0], env)
        if "Ref" in expr:
            require(expr["Ref"]["kind"] in ("Shared", "Mut"), "reference kind")
            return self.value(expr["Ref"]["place"], env)
        if "Aggregate" in expr:
            ty, operands = expr["Aggregate"]
            args = tuple(self.value(a, env) for a in operands)
            if "Array" in ty:
                require(not args, "non-empty error arguments")
                return ()
            ident, variant, _ = ty["Adt"]
            return Adt(ident["id"], variant, args)
        if "BinaryOp" in expr:
            op, x, y = expr["BinaryOp"]
            a, b = self.value(x, env), self.value(y, env)
            if op == "Gt":
                require(b == 0, "core::cell::UNUSED changed")
                return Test(f"0 < {a}.toInt")
            if op == {"Sub": "Panic"}:
                require(a == "(flag + 1)" and b == 1 and self.readable, "unchecked drop arithmetic")
                return f"({a} - {b})"
        raise ValueError(f"unexpected value: {str(expr)[:150]}")

    def block(self, fn, block, env):
        for row in block["statements"]:
            stmt = row["kind"]
            if stmt == "Return":
                return Returned(env[0])
            require(isinstance(stmt, dict), f"non-returning branch {stmt}")
            op, arg = next(iter(stmt.items()))
            if op in ("StorageLive", "PlaceMention"):
                continue
            if op == "StorageDead":
                env.pop(arg, None)
            elif op == "Assign":
                dest, rhs = arg
                env[dest["kind"]["Local"]] = self.value(rhs, env)
            elif op == "Call":
                call = arg["call"]
                args = tuple(self.value(x, env) for x in call["args"])
                target = call["func"]["Regular"]["kind"]
                if "Trait" in target:
                    result = self.trait(fn, args)
                else:
                    result = self.call(target["Fun"], args)
                env[arg["dest"]["kind"]["Local"]] = result
            elif op == "Switch":
                data = arg["data"]
                test = data["scrutinee"]
                if "Discriminant" in test:
                    obj = self.value(test["Discriminant"], env)
                    tag = (obj.ty, obj.variant)
                else:
                    tag = self.value(test["Value"], env)
                    if isinstance(tag, Test):
                        require(self.condition is None, "more than one symbolic counter test")
                        self.condition = tag.condition
                        tag = self.readable
                labels = {self.const(c): idx for c, idx in data["branches"]}
                branch = labels.get(tag, data["fallback"])
                require(branch is not None, "missing switch branch")
                ret = self.block(fn, arg["branches"][branch], env)
                if ret is not None:
                    return ret
            elif op == "Drop":
                ptr = arg["fn_ptr"]["kind"]
                obj = self.value(arg["place"], env)
                if "Fun" in ptr:
                    self.call(ptr["Fun"], (obj,))
                else:
                    require("Trait" in ptr and (obj == "getter" or
                            isinstance(obj, Adt) and obj.ty in (57, 71)), "nontrivial closure drop")
            else:
                raise ValueError(f"unexpected statement {op}")
        return None

    def trait(self, fn, args):
        if fn == 30:  # RefCell<T> implementation of TryBorrowOrErr
            return self.call(37, args)
        if fn == 26:  # From<HostError> for HostError
            return args[0]
        if fn == 35:  # map_err closure
            return self.call({57: 42, 71: 46}[args[0].ty], args)
        if fn == 21:
            require(args == ("getter", Adt(0, None, ("li",))), "getter argument")
            self.events.append(("read", self.flag))
            return Adt(7, 0, ("getterResult",))
        raise ValueError(f"unresolved trait at {fn}")

    def call(self, fn, args):
        self.visited.append(fn)
        if fn in CALLS:
            body = self.data["fun_decls"][fn]["body"]["Structured"]["body"]
            ret = self.block(fn, body, dict(enumerate(args, 1)))
            require(isinstance(ret, Returned), f"missing return in {fn}")
            return ret.value
        if fn in (0, 29, 48, 49):  # empty slice, Rc deref, UnsafeCell::get, NonNull
            return args[0]
        if fn == 25:  # Ref::deref
            return args[0].field(None, 0)
        if fn == 54:  # Cell::get
            require(args == ("counter",), "read outside the counter")
            return self.flag
        if fn == 55:  # isize::wrapping_add
            require(args == ("flag", 1), "borrow increment")
            return f"({args[0]} + {args[1]})"
        if fn == 57:  # Cell::replace
            require(args[0] == "counter", "write outside the counter")
            old, self.flag = self.flag, args[1]
            return old
        if fn == 53:  # Error::from_type_and_code
            return args
        if fn in (28, 45):  # Host::err or Host::error is an effectful boundary
            if fn == 28:
                host, kind, code, message, detail = args
            else:
                host, (kind, code), message, detail = args
            require(host == self.host and not detail, "host error arguments")
            require((kind.ty, code.ty) == (16, 17), "error type")
            ty, err = [self.data["type_decls"][a.ty]["kind"]["Enum"][a.variant]["name"]
                       for a in (kind, code)]
            self.events.append(("err" if fn == 28 else "error", self.flag, ty, err, message))
            return "HostError"
        raise ValueError(f"opaque call {fn}")

    def execute(self):
        names = [f["name"] for f in self.data["type_decls"][12]["kind"]["Struct"]]
        table = Adt(21, None, ("counter", self.ledger))
        impl = Adt(12, None, tuple(table if name == "ledger" else name for name in names))
        self.host = Adt(6, None, (impl,))
        result = self.call(21, (self.host, "getter"))
        require(self.condition and len(self.events) == 1, "getter effects")
        event, = self.events
        if event[0] == "read":
            require(result == Adt(7, 0, ("getterResult",)), "return value")
            output = ".read li"
        else:
            require(result == Adt(7, 1, ("HostError",)), "error forwarding")
            output = "." + event[0] + " " + " ".join(json.dumps(s) for s in event[2:])
        return f"⟨{output}, {event[1]}, {self.flag}⟩"


def lower(doc):
    visits = {}
    conditions = set()
    rows = {}
    for allowed in (False, True):
        for present in (False, True):
            path = Path(doc, allowed, present)
            rows[allowed, present] = path.execute()
            conditions.add(path.condition)
            visits[f"{allowed}/{present}"] = path.visited
    condition, = conditions
    require(rows[False, True] == rows[False, False], "failed borrow reads ledger")
    require(CALLS <= set().union(*visits.values()), "unvisited helper")
    return f"""import LedgerBorrow
namespace LedgerBorrow
def production {{L : Type}} (flag : BitVec 64) (ledger : Option L) : Observation L :=
  if {condition} then
    match ledger with
    | some li => {rows[True, True]}
    | none => {rows[True, False]}
  else {rows[False, False]}
end LedgerBorrow
#assert_module_standard_axioms
""", visits
