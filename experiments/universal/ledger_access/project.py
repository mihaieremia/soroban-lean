"""Specialize the pinned post-lookup Footprint::enforce_access LLBC."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "state"))
from lower import Adt, Path as BorrowPath, Returned, literals, require

# Stable only in the exact graph fingerprinted by the caller.
ENTRY = 194
LOOKUP = 240
BODIES = {ENTRY, 241, 126, 195, 242, 223, 236, 258, 265, 52, 191, 304, 82, 51}
UNIT = Adt(0, None, ())
ACCESS = (Adt(150, 0, ()), Adt(150, 1, ()))
FOOTPRINT = Adt(62, None, ("map",))
RESIDUAL = "arbitrary host error"
LOOKUP_ERROR = Adt(293, 1, (RESIDUAL,))


def lookup_entry(declared):
    if declared == "failed":
        return LOOKUP_ERROR
    contents = () if declared is None else (ACCESS[declared],)
    return Adt(293, 0, (Adt(291, int(bool(contents)), contents),))


class Decision(BorrowPath):
    def __init__(self, doc):
        self.data = doc["translated"]
        self.constants = {}
        literals(doc, self.constants)

    def const(self, expr):
        raw = self.constants[expr["Deduplicated"]] if "Deduplicated" in expr else expr["Value"][1]
        if "Integer" in raw[0] and "Unsigned" in raw[0]["Integer"]:
            return int(raw[0]["Integer"]["Unsigned"][1])
        return super().const(expr)

    def value(self, expr, env):
        if "Discriminant" in expr:
            obj = self.value(expr["Discriminant"], env)
            ty = self.data["type_decls"][obj.ty]
            disc = ty["kind"]["Enum"][obj.variant]["discriminant"]
            return int(next(iter(disc.values()))[1])
        if "UnaryOp" in expr:
            op, arg = expr["UnaryOp"]
            size = op["Cast"]["Scalar"]["Integer"]["Unsigned"]
            require(size in ("U32", "U64"), "unsupported cast")
            return self.value(arg, env) % (1 << int(size[1:]))
        if "BinaryOp" in expr:
            op, x, y = expr["BinaryOp"]
            a, b = self.value(x, env), self.value(y, env)
            if op == "Lt":
                return a < b
            if op == {"Shl": "Wrap"}:
                require(0 <= b < 64, "invalid shift")
                return (a << b) % (1 << 64)
            if op == "BitOr":
                return a | b
        return super().value(expr, env)

    def block(self, fn, block, env):
        # Reuse the pinned executor's statement semantics including nested switches.
        for statement in block["statements"]:
            kind = statement["kind"]
            if isinstance(kind, dict) and "Assert" in kind:
                check = kind["Assert"]["assert"]
                require(self.value(check["cond"], env) is check["expected"], "failed arithmetic check")
            else:
                result = super().block(fn, {"statements": [statement]}, env)
                if result is not None:
                    return result

    def call(self, fn, args):
        self.visited.append(fn)
        if fn == LOOKUP:
            require(args == ("map", "key", "budget"), "different lookup operands")
            return self.lookup
        require(fn in BODIES, f"unresolved call {fn}")
        body = self.data["fun_decls"][fn]["body"]["Structured"]["body"]
        ret = self.block(fn, body, dict(enumerate(args, 1)))
        require(isinstance(ret, Returned), f"missing result at {fn}")
        return ret.value

    def run(self, declared, request):
        self.visited = []
        self.lookup = lookup_entry(declared)
        ret = self.call(ENTRY, (FOOTPRINT, "key", ACCESS[request], "budget"))
        require(self.visited.count(LOOKUP) == 1, "wrong number of metered lookups")
        if ret == Adt(46, 0, (UNIT,)):
            return ".ok ()"
        if ret == Adt(46, 1, (RESIDUAL,)):
            require(declared == "failed", "fabricated lookup error")
            return ".error (.lookup e)"
        host, = ret.fields
        error, info = host.fields
        val, = error.fields
        word, = val.fields
        require(ret == Adt(46, 1, (Adt(7, None, (Adt(23, None, (Adt(3, None, (word,)),)),
                        Adt(158, 0, ()))),)), "unexpected converted host error")
        require(word == (5 << 32 | 3 << 8 | 3), "wrong Storage/ExceededLimit payload")
        self.word = word
        return ".error .exceededLimit"


def lower(doc):
    program = Decision(doc)
    paths = []
    code = """namespace SorobanUniversal.LedgerAccess
inductive Access where
  | read
  | write
  deriving DecidableEq, Repr
inductive Failure (ε : Type) where
  | lookup (error : ε)
  | exceededLimit
  deriving DecidableEq, Repr
def enforce (entry : Except ε (Option Access)) (request : Access) : Except (Failure ε) Unit :=
  match entry, request with
"""
    for declared, pattern in (("failed", ".error e"), (None, ".ok none"),
                              (0, ".ok (some .read)"), (1, ".ok (some .write)")):
        for i, request in enumerate((".read", ".write")):
            result = program.run(declared, i)
            paths.append(dict(entry=pattern, request=request, result=result, calls=program.visited))
            code += f"  | {pattern}, {request} => {result}\n"
    require(set().union(*(row["calls"] for row in paths)) == BODIES | {LOOKUP},
            "incomplete footprint closure")
    code += f"def denialWord : UInt64 := {program.word}\nend SorobanUniversal.LedgerAccess\n"
    return code, paths
