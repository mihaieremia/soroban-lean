"""Follow both trace constructors, the second shared borrow, callback and Ref drop."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("ledger_execution", HERE.parent / "state/lower.py")
executor = module_from_spec(spec)
spec.loader.exec_module(executor)
Adt, require = executor.Adt, executor.require

EXECUTED = {22, 23, 51, 56, 57, 59, 61, 64, 65, 67, 69, 70, 71, 73, 74, 77, 78, 84, 93}
EXTERNAL = {0, 58, 60, 72, 75, 76, 81, 82, 83, 85}


class TracePath(executor.Path):
    def __init__(self, doc, readable, present, entry):
        super().__init__(doc, readable, present)
        self.entry = entry
        self.payload = "args" if entry else "result"
        self.hook = Adt(5, int(present), ("hook",) if present else ())
        names = [f["name"] for f in self.data["type_decls"][12]["kind"]["Struct"]]
        table = Adt(28, None, ("counter", self.hook))
        impl = Adt(12, None, tuple(table if name == "trace_hook" else name for name in names))
        self.host = Adt(6, None, (impl,))

    def block(self, fn, block, env):
        for row in block["statements"]:
            stmt = row["kind"]
            if "Drop" in stmt and "Trait" in stmt["Drop"]["fn_ptr"]["kind"]:
                obj = self.value(stmt["Drop"]["place"], env)
                require(fn == 65 and isinstance(obj, Adt) and obj.ty in (73, 78), "nontrivial drop")
                continue
            ret = super().block(fn, {"statements": [row]}, env)
            if ret is not None:
                return ret
        return None

    def value(self, expr, env):
        if "BinaryOp" in expr:
            op, x, y = expr["BinaryOp"]
            if op == {"Sub": "Panic"} and self.flag == "post":
                require(self.value(x, env) == "post" and self.value(y, env) == 1, "wrong Ref release")
                return "(post - 1)"
        return super().value(expr, env)

    def trait(self, fn, args):
        if fn == 61:
            return self.call(67, args)
        if fn == 59:
            require(args == ("HostError",), "changed residual")
            return args[0]
        if fn == 65:
            return self.call({73: 69, 78: 73}[args[0].ty], args)
        if fn == 51:
            hook, pair = args
            require(hook == "hook" and pair.ty == 0 and pair.fields[0] == self.host, "wrong callback")
            self.events.append(("invoke", self.flag, pair.fields[1]))
            self.flag = "post"
            return "reply"
        raise ValueError(f"unresolved trait {fn}")

    def call(self, fn, args):
        self.visited.append(fn)
        if fn in EXECUTED:
            body = self.data["fun_decls"][fn]["body"]["Structured"]["body"]
            ret = self.block(fn, body, dict(enumerate(args, 1)))
            require(isinstance(ret, executor.Returned), f"missing return in {fn}")
            return ret.value
        if fn in (0, 60, 75, 76):
            return args[0]
        if fn == 58:
            return args[0].field(None, 0)
        if fn == 82:
            require(args == ("counter",), "unrelated counter read")
            return self.flag
        if fn == 83:
            require(args == ("flag", 1), "unexpected borrow increment")
            return "(flag + 1)"
        if fn == 85:
            require(args[0] == "counter", "unrelated counter write")
            old, self.flag = self.flag, args[1]
            return old
        if fn == 81:
            return args
        if fn == 72:
            host, (kind, code), message, detail = args
            require(host == self.host and not detail and (kind.ty, code.ty) == (79, 80),
                    "wrong error arguments")
            ty, err = [self.data["type_decls"][a.ty]["kind"]["Enum"][a.variant]["name"]
                       for a in (kind, code)]
            self.events.append(("report", self.flag, ty, err, message))
            return "HostError"
        raise ValueError(f"opaque call {fn}")

    def execute(self):
        return self.call(22 if self.entry else 23, (self.host, "name", self.payload))


def lower(doc):
    visits = {}
    definitions = []
    variants = [v["name"] for v in doc["translated"]["type_decls"][27]["kind"]["Enum"]]
    require(variants[3:5] == ["EnvCall", "EnvRet"], "unexpected event layout")
    for entry in (True, False):
        name = "traceCall" if entry else "traceReturn"
        paths = {}
        for readable in (True, False):
            for present in (True, False):
                p = TracePath(doc, readable, present, entry)
                result = p.execute()
                visits[f"{name}/{readable}/{present}"] = p.visited
                if not readable:
                    require(result == Adt(9, 1, ("HostError",)) and p.flag == "flag",
                            "borrow failure did not propagate")
                elif present:
                    require(result == "reply", "discarded callback result")
                else:
                    require(result == Adt(9, 0, (Adt(0, None, ()),)) and not p.events, "missing hook")
                paths[readable, present] = p
        call, skip, busy = paths[True, True], paths[True, False], paths[False, True]
        require(all(p.condition == call.condition for p in paths.values()), "inconsistent borrow test")
        require(paths[False, False].events == busy.events, "failed borrow depends on hook")
        (action, during, event), = call.events
        require(action == "invoke" and event.ty == 27 and event.fields == ("name", call.payload),
                "incorrect callback arguments")
        (report, at_error, kind, code, message), = busy.events
        require(report == "report", "missing diagnostic")
        ctor = {"EnvCall": "envCall", "EnvRet": "envRet"}[variants[event.variant]]
        payload = "args : List D" if entry else "result : Except E D"
        definitions.append(f"""
def {name} (ops : Hooks H D E S) (name : String) ({payload}) (flag : BitVec 64)
    (hook : Option H) (s : S) : Outcome E S :=
  if {call.condition} then
    match hook with
    | some h =>
      let r := ops.invoke h (.{ctor} name {call.payload}) {during} s
      let post := r.flag
      (r.result, {call.flag}, r.rest)
    | none => (.ok (), {skip.flag}, s)
  else
    let r := ops.report "{kind}" "{code}" "{message}" {at_error} s
    (.error r.1, r.2)
""")
    require(set().union(*visits.values()) == EXECUTED | EXTERNAL, "unused dependency")
    return """import LifecycleModel
namespace Lifecycle
variable {H D E S : Type}
""" + "".join(definitions) + """
end Lifecycle
#assert_module_standard_axioms
""", visits
