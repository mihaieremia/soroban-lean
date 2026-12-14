"""Generate checked numeric transitions from a straight-line storage inventory.

The abstract state contains present, live numeric slots. A step is atomic.
The caller must interpret none as rollback. Plain Rust + and - require
overflow checks in the build. SDK, key encoding and source correspondence
remain separate assumptions.
"""
import re

from . import effect_records
from .effect_records import Get, Let, Set
from .execution import require
from .storage_effects import result_types


def _identifier(name):
    require(isinstance(name, str) and re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", name),
            "expected a slot model identifier")


def _bound(value, kind):
    require(kind in ("u32", "u64", "u128", "i32", "i64", "i128"), "expected an integer slot")
    if kind.startswith("i"):
        limit = 2 ** (int(kind[1:]) - 1)
        return f"(-{limit} ≤ {value} ∧ {value} < {limit})"
    return f"{value} < {2**int(kind[1:])}"


def _expr(raw, kind, locals_, guards):
    """Expand only known locals, unsigned constants and checked scalar arithmetic."""
    def atom(word):
        if word in locals_:
            ty, term = locals_[word]
            require(ty == kind, "operand types differ")
            return term
        literal = re.fullmatch(r"([0-9][0-9_]*)([ui]32|[ui]64|[ui]128)?", word)
        require(literal and literal[2] in (None, kind), "unknown or mistyped operand")
        digits = literal[1].replace("_", "")
        require(len(digits) <= 39 and int(digits) < 2**(int(kind[1:]) - int(kind.startswith("i"))), "constant outside field range")
        return str(int(digits))

    require(isinstance(raw, str), "expected a scalar expression")
    if raw.startswith("(") and raw.endswith(")"):
        raw = raw[1:-1]
    checked = re.fullmatch(r"(\w+)\.checked_(add|sub)\((\w+)\)\.unwrap\(\)", raw)
    binary = re.fullmatch(r"(\w+)([+-])(\w+)", raw)
    match = checked or binary
    if not match:
        return atom(raw)
    lhs, rhs = atom(match[1]), atom(match[3])
    require(len(lhs) + len(rhs) < 4096, "scalar expression expansion limit")
    if match[2] in ("+", "add"):
        term = f"({lhs} + {rhs})"
        guards.append(_bound(term, kind))
    else:
        term = f"({lhs} - {rhs})"
        guards.append(_bound(term, kind) if kind.startswith("i") else f"{rhs} ≤ {lhs}")
    return term


def domain(fields):
    kinds = {v["type"] for v in fields.values()}
    if kinds <= {"i32", "i64", "i128"}:
        return "Int"
    require(kinds <= {"u32", "u64", "u128"}, "expected consistently signed or unsigned slots")
    return "Nat"


def _transition(fields, name, row):
    """Symbolically execute in source order, retaining every intermediate check."""
    _identifier(name)
    number = domain(fields)
    types = result_types(row["output"])
    raw = row.get("result_expressions", [])
    effects = effect_records.of(row)
    tail = effects[-1] if effects else None
    direct = isinstance(tail, Get) and tail.bind is None and len(types or []) == 1
    require(types is not None and isinstance(raw, list) and len(raw) + int(direct) == len(types),
            f"{name}: missing or unsupported result expression")
    supported = ("i32", "i64", "i128") if number == "Int" else ("u32", "u64", "u128")
    require(all(t in supported for t in [*types, *row["inputs"].values()]),
            f"{name}: inconsistent numeric types")
    values = {key: f"s.f_{key}" for key in fields}
    locals_, guards, reads, writes = {}, [], set(), set()
    for arg, ty in row["inputs"].items():
        _identifier(arg)
        locals_[arg] = (ty, f"x_{arg}")
        guards.append(_bound(f"x_{arg}", ty))
    terminal_reads = []
    for item in effects:
        op = item.op
        index = item.result_index if isinstance(item, Get) else None
        if index is not None:
            require(0 <= index < len(raw)
                    and raw[index] == item.bind and (not terminal_reads or terminal_reads[-1] < index),
                    f"{name}: result read does not match the typed component")
            terminal_reads.append(index)
        else:
            require(not terminal_reads, f"{name}: unexpected effect following a returned read")
        require(isinstance(item, (Get, Set, Let)), f"{name}: unsupported slot effect {op}")
        if not isinstance(item, Let):
            key = item.field
            require(key in fields, f"{name}: unknown storage field")
        if isinstance(item, Set):
            values[key] = _expr(item.value, fields[key]["type"], locals_, guards)
            writes.add(key)
            continue
        if direct and item is tail:
            require(item.default is None and types[0] == fields[key]["type"], "expected typed final read")
            reads.add(key)
            continue
        bind = item.bind
        require(bind is not None, f"{name}: unbound read before the end of the method")
        _identifier(bind)
        require(bind not in locals_, f"{name}: local name reused")
        ty = row["local_types"][bind]
        require(ty in supported, f"{name}: unsupported local type")
        if isinstance(item, Get):
            require(item.default is None and ty == fields[key]["type"], f"{name}: expected typed unwrap")
            reads.add(key)
            term = values[key]
        else:
            term = _expr(item.value, ty, locals_, guards)
        locals_[bind] = ty, term

    require(sorted(reads) == row["reads"] and sorted(writes) == row["writes"], f"{name}: effect mismatch")
    for key in fields:
        if key in reads or key not in writes:
            guards.append(_bound(f"s.f_{key}", fields[key]["type"]))
    results = [_expr(expr, ty, locals_, guards) for expr, ty in zip(raw, types)]
    if direct:
        results.append(values[tail.field])
    guards.extend(_bound(term, ty) for term, ty in zip(results, types))
    guard = " ∧ ".join(dict.fromkeys(guards)) or "True"
    result = ", ".join(values.values())
    step = f"step_{name}"
    params = "".join(f" (x_{arg} : {number})" for arg in row["inputs"])
    args = "".join(f" x_{arg}" for arg in row["inputs"])
    old = "s" if reads or writes != fields.keys() else "_s"
    body = [f"def {step} ({old} : State){params} : Option State :=",
            f"  if {guard} then some ⟨{result}⟩ else none", ""]
    head = f"(s : State){params} (s' : State) (h : {step} s{args} = some s')"
    laws = [("typed", "WellTyped s'", "unfold WellTyped; dsimp; omega")]
    for key in fields:
        if key not in writes:
            laws.append((f"frame_{key}", f"s'.f_{key} = s.f_{key}", "rfl"))
    for suffix, conclusion, proof in laws:
        body.extend([f"theorem {step}_{suffix} {head} : {conclusion} := by",
                     f"  unfold {step} at h", "  split at h", f"  · cases h; {proof}", "  · contradiction", ""])
    if results:
        # Project the *same* guarded execution into a state transition and a
        # typed result. Expose both observations in one audited statement.
        result_type = " × ".join([number] * len(results))
        product = "(" + ", ".join(results) + ")"
        call = f"invoke_{name}"
        body.extend([f"def {call} ({old} : State){params} : Option (State × {result_type}) :=",
                     f"  if {guard} then some (⟨{result}⟩, {product}) else none", "",
                     f"theorem {call}_project (s : State){params} :",
                     f"    ({call} s{args}).map Prod.fst = {step} s{args} := by",
                     f"  unfold {call} {step}", "  split <;> rfl", ""])
        facts = [f"{step} s{args} = some t", f"r = {product}"]
        for i, (ty, term) in enumerate(zip(types, results)):
            item = "r" + ".2" * i + (".1" if i < len(types) - 1 else "")
            facts.append(_bound(item, ty))
            facts.extend(f"{item} = t.f_{k}" for k in sorted(writes) if fields[k]["type"] == ty and values[k] == term)
        body.extend([f"theorem {call}_result (s : State){params} (t : State) (r : {result_type})",
                     f"    (h : {call} s{args} = some (t, r)) :",
                     "    " + " ∧ ".join(facts) + " := by",
                     f"  unfold {call} at h", "  split at h",
                     f"  · rename_i ok; cases h; simp only [{step}, ok, ite_true, and_self] <;> omega",
                     "  · contradiction", ""])
    return body


def theorems(effects):
    """Qualified names to pass to the shared theorem type and axiom checks."""
    names = []
    for name, row in sorted(effects["endpoints"].items()):
        stem = f"SlotModel.step_{name}"
        names.append(f"{stem}_typed")
        names.extend(f"{stem}_frame_{key}" for key in sorted(effects["fields"]) if key not in row["writes"])
        if row["output"] is not None:
            names.extend(f"SlotModel.invoke_{name}_{suffix}" for suffix in ("project", "result"))
    return names


def generate(effects: dict) -> str:
    """Emit the model and its type and frame laws. The caller must run Lean."""
    require(isinstance(effects, dict) and effects.get("format") == "srbl-storage-effects-v1"
            and effects.get("status") == "supported" and not effects["diagnostics"]
            and effects["fields"] and effects["endpoints"], "need a supported storage inventory")
    fields = dict(sorted(effects["fields"].items()))
    lines = ["import SorobanLean.ProofAudit", "", "namespace SlotModel", "", "structure State where"]
    bounds = []
    for key, info in fields.items():
        _identifier(key)
        require(info["storage"] in ("persistent", "instance", "temporary"), "unsupported durability")
        bounds.append(_bound(f"s.f_{key}", info["type"]))
        lines.append(f"  f_{key} : {domain(fields)}")
    lines.extend(["", "def WellTyped (s : State) : Prop :=", "  " + " ∧ ".join(bounds), ""])
    for name, row in sorted(effects["endpoints"].items()):
        lines.extend(_transition(fields, name, row))
    return "\n".join([*lines, "end SlotModel", ""])
