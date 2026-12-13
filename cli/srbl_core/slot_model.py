"""Generate checked unsigned transitions from a straight-line storage inventory.

The abstract state contains present, live numeric slots. A step is atomic.
The caller must interpret none as rollback. Plain Rust + and - require
overflow checks in the build. SDK, key encoding and source correspondence
remain separate assumptions.
"""
import re

from .execution import require


def _identifier(name):
    require(isinstance(name, str) and re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", name),
            "expected a slot model identifier")


def _bound(value, kind):
    require(kind in ("u32", "u64", "u128"), "expected unsigned u32, u64 or u128")
    return f"{value} < {2**int(kind[1:])}"


def _expr(raw, kind, locals_, guards):
    """Expand only known locals, unsigned constants and checked scalar arithmetic."""
    def atom(word):
        if word in locals_:
            ty, term = locals_[word]
            require(ty == kind, "operand types differ")
            return term
        literal = re.fullmatch(r"([0-9][0-9_]*)(u32|u64|u128)?", word)
        require(literal and literal[2] in (None, kind), "unknown or mistyped operand")
        digits = literal[1].replace("_", "")
        require(len(digits) <= 39 and int(digits) < 2**int(kind[1:]), "constant outside field range")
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
        guards.append(f"{rhs} ≤ {lhs}")
    return term


def _transition(fields, name, row):
    """Symbolically execute in source order, retaining every intermediate check."""
    _identifier(name)
    require(row["output"] is None, f"{name}: expected a unit-returning transition")
    values = {key: f"s.f_{key}" for key in fields}
    locals_, guards, reads, writes = {}, [], set(), set()
    for arg, ty in row["inputs"].items():
        _identifier(arg)
        locals_[arg] = (ty, f"x_{arg}")
        guards.append(_bound(f"x_{arg}", ty))
    for item in row["effects"]:
        op = item["op"]
        require(op in ("get", "set", "let"), f"{name}: unsupported slot effect {op}")
        if op != "let":
            key = item["field"]
            require(key in fields, f"{name}: unknown storage field")
        if op == "set":
            values[key] = _expr(item["value"], fields[key]["type"], locals_, guards)
            writes.add(key)
            continue
        bind = item["bind"]
        _identifier(bind)
        require(bind not in locals_, f"{name}: local name reused")
        ty = row["local_types"][bind]
        require(ty in ("u32", "u64", "u128"), f"{name}: unsupported local type")
        if op == "get":
            require("default" not in item and ty == fields[key]["type"], f"{name}: expected typed unwrap")
            reads.add(key)
            term = values[key]
        else:
            term = _expr(item["value"], ty, locals_, guards)
        locals_[bind] = ty, term

    require(sorted(reads) == row["reads"] and sorted(writes) == row["writes"], f"{name}: effect mismatch")
    for key in fields:
        if key in reads or key not in writes:
            guards.append(_bound(f"s.f_{key}", fields[key]["type"]))
    guard = " ∧ ".join(dict.fromkeys(guards)) or "True"
    result = ", ".join(values.values())
    step = f"step_{name}"
    params = "".join(f" (x_{arg} : Nat)" for arg in row["inputs"])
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
    return body


def theorems(effects):
    """Qualified names to pass to the shared theorem type and axiom checks."""
    names = []
    for name, row in sorted(effects["endpoints"].items()):
        stem = f"SlotModel.step_{name}"
        names.append(f"{stem}_typed")
        names.extend(f"{stem}_frame_{key}" for key in sorted(effects["fields"]) if key not in row["writes"])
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
        lines.append(f"  f_{key} : Nat")
    lines.extend(["", "def WellTyped (s : State) : Prop :=", "  " + " ∧ ".join(bounds), ""])
    for name, row in sorted(effects["endpoints"].items()):
        lines.extend(_transition(fields, name, row))
    return "\n".join([*lines, "end SlotModel", ""])
