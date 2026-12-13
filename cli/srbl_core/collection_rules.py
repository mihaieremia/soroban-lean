"""Recognize pure SDK collection methods and propose exact Lean result laws."""

from .infer import _IDENT, _Unsupported, _check, method_parser
from .manifest import IDENT


def _match(source, endpoint, abi):
    p = method_parser(source, endpoint)
    p.expect("(")
    env = p.take()
    _check(_IDENT.fullmatch(env))
    p.expect(":")
    if p.accept("soroban_sdk"):
        p.expect("::")
    p.expect("Env", ",")
    mutable = p.accept("mut")
    arg = p.name()
    _check(env != arg)
    p.expect(":")
    if p.accept("soroban_sdk"):
        p.expect("::")
    kind = p.take()
    n = None
    if kind == "Vec":
        p.expect("<", "u32", ">")
        args = [(arg, {"vec": {"element_type": "u32"}})]
    elif kind == "Bytes":
        args = [(arg, "bytes")]
    elif kind == "Map":
        p.expect("<", "u32", ",", "u32", ">")
        args = [(arg, {"map": {"key_type": "u32", "value_type": "u32"}})]
    elif kind == "BytesN":
        p.expect("<")
        n = p.number("usize")
        _check(n > 0)
        p.expect(">")
        args = [(arg, {"bytes_n": {"n": n}})]
    else:
        raise _Unsupported
    item = None
    if p.accept(",") and p.peek() != ")":
        _check(kind in ("Vec", "Bytes"))
        item = p.name()
        _check(item not in (env, arg))
        p.expect(":", "u32")
        args.append((item, "u32"))
        p.accept(",")
    inputs = abi.get("inputs")
    _check(isinstance(inputs, list) and all(isinstance(a, dict) for a in inputs))
    _check([(a.get("name"), a.get("type")) for a in inputs] == args)
    if kind == "BytesN":
        _check(type(inputs[0]["type"]["bytes_n"]["n"]) is int)
    p.expect(")", "->")
    output = p.take()
    if output == "Option":
        p.expect("<", "u32", ">")
        _check(abi.get("outputs") == [{"option": {"value_type": "u32"}}])
    else:
        _check(output in ("bool", "u32") and abi.get("outputs") == [output])
    p.expect("{")
    explicit = p.accept("return")
    widen = kind == "Bytes" and output == "Option"
    if widen:
        p.expect("match")
    p.expect(arg, ".")
    op = p.take()
    if op in ("push_front", "push_back"):
        _check(kind == "Vec" and mutable and item and not explicit and output == "Option")
        p.expect("(", item, ")", ";")
        explicit = p.accept("return")
        p.expect(arg, ".", op.replace("push", "pop"), "(", ")")
    elif op == "get":
        _check(item and output == "Option")
        p.expect("(", item, ")")
    else:
        _check(item is None)
        p.expect("(", ")")
        if op in ("len", "is_empty"):
            _check(output == ("u32" if op == "len" else "bool"))
        elif kind == "BytesN":
            _check(op == "last_unchecked" and output == "u32")
            p.expect("as", "u32")
        elif kind == "Map":
            _check(op in ("keys", "values") and output == "Option")
            p.expect(".", "first", "(", ")")
        else:
            _check(output == "Option" and (op in ("first", "last") or
                   (mutable and (op == "pop_back" or (kind == "Vec" and op == "pop_front")))))
    if widen:
        p.expect("{", "Some", "(")
        value = p.name()
        p.expect(")", "=", ">", "Some", "(", value, "as", "u32", ")", ",",
                 "None", "=", ">", "None")
        p.accept(",")
        p.expect("}")
    if explicit:
        p.expect(";")
    p.expect("}")
    return kind, n, op


def collection_rule(source: str, abi: dict, root: str) -> tuple | None:
    """Infer a rule for a single endpoint. Proof checking remains independent."""
    endpoint = abi.get("name")
    if not (isinstance(endpoint, str) and _IDENT.fullmatch(endpoint)
            and IDENT.fullmatch(root) and root.endswith("." + endpoint)):
        return None
    try:
        kind, n, op = _match(source, endpoint, abi)
    except _Unsupported:
        return None
    if kind == "BytesN":
        inputs = f"Every byte string of length {n}."
        witness = f"A string of {n} zero bytes."
        domain = f"Nonempty (BytesN {n}#usize) := ⟨Std.Array.from (List.replicate {n} 0#u8) (by simp)⟩"
        # Bind the length proof explicitly. A #usize literal in a Prop definition
        # can introduce a local auxiliary theorem absent from the proof's type.
        domain += f"\nexample : {n} ≤ UScalar.cMax .Usize := by decide"
        binders = f"(fits : {n} ≤ UScalar.cMax .Usize) (b : BytesN (Std.Usize.ofNat {n} fits))"
        arg, data, intro = "b", "b.val", "fits b"
    else:
        arg, ty, description = {
            "Vec": ("v", "Vec Std.U32", "u32 vector"),
            "Bytes": ("b", "Bytes", "byte string"),
            "Map": ("m", "Map Std.U32 Std.U32", "u32-to-u32 map"),
        }[kind]
        data = intro = arg
        binders = f"({arg} : {ty})"
        inputs = f"Every {description}."
        witness = f"The empty {description}."
        domain = f"Nonempty ({ty}) := ⟨[]⟩"
        if op in ("get", "push_front", "push_back"):
            label, var = ("index", "i") if op == "get" else ("item", "x")
            inputs = f"Every {description} and u32 {label}."
            witness = f"The empty {description} and {label} zero."
            domain = f"Nonempty ({ty} × Std.U32) := ⟨([], 0#u32)⟩"
            binders += f" ({var} : Std.U32)"
            arg += f" {var}"
            intro = arg

    script = f"intro env {intro}\n  rfl"
    if op == "len":
        statement = "returns the collection length as a u32."
        result = f"UScalar.tryMk .U32 {data}.length"
    elif op == "is_empty":
        statement = "returns true exactly when the collection is empty."
        result = f"ok {data}.isEmpty"
    elif op in ("push_front", "push_back"):
        statement = "returns the inserted item for every vector."
        result = "ok (some x)"
        extra = ", SorobanLeanAeneas.SdkModels.Vec.push_back" if op == "push_back" else ""
        script = f"""intro env v x
  simp [{root}, Vec.{op}{extra}, Vec.{op.replace("push", "pop")}]"""
    elif kind == "Map":
        field, projection = ("key", "fst") if op == "keys" else ("value", "snd")
        statement = f"returns the first {field} in key order, or none for an empty map."
        result = f"ok (m.head?.map Prod.{projection})"
        extra = ", SorobanLeanAeneas.SdkModels.Map.keys" if op == "keys" else ""
        script = f"""intro env m
  cases m <;> simp [{root}, Map.{op}{extra}, Vec.first]"""
    elif op == "last_unchecked":
        statement = "returns the final byte widened to u32."
        result = "ok (UScalar.cast .U32 (b.val.getLast?.getD ⟨0#8⟩))"
        script = f"""intro env fits b
  have h := Std.Array.property b
  unfold {root} BytesN.last_unchecked Bytes.last_unchecked
  generalize b.val = xs at *
  induction xs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton => simp [Vec.last_unchecked_append]"""
    else:
        if op == "get":
            position, selected = "indexed", f"{data}[i.val]?"
        elif op in ("first", "pop_front"):
            position, selected = "first", f"{data}.head?"
        else:
            position, selected = "last", f"{data}.getLast?"
        element = "byte widened to u32" if kind == "Bytes" else "item"
        statement = f"returns the {position} {element}, or none if absent."
        result = f"ok ({selected})"
        if op in ("pop_front", "pop_back") and kind == "Vec":
            script = f"intro env v\n  simp [{root}, Vec.{op}]"
        if kind == "Bytes":
            result = f"ok ({selected}.map (UScalar.cast .U32))"
            extra = ", SorobanLeanAeneas.SdkModels.Vec.get" if op == "get" else ""
            script = f"""intro env {intro}
  simp [{root}, Bytes.{op}, Vec.{op}{extra}, lift]
  cases {selected} <;> rfl"""
    claim = f"{binders},\n    {root} env {arg} = {result}"
    name = "CollectionRule.exact"
    common = dict(id=f"collection-{kind.lower()}", kind="rule", endpoints=[endpoint],
                  statement=f"{endpoint} {statement}")
    assumptions = ["Env is Unit. Collection elements decode and handles belong to one environment.",
                   "All intermediate lengths fit and resources suffice."]
    if kind == "Map":
        assumptions.append("Map entries have unique keys and follow host key order.")
    prop = dict(**common, theorem=name)
    goal = dict(**common, requires=["extracted_source"], source="Inferred from Rust collection operations.",
                inputs=inputs, observations=["returned value"], assumptions=assumptions,
                failure="Failure is forbidden.", witness=witness)
    header = """import EndpointScan
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std Result soroban_sdk_aeneas_shim

"""
    claim = f"∀ (env : Env) {claim}"
    signature = header + f"""example : Env = Unit := rfl
example : {domain}
def {name} : Prop :=
  {claim}
"""
    proof = header + f"theorem {name} : {claim} := by\n  {script}\n"
    return prop, goal, signature, proof
