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
        _check(mutable)
        p.expect("<", "u32", ">", ",")
        item = p.name()
        _check(item not in (env, arg))
        p.expect(":", "u32")
        args = [(arg, {"vec": {"element_type": "u32"}}), (item, "u32")]
    elif kind == "Bytes":
        _check(mutable)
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
    inputs = abi.get("inputs")
    _check(isinstance(inputs, list) and all(isinstance(a, dict) for a in inputs))
    _check([(a.get("name"), a.get("type")) for a in inputs] == args)
    if kind == "BytesN":
        _check(type(inputs[0]["type"]["bytes_n"]["n"]) is int)
    p.accept(",")
    p.expect(")", "->")
    if kind == "BytesN":
        p.expect("u32")
        _check(abi.get("outputs") == ["u32"])
    else:
        p.expect("Option", "<", "u32", ">")
        _check(abi.get("outputs") == [{"option": {"value_type": "u32"}}])
    p.expect("{")
    if kind == "Vec":
        p.expect(arg, ".", "push_front", "(", item, ")", ";")
    explicit = p.accept("return")
    if kind == "Vec":
        p.expect(arg, ".", "pop_front", "(", ")")
    elif kind == "Bytes":
        p.expect("match", arg, ".", "pop_back", "(", ")", "{", "Some", "(")
        value = p.name()
        p.expect(")", "=", ">", "Some", "(", value, "as", "u32", ")", ",",
                 "None", "=", ">", "None")
        p.accept(",")
        p.expect("}")
    elif kind == "Map":
        p.expect(arg, ".", "values", "(", ")", ".", "first", "(", ")")
    else:
        p.expect(arg, ".", "last_unchecked", "(", ")", "as", "u32")
    if explicit:
        p.expect(";")
    p.expect("}")
    return kind, n


def collection_rule(source: str, abi: dict, root: str) -> tuple | None:
    """Infer a rule for a single endpoint. Proof checking remains independent."""
    endpoint = abi.get("name")
    if not (isinstance(endpoint, str) and _IDENT.fullmatch(endpoint)
            and IDENT.fullmatch(root) and root.endswith("." + endpoint)):
        return None
    try:
        kind, n = _match(source, endpoint, abi)
    except _Unsupported:
        return None
    if kind == "Vec":
        statement = "returns the prepended item for every vector."
        inputs = "Every u32 vector and item."
        witness = "The empty vector and item zero."
        domain = "Nonempty (Vec Std.U32 × Std.U32) := ⟨([], 0#u32)⟩"
        claim = f"(v : Vec Std.U32) (x : Std.U32),\n    {root} env v x = ok (some x)"
        script = f"""intro env v x
  simp [{root}, Vec.push_front, Vec.pop_front]"""
    elif kind == "Map":
        statement = "returns the first value in key order, or none for an empty map."
        inputs = "Every u32-to-u32 map in host order."
        witness = "The empty map."
        domain = "Nonempty (Map Std.U32 Std.U32) := ⟨[]⟩"
        claim = f"(m : Map Std.U32 Std.U32),\n    {root} env m = ok (m.head?.map Prod.snd)"
        script = f"""intro env m
  cases m <;> simp [{root}, Map.values, Vec.first]"""
    elif kind == "Bytes":
        statement = "returns the final byte widened to u32, or none on empty input."
        inputs = "Every byte string."
        witness = "The empty byte string."
        domain = "Nonempty Bytes := ⟨[]⟩"
        claim = f"(b : Bytes),\n    {root} env b = ok (b.getLast?.map (UScalar.cast .U32))"
        script = f"""intro env b
  simp [{root}, Bytes.pop_back, Vec.pop_back, lift]
  cases b.getLast? <;> rfl"""
    else:
        statement = "returns the final byte widened to u32."
        inputs = f"Every byte string of length {n}."
        witness = f"A string of {n} zero bytes."
        domain = f"Nonempty (BytesN {n}#usize) := ⟨Std.Array.from (List.replicate {n} 0#u8) (by simp)⟩"
        # Bind the length proof explicitly. A #usize literal in a Prop definition
        # can introduce a local auxiliary theorem absent from the proof's type.
        domain += f"\nexample : {n} ≤ UScalar.cMax .Usize := by decide"
        claim = (f"(fits : {n} ≤ UScalar.cMax .Usize) (b : BytesN (Std.Usize.ofNat {n} fits)),\n"
                 f"    {root} env b = ok (UScalar.cast .U32 (b.val.getLast?.getD ⟨0#8⟩))")
        script = f"""intro env fits b
  have h := Std.Array.property b
  unfold {root} BytesN.last_unchecked Bytes.last_unchecked
  generalize b.val = xs at *
  induction xs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton => simp [Vec.last_unchecked_append]"""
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
