"""Generate audited Lean codecs from the contract type compiler's JSON schema.

The result covers decoded RuntimeVal and the guest frame model. It is not a proof of macro expansion,
native or Wasm execution, host admission, object identity, or resource usage.
"""
from collections import Counter
from dataclasses import dataclass
import re

from .execution import CheckError, require
from .lean import theorem_commands


_HEADER = """import SorobanLean.SDK.PrimitiveCodecs
import SorobanLean.SDK.EnumBoundary
import SorobanLean.SDK.ConversionTheorems
import SorobanLean.SDK.FieldFrame
"""

_PRELUDE = """
namespace SrblTypes
open SorobanLean.Host SorobanLean.SDK.StorageCodecs

abbrev Domain {α : Type} (_ : ValCodec α) : Type := α

def tupleCodec (payload : VariantArgs α) : ValCodec α :=
  ValCodec.mkOfRoundtrip (fun x => .vector (payload.encode x))
    (fun | .vector items => payload.decode items | _ => .error .unexpectedType)
    payload.roundtrip

theorem optionNoError (c : ValCodec α) (nv : ∀ a, c.encode a ≠ .void)
    (ne : ∀ a e, c.encode a ≠ .error e) :
    ∀ x e, (c.sdkOption nv).encode x ≠ .error e := by
  intro x e
  cases x with
  | none => intro h; cases h
  | some a => exact ne a e

theorem resultNonvoid (c : ValCodec α) (d : ValCodec β) (ne : ∀ a e, c.encode a ≠ .error e)
    (err : ∀ b, ∃ e, d.encode b = .error e) (nv : ∀ a, c.encode a ≠ .void) :
    ∀ x, (c.sdkResult d ne err).encode x ≠ .void := by
  intro x
  cases x with
  | ok a => exact nv a
  | error b =>
    change d.encode b ≠ .void
    obtain ⟨e, he⟩ := err b
    rw [he]
    intro h
    cases h
"""

_SCALARS = {
    "()": "unit", "bool": "bool", "u32": "u32", "i32": "i32", "u64": "u64", "i64": "i64",
    "u128": "u128Bits", "i128": "i128Bits", "I256": "i256Bits", "U256": "u256Bits",
    "String": "sdkString", "Bytes": "sdkBytes", "Symbol": "sdkSymbol", "Timepoint": "timepoint",
    "Duration": "duration", "Address": "address", "MuxedAddress": "muxedAddress",
    "Val": "val", "soroban_sdk::Error": "sdkError",
}

_ASSUMPTIONS = [
    "The input schema describes the relevant SDK 30 contract declarations and resolved types.",
    "Decoded RuntimeVal with admitted objects, lengths, strings, symbols and ordered map keys.",
    "The collection representation checks every element, stronger than lazy SDK wrapper conversion.",
    "Model codecs only. Generated Rust conversion bodies, admission, metering and host behavior remain open.",
]


@dataclass(frozen=True)
class _Codec:
    term: str
    nonvoid: str = "(by intro x h; cases h)"
    nonerror: str = "(by intro x e h; cases h)"
    error: str = ""


def _ident(name):
    require(isinstance(name, str) and re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", name),
            "unsupported identifier")
    return name


def _args(codecs):
    args = "VariantArgs.empty"
    for codec in reversed(codecs):
        args = f"(VariantArgs.cons {codec.term} {args})"
    return args


def _type(ty, known):
    if isinstance(ty, str):
        if ty in known:
            require(known[ty] is not None, f"unresolved codec for {ty}")
            return known[ty]
        require(ty in _SCALARS, f"unresolved codec for {ty}")
        term = "ValCodec." + _SCALARS[ty]
        if ty == "Address":
            return _Codec(term, "(by intro x; cases x <;> intro h <;> cases h)",
                          "(by intro x e; cases x <;> intro h <;> cases h)")
        if ty == "MuxedAddress":
            return _Codec(term, term + "_nonvoid", term + "_nonerror")
        if ty == "Val":
            return _Codec(term, "", "")
        if ty == "()":
            return _Codec(term, nonvoid="")
        if ty == "soroban_sdk::Error":
            return _Codec(term, nonerror="", error=term + "_isError")
        return _Codec(term)

    require(isinstance(ty, dict), "malformed type")
    kind, args = ty["kind"], ty["args"]
    require(isinstance(args, list), "malformed type arguments")
    if kind in ("BytesN", "Array"):
        n = ty["size"]
        require(type(n) is int and 0 <= n < 2**32, "invalid bytes length")
        require(args == ([] if kind == "BytesN" else ["u8"]), "expected BytesN<N> or [u8; N]")
        codec = "bytesN" if kind == "BytesN" else "fixedArray"
        return _Codec(f"(ValCodec.{codec} {n})")
    if kind == "Tuple":
        require(1 <= len(args) <= 13, "expected SDK tuple arity 1 through 13")
        return _Codec(f"(tupleCodec {_args([_type(arg, known) for arg in args])})")
    require(kind in ("Vec", "Option", "Map", "Result"), f"unknown type constructor {kind}")
    require(len(args) == (1 if kind in ("Vec", "Option") else 2), f"invalid {kind} arity")
    first = _type(args[0], known)
    if kind == "Vec":
        return _Codec(f"(ValCodec.list {first.term})")
    if kind == "Option":
        require(first.nonvoid, "Option payload may encode as Void")
        params = f"{first.term} {first.nonvoid}"
        ne = f"(optionNoError {params} {first.nonerror})" if first.nonerror else ""
        return _Codec(f"(ValCodec.sdkOption {params})", "", ne)
    second = _type(args[1], known)
    if kind == "Map":
        return _Codec(f"(ValCodec.sdkMap {first.term} {second.term})")
    require(first.nonerror, "Result success may encode as Error")
    require(second.error, "Result failure must be a host or contract error")
    params = f"{first.term} {second.term} {first.nonerror} {second.error}"
    nv = f"(resultNonvoid {params} {first.nonvoid})" if first.nonvoid else ""
    return _Codec(f"(ValCodec.sdkResult {params})", nv, "")


def _product(values):
    return "(" + ", ".join([*values, "()"]) + ")" if values else "()"


def _projections(length):
    return ["p" + ".2" * i + ".1" for i in range(length)]


def _record(name, decl, known):
    fields = decl["fields"]
    keys = [field["name"] for field in fields]
    if decl["kind"] == "struct":
        require(all(len(_ident(k)) <= 32 for k in keys), "oversize field symbol")
        require(keys == sorted(set(keys)), "fields must be unique and in SDK symbol order")
    else:
        require(keys == list(map(str, range(len(keys)))), "invalid tuple struct indices")
    codecs = [_type(field["type"], known) for field in fields]
    lines = [f"structure {name} where"]
    lines.extend(f"  f_{key} : Domain {c.term}" for key, c in zip(keys, codecs))
    lines += [f"namespace {name}"]
    if decl["kind"] == "struct":
        desc = "StructFields.empty"
        for key, c in reversed(list(zip(keys, codecs))):
            desc = f'(StructFields.field "{key}" {c.term} {desc})'
        lines += [f"def fields := {desc}",
                  "theorem sorted_fields : fields.keys.Pairwise (· < ·) := by decide"]
        codec = "(StructFields.codec fields (by decide))"
    else:
        codec = f"(tupleCodec {_args(codecs)})"
    payload = _product([f"x.f_{k}" for k in keys])
    ctor = "⟨" + ", ".join(_projections(len(keys))) + "⟩"
    lines += [f"def codec : ValCodec {name} :=",
              f"  ValCodec.iso {codec} (fun p => {ctor}) (fun x => {payload}) (by intro x; rfl)"]
    return lines


_ENUM_LAWS = ("boundary_roundtrip", "boundary_index", "boundary_guest", "boundary_unknown", "boundary_known")


def _tags(name, variants, known):
    lines = [f"inductive {name} where"]
    args = {}
    for v in variants:
        require(v.get("value") is None, "unexpected enum discriminant")
        tag = v["name"]
        args[tag] = [_type(t, known) for t in v["args"]]
        ctor_args = "".join(f" (x{i} : Domain {c.term})" for i, c in enumerate(args[tag]))
        lines.append(f"  | v_{tag}{ctor_args}")
    lines += [f"namespace {name}", "inductive Tag where"]
    lines.extend(f"  | v_{tag}" for tag in args)
    lines += ["def tags : VariantTags Tag where", "  name"]
    lines.extend(f'    | .v_{tag} => "{tag}"' for tag in args)
    lines += ["  parse b :="]
    lines.extend(f'    if b == "{tag}".toUTF8 then some .v_{tag} else' for tag in args)
    lines += ["    none", "  roundtrip i := by cases i <;> rfl", "def Payload : Tag → Type"]
    for tag, parts in args.items():
        ty = " × ".join([*(f"Domain {p.term}" for p in parts), "Unit"])
        lines.append(f"  | .v_{tag} => {ty}")
    lines += ["def args : ∀ i, VariantArgs (Payload i)"]
    lines.extend(f"  | .v_{tag} => {_args(parts)}" for tag, parts in args.items())
    lines += [f"def toPayload : {name} → Sigma Payload"]
    for tag, parts in args.items():
        values = [f"x{i}" for i in range(len(parts))]
        lines.append(f"  | .v_{tag} {' '.join(values)} => ⟨.v_{tag}, {_product(values)}⟩")
    lines += [f"def ofPayload : Sigma Payload → {name}"]
    for tag, parts in args.items():
        fields = " ".join(_projections(len(parts)))
        lines.append(f"  | ⟨.v_{tag}, {'p' if parts else '_'}⟩ => .v_{tag} {fields}".rstrip())
    lines += [f"def codec : ValCodec {name} :=",
              "  ValCodec.iso (ValCodec.taggedEnum tags args) ofPayload toPayload",
              "    (by intro x; cases x <;> rfl)"]
    order = ", ".join(".v_" + tag for tag in args)
    lines += [f"def variantOrder : List Tag := [{order}]",
              "def variantNames := EnumBoundary.namesOf tags variantOrder",
              "def decodeBoundary (t : EnumBoundary.Target) (raw : RuntimeVal) :=",
              "  EnumBoundary.decode t codec variantNames raw",
              f"theorem boundary_roundtrip (t : EnumBoundary.Target) (x : {name}) :",
              "    decodeBoundary t (codec.encode x) = .ok (some x) := by",
              "  apply EnumBoundary.roundtrip",
              "  cases x <;> exact ⟨_, _, rfl, by dsimp only [toPayload]; decide⟩",
              "theorem boundary_index (t : EnumBoundary.Target) (raw : RuntimeVal) :",
              "    decodeBoundary t raw = (EnumBoundary.byIndex variantOrder args",
              "      (EnumBoundary.lookup t variantNames) raw).map (Option.map ofPayload) := by",
              "  unfold decodeBoundary codec variantNames",
              "  rw [EnumBoundary.decode_iso, EnumBoundary.byIndex_eq]",
              "theorem boundary_guest (mem : ByteArray) (pos count : UInt32)",
              "    (scan : Guest.slices mem pos count = .ok variantNames) (raw : RuntimeVal) :",
              "    decodeBoundary .wasm raw = (EnumBoundary.byIndex variantOrder args",
              "      (fun tag => Guest.symbolIndex mem tag pos count) raw).map (Option.map ofPayload) := by",
              "  rw [funext (EnumBoundary.guest_lookup scan), boundary_index]",
              "theorem boundary_unknown (t : EnumBoundary.Target) (tag : ByteArray)",
              "    (outside : tag ∉ variantNames) (xs : List RuntimeVal) :",
              "    decodeBoundary t (.vector (.symbol tag :: xs)) = .error t.unknown :=",
              "  EnumBoundary.unknown t codec outside xs",
              "theorem boundary_known (t : EnumBoundary.Target) (tag : ByteArray)",
              "    (inside : tag ∈ variantNames) (xs : List RuntimeVal) :",
              "    decodeBoundary t (.vector (.symbol tag :: xs)) =",
              "      .ok (codec.decode (.vector (.symbol tag :: xs))).toOption :=",
              "  EnumBoundary.known t codec inside xs"]
    return lines


def _numbered(name, variants, error):
    codes = [v["value"] for v in variants]
    require(all(v["args"] == [] for v in variants), "numbered enum cannot carry a payload")
    require(all(type(n) is int and 0 <= n < 2**32 for n in codes) and len(codes) == len(set(codes)),
            "expected unique u32 discriminants")
    base = "ValCodec.contractError" if error else "ValCodec.u32"
    lines = [f"inductive {name} where"]
    lines.extend(f"  | v_{v['name']}" for v in variants)
    lines += [f"namespace {name}", f"def number : {name} → UInt32"]
    lines.extend(f"  | .v_{v['name']} => {v['value']}" for v in variants)
    lines += [f"def parse (n : UInt32) : Except HostError {name} :="]
    lines.extend(f"  if n == {v['value']} then .ok .v_{v['name']} else" for v in variants)
    lines += ["  .error .unexpectedType", f"def codec : ValCodec {name} :=",
              f"  ValCodec.mkOfRoundtrip (fun x => {base}.encode (number x))",
              f"    (fun raw => ({base}.decode raw).bind parse) (by intro x; cases x <;> rfl)"]
    if error:
        lines += [f"theorem errorTag (x : {name}) : ∃ e, codec.encode x = .error e :=",
                  "  ValCodec.contractError_isError (number x)"]
    return lines


def _compile(decl, known):
    name = "T_" + _ident(decl["name"])
    kind = decl["kind"]
    if kind in ("struct", "tuple_struct"):
        lines = _record(name, decl, known)
    else:
        require(kind in ("enum", "int_enum", "error_enum"), "unknown declaration kind")
        variants = decl["variants"]
        names = [_ident(v["name"]) for v in variants]
        require(names and len(set(names)) == len(names) and all(len(n) <= 32 for n in names),
                "expected nonempty enum with distinct admitted symbols")
        lines = (_tags(name, variants, known) if kind == "enum" else
                 _numbered(name, variants, kind == "error_enum"))
    lines += [f"end {name}"]
    codec = _Codec(f"{name}.codec")
    if kind == "error_enum":
        codec = _Codec(codec.term, nonerror="", error=f"{name}.errorTag")
    return lines, codec


def _bind_codec(name, sections, names):
    sections.append(f"derive_soroban_codec {name}")
    sections.append(f"derive_soroban_word {name}")
    names.extend(f"SrblTypes.{name}_{law}"
                 for law in ("roundtrip", "injective", "decode_valid", "normalize_error", "word_export", "word_error"))


def _interface(functions, known, sections, names):
    # One set of proofs per distinct type. Keep a binding for each occurrence.
    reuse = {c.term: c.term for c in known.values() if c is not None}
    bindings, diagnostics = {}, []
    counts = Counter(fn["name"] for fn in functions)
    for fn in functions:
        name = fn["name"]
        try:
            _ident(name)
            require(counts[name] == 1, "duplicate endpoint")
            inputs = [p["type"] for p in fn["inputs"]]
            outputs = fn["outputs"]
            require(isinstance(outputs, list), "invalid results")
        except (CheckError, TypeError, KeyError) as exc:
            diagnostics.append(f"endpoint {name}: {exc}")
            continue
        for side, types in (("input", inputs), ("output", outputs or ["()"])):
            for i, ty in enumerate(types):
                position = f"{name}::{side}:{i}"
                try:
                    c = _type(ty, known)
                except (CheckError, KeyError, TypeError, IndexError, RecursionError) as exc:
                    diagnostics.append(f"{position}: {exc}")
                    continue
                if c.term not in reuse:
                    declaration = f"F_{name}.{side}_{i}"
                    sections.append(f"def {declaration} := {c.term}")
                    _bind_codec(declaration, sections, names)
                    reuse[c.term] = declaration
                bindings[position] = "SrblTypes." + reuse[c.term]
    return bindings, diagnostics


def plan(schema):
    """Render a type_compiler schema in dependency order, preserving every gap.

    The `codecs` and `abi_codecs` tables bind Rust names and endpoint slots to
    Lean declarations. Nothing earns proof credit until the caller checks the
    generated module and compares the full set of elaborated theorem hashes.
    """
    from .theorem_registry import dependency_commands

    diagnostics = list(schema["diagnostics"])
    decls = schema["types"]
    counts = Counter(d["name"] for d in decls)
    known, sections, names = dict.fromkeys(counts), [], []
    for decl in decls:
        name = decl["name"]
        try:
            require(counts[name] == 1 and name not in _SCALARS,
                    "ambiguous declaration")
            lines, codec = _compile(decl, known)
        except (CheckError, KeyError, TypeError, IndexError, RecursionError) as exc:
            diagnostics.append(f"{name}: {exc}")
            continue
        known[name] = codec
        sections.extend(lines)
        _bind_codec(codec.term, sections, names)
        if decl["kind"] == "enum":
            names.extend(f"SrblTypes.T_{name}.{law}" for law in _ENUM_LAWS)
        if decl["kind"] == "struct":
            sections.append(f"derive_soroban_struct T_{name}.fields")
            sections.append(f"derive_soroban_field_words T_{name}.fields")
            sections.append(f"derive_soroban_optional_record T_{name}.codec")
            names.append(f"SrblTypes.T_{name}.codec_optional_capacity")
            names.extend(f"SrblTypes.T_{name}.fields_{law}"
                         for law in ("dense_encode", "sparse_decode", "dense_sparse_roundtrip",
                                     "words_export", "words_scan"))
    abi_codecs, abi_diagnostics = _interface(schema.get("functions", []), known, sections, names)
    diagnostics.extend(abi_diagnostics)
    header = _HEADER
    if any("ValCodec.sdkMap" in line for line in sections):
        header += "import SorobanLean.SDK.CollectionCodecs\n"
    source = "\n".join([header, _PRELUDE, *sections, "end SrblTypes",
                        theorem_commands(names, True), dependency_commands(names),
                        "#assert_module_standard_axioms", ""])
    assumptions = list(_ASSUMPTIONS)
    if any(d.get("kind") == "enum" and known[d["name"]] is not None for d in decls):
        assumptions.append("Use decodeBoundary for top-level symbol-tagged enums. Unknown tags cause "
                           "Value.InvalidInput on native lookup and Value.MissingValue on Wasm lookup. "
                           "Payloads and nested codecs assume no inner host abort. Guest correspondence "
                           "requires the descriptor table to match the declared variants.")
    return dict(source=source, theorems=names,
                codecs={k: f"SrblTypes.{v.term}" for k, v in known.items() if v is not None},
                diagnostics=diagnostics, assumptions=assumptions,
                abi_codecs=abi_codecs, abi_diagnostics=abi_diagnostics)


def generate(schema):
    """Return Lean source, rejecting any generation or extraction gap."""
    report = plan(schema)
    require(not report["diagnostics"], "; ".join(report["diagnostics"]))
    return report["source"]
