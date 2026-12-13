"""Checked projections of expanded Soroban SDK conversion implementations.

Match whole rustc-expanded trait impls, not just signatures. The proof
covers decoded symbol maps, with field operations supplied by ValCodec.
The template translation, Rust resolution, host calls and effects still
require separate correspondence. Never count this as an extracted source
proof or a production host certificate.
"""

from hashlib import sha256
import os
from pathlib import Path
import subprocess

from .execution import CheckError, digest, require, run, write_json
from .infer import _IDENT, _spans
from .lean import statement_hashes, theorem_commands


def _tokens(text):
    # Preserve the exact contents of literals, including field symbols.
    return tuple(text[i:j] for _, i, j in _spans(text))


def _impl(name, direction, body, inline=False):
    source, target = {
        "decode": ("soroban_sdk::Val", name),
        "encode": (name, "soroban_sdk::Val"),
        "borrow": ("&" + name, "soroban_sdk::Val"),
    }[direction]
    inline = "#[inline(always)]" if inline else ""
    return f"""
impl soroban_sdk::TryFromVal<soroban_sdk::Env, {source}> for {target} {{
    type Error = soroban_sdk::ConversionError;
    {inline}
    fn try_from_val(env: &soroban_sdk::Env, val: &{source})
        -> Result<Self, soroban_sdk::ConversionError> {{
        {body}
    }}
}}"""


def _borrow(name):
    return _impl(name, "borrow", f"""
        <_ as soroban_sdk::TryFromVal<soroban_sdk::Env, {name}>>::try_from_val(env, *val)""", inline=True)


def _templates(name, fields):
    """Complete SDK 30 sparse-map template. No opaque statements allowed."""
    count = f"{len(fields)}usize"
    symbols = ", ".join(f'"{field}"' for field in fields)
    keys = f"const KEYS: [&'static str; {count}] = [{symbols}];"
    reads = "".join(
        f"{f}: vals[{i}].try_into_val(env).map_err(|_| soroban_sdk::ConversionError)?,"
        for i, f in enumerate(fields))
    writes = ", ".join(
        f"(&val.{f}).try_into_val(env).map_err(|_| ConversionError)?" for f in fields)
    return {
        "decode": _impl(name, "decode", f"""
        use soroban_sdk::{{TryIntoVal, EnvBase, ConversionError, Val, MapObject,}};
        {keys}
        let mut vals: [Val; {count}] = [Val::VOID.to_val(); {count}];
        let map: MapObject = val.try_into().map_err(|_| ConversionError)?;
        env.sparse_map_unpack_to_slice(map, &KEYS, &mut vals).map_err(|_| ConversionError)?;
        Ok(Self {{ {reads} }})"""),
        "encode": _impl(name, "encode", f"""
        use soroban_sdk::{{TryIntoVal, EnvBase, ConversionError, Val}};
        {keys}
        let vals: [Val; {count}] = [{writes}];
        Ok(env.map_new_from_slices(&KEYS, &vals).map_err(|_| ConversionError)?.into())"""),
        "borrow": _borrow(name),
    }


def _enum_templates(name, variants):
    """Match symbol-index dispatch, argument counts and variant order exactly."""
    tags, reads, writes = [], [], []
    for i, variant in enumerate(variants):
        tag = variant["name"]
        n = len(variant["args"])
        tags.append(f'"{tag}"')
        arity = f"{n}usize" if n else "0"
        read = "iter.next().ok_or(soroban_sdk::ConversionError)??.try_into_val(env)?"
        fields = "(" + ", ".join([read] * n) + ")" if n else ""
        reads.append(f"""{i} => {{
            if iter.len() > {arity} {{ return Err(soroban_sdk::ConversionError); }}
            Self::{tag}{fields}
        }}""")
        bindings = "(" + ", ".join(f"ref value{j}" for j in range(n)) + ")" if n else ""
        vals = [f'soroban_sdk::Symbol::try_from_val(env, &"{tag}")?.to_val()']
        vals.extend(f"value{j}.try_into_val(env)?" for j in range(n))
        tuple_types = ", ".join(["soroban_sdk::Val"] * (1+n)) + ("" if n else ",")
        tuple_expr = ", ".join(vals) + ("" if n else ",")
        writes.append(f"""{name}::{tag}{bindings} => {{
            let tup: ({tuple_types}) = ({tuple_expr});
            tup.try_into_val(env).map_err(Into::into)
        }}""")
    return {
        "decode": _impl(name, "decode", f"""
        use soroban_sdk::{{EnvBase, TryIntoVal, TryFromVal}};
        const CASES: &'static [&'static str] = &[{', '.join(tags)}];
        let vec: soroban_sdk::Vec<soroban_sdk::Val> = val.try_into_val(env)?;
        let mut iter = vec.try_iter();
        let discriminant: soroban_sdk::Symbol =
            iter.next().ok_or(soroban_sdk::ConversionError)??.try_into_val(env)
                .map_err(|_| soroban_sdk::ConversionError)?;
        Ok(match u32::from(env.symbol_index_in_strs(discriminant.to_symbol_val(), CASES)?) as usize {{
            {' '.join(reads)}
            _ => Err(soroban_sdk::ConversionError {{}})?,
        }})""", inline=True),
        "encode": _impl(name, "encode", f"""
        use soroban_sdk::{{TryIntoVal, TryFromVal}};
        match val {{ {' '.join(writes)} }}""", inline=True),
        "borrow": _borrow(name),
    }


def _enum_proof(variants, namespace):
    """Flat symbol-tagged tuples, with independent index dispatch on decode."""
    count = sum(len(v["args"]) for v in variants)
    types = " ".join(f"A{i}" for i in range(count))
    codecs = " ".join(f"(c{i} : ValCodec A{i})" for i in range(count))
    params = f"variable {{{types} : Type}} {codecs}" if count else ""
    ty = f"(arg {types})" if count else "arg"
    binders = f"({types} : Type)" if count else ""
    args = " ".join(f"c{i}" for i in range(count))
    tags, names, tests, arg_types, payloads, encodings, decodings = [], [], [], [], [], [], []
    offset = 0
    for i, variant in enumerate(variants):
        tag, n = variant["name"], len(variant["args"])
        require(_IDENT.fullmatch(tag), "unsupported variant tag")
        tags.append(f"  | t{i}")
        names.append(f'  | .t{i} => "{tag}"')
        tests.append(f'  if raw = "{tag}".toUTF8 then some .t{i} else')
        indices = range(offset, offset+n)
        typ = " × ".join([*(f"A{j}" for j in indices), "Unit"])
        arg_types.append(f"  | .t{i} => {typ}")
        payload = "VariantArgs.empty"
        for j in reversed(indices):
            payload = f"(VariantArgs.cons c{j} {payload})"
        payloads.append(f"  | .t{i} => {payload}")
        vals = [f'.symbol "{tag}".toUTF8']
        vals.extend(f"c{j}.encode x{'.2' * (j-offset)}.1" for j in indices)
        encodings.append(f"  | ⟨.t{i}, {'x' if n else '_'}⟩ => .vector [{', '.join(vals)}]")
        decodings.append(f'    if raw = "{tag}".toUTF8 then\n'
                         f'      ({payload}.decode xs).map (Sigma.mk (β := {ty}) Tag.t{i}) else')
        offset += n
    newline = "\n"
    return f"""
namespace {namespace}
inductive Tag where
{newline.join(tags)}
  deriving DecidableEq

def name : Tag → String
{newline.join(names)}

def parse (raw : ByteArray) : Option Tag :=
{newline.join(tests)} none

def tags : VariantTags Tag := ⟨name, parse, by intro i; cases i <;> decide⟩
{params}
def arg {binders} : Tag → Type
{newline.join(arg_types)}

def payload : ∀ i, VariantArgs ({ty} i)
{newline.join(payloads)}

def encode : Sigma {ty} → RuntimeVal
{newline.join(encodings)}

def decode : RuntimeVal → Except HostError (Sigma {ty})
  | .vector (.symbol raw :: xs) =>
{newline.join(decodings)}
    .error HostError.unexpectedType
  | _ => .error HostError.unexpectedType

theorem encoding (x : Sigma {ty}) :
    encode {args} x = (ValCodec.taggedEnum tags (payload {args})).encode x := by
  obtain ⟨i,x⟩ := x
  cases i <;> rfl

theorem decoding (v : RuntimeVal) :
    decode {args} v = (ValCodec.taggedEnum tags (payload {args})).decode v := by
  cases v <;> try rfl
  rename_i xs
  cases xs with
  | nil => rfl
  | cons head tail =>
    cases head <;> try rfl
    simp only [decode, ValCodec.taggedEnum, ValCodec.mkOfRoundtrip, tags, parse]
    repeat' first | rfl | split

theorem roundtrip (x : Sigma {ty}) : decode {args} (encode {args} x) = .ok x := by
  rw [decoding, encoding]
  exact (ValCodec.taggedEnum tags (payload {args})).roundtrip x

theorem injective : Function.Injective (encode {args}) := by
  intro x y h
  have eq := congrArg (decode {args}) h
  rw [roundtrip, roundtrip] at eq
  exact Except.ok.inj eq
end {namespace}
"""


def _tuple_templates(name, fields):
    size = f"{len(fields)}usize"
    reads = "".join(f"{i}: vals[{i}].try_into_val(env).map_err(|_| ConversionError)?," for i in fields)
    writes = ", ".join(f"(&val.{i}).try_into_val(env).map_err(|_| ConversionError)?" for i in fields)
    return {
        "decode": _impl(name, "decode", f"""
        use soroban_sdk::{{TryIntoVal, EnvBase, ConversionError, VecObject, Val,}};
        let vec: VecObject = (*val).try_into().map_err(|_| ConversionError)?;
        let mut vals: [Val; {size}] = [Val::VOID.to_val(); {size}];
        env.vec_unpack_to_slice(vec, &mut vals).map_err(|_| ConversionError)?;
        Ok(Self {{ {reads} }})""", inline=True),
        "encode": _impl(name, "encode", f"""
        use soroban_sdk::{{TryIntoVal, EnvBase, ConversionError, Val}};
        let vals: [Val; {size}] = [{writes}];
        Ok(env.vec_new_from_slice(&vals).map_err(|_| ConversionError)?.into())""", inline=True),
        "borrow": _borrow(name),
    }


def _numeric_templates(name, variants, error):
    reads = " ".join(f"{v['value']}u32 => Self::{v['name']}," for v in variants)
    if not error:
        writes = " ".join(f"{name}::{v['name']} => {v['value']}u32.into()," for v in variants)
        return {
            "decode": _impl(name, "decode", f"""
            use soroban_sdk::TryIntoVal;
            let discriminant: u32 = val.try_into_val(env)?;
            Ok(match discriminant {{ {reads} _ => Err(soroban_sdk::ConversionError {{}})?, }})""",
                            inline=True),
            "encode": _impl(name, "encode", f"Ok(match val {{ {writes} }})", inline=True),
            "borrow": _borrow(name),
        }
    # The contract-error implementation delegates to From and TryFrom.
    # Do not accept the wrappers without their concrete discriminant logic.
    writes = " ".join(f"{name}::{v['name']} => soroban_sdk::Error::from_contract_error({v['value']}u32),"
                      for v in variants)
    return {
        "decode": _impl(name, "decode", """
        use soroban_sdk::TryIntoVal;
        let error: soroban_sdk::Error = val.try_into_val(env)?;
        error.try_into().map_err(|_| soroban_sdk::ConversionError)""", inline=True),
        "encode": _impl(name, "encode", """
        let error: soroban_sdk::Error = val.into();
        Ok(error.into())""", inline=True),
        "error_parse": f"""impl TryFrom<soroban_sdk::Error> for {name} {{
            type Error = soroban_sdk::Error;
            #[inline(always)]
            fn try_from(error: soroban_sdk::Error) -> Result<Self, soroban_sdk::Error> {{
                if error.is_type(soroban_sdk::xdr::ScErrorType::Contract) {{
                    let discriminant = error.get_code();
                    Ok(match discriminant {{ {reads} _ => return Err(error), }})
                }} else {{ Err(error) }}
            }}
        }}""",
        "error_parse_ref": f"""impl TryFrom<&soroban_sdk::Error> for {name} {{
            type Error = soroban_sdk::Error;
            #[inline(always)]
            fn try_from(error: &soroban_sdk::Error) -> Result<Self, soroban_sdk::Error> {{
                <_ as TryFrom<soroban_sdk::Error>>::try_from(*error)
            }}
        }}""",
        "error_pack_owned": f"""impl From<{name}> for soroban_sdk::Error {{
            #[inline(always)]
            fn from(val: {name}) -> soroban_sdk::Error {{ <_ as From<&{name}>>::from(&val) }}
        }}""",
        "error_pack": f"""impl From<&{name}> for soroban_sdk::Error {{
            #[inline(always)]
            fn from(val: &{name}) -> soroban_sdk::Error {{ match val {{ {writes} }} }}
        }}""",
        "borrow": _borrow(name),
    }


def _direct(decl, known, namespace):
    """Concrete tuple or numbered variant projection, including the error discriminant."""
    from .codec_generator import _type

    name = "T_" + decl["name"]
    lines = [f"namespace {namespace}"]
    if decl["kind"] == "tuple_struct":
        terms = [_type(f["type"], known).term for f in decl["fields"]]
        values = ", ".join(f"{t}.encode x.f_{i}" for i, t in enumerate(terms))
        args = [f"v{i}" for i in range(len(terms))]
        args_list = ", ".join(args)
        result = ", ".join(f"x{i}" for i in range(len(terms)))
        lines += [f"def encode (x : {name}) : RuntimeVal := .vector [{values}]",
                  f"def decode ({' '.join(args)} : RuntimeVal) : Except HostError {name} := do"]
        lines.extend(f"  let x{i} ← {t}.decode v{i}" for i, t in enumerate(terms))
        lines += [f"  return ⟨{result}⟩",
                  f"theorem concrete_encode (x : {name}) : encode x = {name}.codec.encode x := by rfl",
                  f"theorem concrete_decode ({' '.join(args)} : RuntimeVal) :",
                  f"    decode {' '.join(args)} = {name}.codec.decode (.vector [{args_list}]) := by",
                  f"  simp only [decode, {name}.codec, ValCodec.iso, ValCodec.mkOfRoundtrip, tupleCodec,",
                  "    VariantArgs.cons, VariantArgs.empty, Except.map, Bind.bind, Except.bind,",
                  "    Pure.pure, Except.pure]"]
        lines.extend(f"  cases {t}.decode v{i} <;> try rfl" for i, t in enumerate(terms))
    else:
        codec = "ValCodec.contractError" if decl["kind"] == "error_enum" else "ValCodec.u32"
        lines += [f"def encode : {name} → RuntimeVal"]
        lines.extend(f"  | .v_{v['name']} => {codec}.encode {v['value']}" for v in decl["variants"])
        lines += [f"def parse (n : UInt32) : Except HostError {name} :="]
        lines.extend(f"  if n == {v['value']} then .ok .v_{v['name']} else" for v in decl["variants"])
        lines += ["  .error .unexpectedType",
                  f"def decode (v : RuntimeVal) := ({codec}.decode v).bind parse",
                  f"theorem concrete_encode (x : {name}) : encode x = {name}.codec.encode x := by cases x <;> rfl",
                  f"theorem concrete_decode (v : RuntimeVal) : decode v = {name}.codec.decode v := by rfl"]
    lines.append(f"end {namespace}")
    return "\n".join(lines)


def _hash(text):
    return sha256(text.encode()).hexdigest()


def analyze(expanded: str) -> dict:
    """Identify exact expanded bodies for a conditional Lean projection."""
    from .macro_resolution import implementations
    from .type_compiler import expanded_types

    inventory = expanded_types(expanded)
    conversions = ("TryFromVal", "TryIntoVal", "IntoVal", "FromVal")
    rows = [r for r in implementations(expanded) if r["trait"] in conversions or
            r["trait"] in ("From", "TryFrom") and "soroban_sdk::Error" in r["header"]]
    bodies = {}
    for row in rows:
        source = expanded[row["start"]:row["end"]]
        require(_hash(source) == row["sha256"], "conversion implementation digest mismatch")
        bodies.setdefault((row["module"], _tokens(source)), []).append(row)
    records, used = [], set()
    for decl in inventory["types"]:
        name, module, kind = decl["name"], decl["module"], decl["kind"]
        layout = "fields" if kind in ("struct", "tuple_struct") else "variants"
        keys = [field["name"] for field in decl[layout]]
        if not (_IDENT.fullmatch(name) and keys and len(set(keys)) == len(keys)):
            continue
        if kind == "tuple_struct" and keys == [str(i) for i in range(len(keys))]:
            templates = _tuple_templates(name, keys)
        elif not all(_IDENT.fullmatch(k) and len(k) <= 30 for k in keys):
            continue
        elif kind == "struct":
            templates = _templates(name, keys)
        elif kind == "enum":
            templates = _enum_templates(name, decl["variants"])
        elif kind in ("int_enum", "error_enum"):
            templates = _numeric_templates(name, decl["variants"], kind == "error_enum")
        else:
            continue
        matches = {}
        for direction, body in templates.items():
            candidates = bodies.get((module, _tokens(body)), [])
            if len(candidates) == 1:
                matches[direction] = candidates[0]
        if len(matches) != len(templates):
            continue
        used.update(row["start"] for row in matches.values())
        records.append(dict(rust_type="::".join(filter(None, (module, name))),
                            kind=decl["kind"], implementations=matches, status="matched", **{layout: decl[layout]}))
    unresolved = [dict(row, reason="no complete matching expanded conversion template")
                  for row in rows if row["start"] not in used]
    return dict(expanded_sha256=_hash(expanded), records=records, unresolved=unresolved,
                diagnostics=inventory["diagnostics"], status="open",
                source_correspondence="open", host_correspondence="open",
                assumptions=[
                    "The matched Rust template translates faithfully to the generated projection.",
                    "Each resolved field conversion implements its supplied ValCodec.",
                    "Host calls succeed on admitted sorted symbol maps and tagged vectors with sufficient resources.",
                    "Tuple decoders receive the exact field count after successful vector unpacking.",
                    "Field errors are observed as conversion failure, without host error identity.",
                ])


def _proof(keys, namespace):
    """Compile the checked field/slice operations independently of StructFields."""
    require(keys and all(_IDENT.fullmatch(k) for k in keys), "unsupported field symbols")
    indices = range(len(keys))
    types = " ".join(f"A{i}" for i in indices)
    codecs = " ".join(f"(c{i} : ValCodec A{i})" for i in indices)
    args = " ".join(f"c{i}" for i in indices)
    pair = " × ".join([*(f"A{i}" for i in indices), "Unit"])
    schema = ".empty"
    for i in reversed(indices):
        schema = f'.field "{keys[i]}" c{i} ({schema})'
    symbols = ", ".join(f'"{k}"' for k in keys)
    values = ", ".join(f"c{i}.encode x{'.2' * i}.1" for i in indices)
    steps = "\n".join(f"  let v{i} ← c{i}.decode (vals[{i}]?.getD .void)" for i in indices)
    result = ", ".join([*(f"v{i}" for i in indices), "()"])
    monad = ", bind_assoc, pure_bind" if len(keys) > 1 else ""
    return f"""
namespace {namespace}
variable {{{types} : Type}} {codecs}

def schema : StructFields ({pair}) := {schema}
def keys : List String := [{symbols}]
def values (x : {pair}) : List RuntimeVal := [{values}]
def encode (x : {pair}) : SparseScan.Fields := keys.zip (values {args} x)
def decode (m : SparseScan.Fields) : Except HostError ({pair}) := do
  let vals := SparseScan.scan keys m
{steps}
  return ({result})

theorem encoding (x : {pair}) :
    StructFields.symbols (encode {args} x) = (schema {args}).encode x := by rfl

theorem decoding (m : SparseScan.Fields) (sorted : m.Pairwise (fun a b => a.1 < b.1)) :
    decode {args} m = (schema {args}).decode (StructFields.symbols m) := by
  unfold decode
  rw [SparseScan.correct keys m (by decide) sorted]
  simp only [schema, StructFields.decode, StructFields.read_symbols{monad}]
  rfl

theorem roundtrip (x : {pair}) : decode {args} (encode {args} x) = .ok x := by
  rw [decoding {args} _ (by simp [encode, keys, values] <;> decide), encoding]
  exact StructFields.roundtrip _ (by change (keys.map String.toUTF8).Nodup; decide) x

theorem injective : Function.Injective (encode {args}) := by
  intro x y h
  have eq := congrArg (decode {args}) h
  rw [roundtrip, roundtrip] at eq
  exact Except.ok.inj eq
end {namespace}
"""


def _concrete(decl, known, namespace):
    """Specialize the checked projections to the contract's generated codec."""
    from .codec_generator import _args, _product, _projections, _type

    name = "T_" + decl["name"]
    if decl["kind"] == "struct":
        fields = decl["fields"]
        codecs = " ".join(_type(f["type"], known).term for f in fields)
        values = _product([f"x.f_{f['name']}" for f in fields])
        result = ", ".join(_projections(len(fields)))
        return f"""
namespace {namespace}
theorem concrete_encode (x : {name}) :
    RuntimeVal.map (StructFields.symbols (encode {codecs} {values})) =
      {name}.codec.encode x := by rfl

theorem concrete_decode (m : SparseScan.Fields) (sorted : m.Pairwise (fun a b => a.1 < b.1)) :
    (decode {codecs} m).map (fun p => (⟨{result}⟩ : {name})) =
      {name}.codec.decode (.map (StructFields.symbols m)) := by
  rw [decoding {codecs} _ sorted]
  rfl
end {namespace}
"""
    expressions, forward, backward, cases = [], [], [], []
    for i, variant in enumerate(decl["variants"]):
        tag = variant["name"]
        codecs = [_type(t, known) for t in variant["args"]]
        expressions.extend(c.term for c in codecs)
        variables = [f"x{j}" for j in range(len(codecs))]
        forward.append(f"  | .v_{tag} {' '.join(variables)} => ⟨.t{i}, {_product(variables)}⟩")
        projected = " ".join(_projections(len(codecs)))
        backward.append(f"  | ⟨.t{i}, {'p' if codecs else '_'}⟩ => .v_{tag} {projected}".rstrip())
        cases.extend(["    split", f"    · simp only [{name}.args]",
                      f"      cases {_args(codecs)}.decode tail <;> rfl"])
    params = " ".join(f"(Domain {e})" for e in expressions)
    args = " ".join(expressions)
    newline = "\n"
    return f"""
namespace {namespace}
def toProjected : {name} → Sigma (arg {params})
{newline.join(forward)}

def toModel : Sigma (arg {params}) → {name}
{newline.join(backward)}

theorem concrete_encode (x : {name}) :
    encode {args} (toProjected x) = {name}.codec.encode x := by cases x <;> rfl

theorem concrete_decode (v : RuntimeVal) :
    (decode {args} v).map toModel = {name}.codec.decode v := by
  cases v <;> try rfl
  rename_i xs
  cases xs with
  | nil => rfl
  | cons head tail =>
    cases head <;> try rfl
    simp only [decode, {name}.codec, ValCodec.iso, ValCodec.mkOfRoundtrip,
               ValCodec.taggedEnum, {name}.tags, beq_iff_eq]
{newline.join(cases)}
    rfl
end {namespace}
"""


def plan(schema: dict, expanded: str) -> dict:
    """Emit a single audited module for both concrete codecs and matched projections."""
    from . import codec_generator
    from .theorem_registry import dependency_commands

    result = analyze(expanded)
    require(schema["expanded_sha256"] == result["expanded_sha256"], "changed trait input")
    model = codec_generator.plan(schema)
    known = dict.fromkeys(d["name"] for d in schema["types"])
    for decl in schema["types"]:
        if decl["name"] in model["codecs"]:
            known[decl["name"]] = codec_generator._compile(decl, known)[1]
    result["assumptions"].extend(model["assumptions"])
    result["diagnostics"] = list(dict.fromkeys([*result["diagnostics"], *model["diagnostics"]]))
    source = [model["source"], "open SrblTypes SorobanLean.Host SorobanLean.SDK.StorageCodecs"]
    names = []
    layouts = {d["name"]: d for d in schema["types"]}
    for i, record in enumerate(result["records"]):
        namespace = f"TraitProjection.Record{i}"
        if record["kind"] == "struct":
            source.append(_proof([f["name"] for f in record["fields"]], namespace))
        elif record["kind"] == "enum":
            source.append(_enum_proof(record["variants"], namespace))
        generic = record["kind"] in ("struct", "enum")
        record["theorems"] = [f"{namespace}.{n}" for n in
                              ("encoding", "decoding", "roundtrip", "injective")] if generic else []
        name = record["rust_type"].split("::")[-1]
        if name in model["codecs"]:
            layout = "fields" if "fields" in record else "variants"
            require(layouts[name]["kind"] == record["kind"] and layouts[name][layout] == record[layout],
                    f"{name}: mismatched codec declaration")
            specialize = _concrete if generic else _direct
            source.append(specialize(dict(record, name=name), known, namespace))
            record["codec"] = model["codecs"][name]
            record["theorems"].extend(f"{namespace}.{n}" for n in ("concrete_encode", "concrete_decode"))
        else:
            result["diagnostics"].append(f"{name}: no unambiguous resolved concrete field codecs")
        names.extend(record["theorems"])
    source.extend((theorem_commands(names, True), dependency_commands(names), "#assert_module_standard_axioms", ""))
    return dict(result, source="\n".join(source), theorems=[*model["theorems"], *names],
                model_theorems=model["theorems"], codecs=model["codecs"], abi_codecs=model["abi_codecs"])


def check(expanded: str, root: Path, out: Path) -> dict:
    """Regenerate and recheck in a fresh directory. No cached proof is trusted."""
    from . import type_compiler

    out = out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    transcript = out / "expanded.rs"
    transcript.write_bytes(expanded.encode())
    schema = type_compiler.compile_schema([], expanded=transcript)
    result = plan(schema, expanded)
    source = result.pop("source")
    if result["records"] and result["theorems"]:
        proof = out / "TraitProjection.lean"
        log = out / "TraitProjection.log"
        proof.write_text(source)
        result["proof_sha256"] = digest(proof)
        try:
            # Keep the module name stable across output directories and targets.
            run(["lake", "env", "lean", "-R", out, proof], root, log, timeout=300,
                env=dict(os.environ, LEAN_NUM_THREADS="1"))
            require(digest(proof) == result["proof_sha256"], "changed trait projection")
            pins = statement_hashes(log, result["theorems"])
            result["model_statements"] = {n: pins[n] for n in result["model_theorems"]}
            for record in result["records"]:
                record.update(status="conditional" if record["theorems"] else "open",
                              statements={n: pins[n] for n in record["theorems"]})
            if not result["unresolved"] and not result["diagnostics"]:
                result["status"] = "conditional"
        except (CheckError, OSError, subprocess.SubprocessError) as error:
            result["diagnostics"].append(str(error))
    write_json(out / "report.json", result)
    return result
