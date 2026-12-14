"""Compose checked SDK conversion templates with the scanned contract codecs.

Each run regenerates the record and ABI models and the independent projections
in a single Lean module. Every reported equality is checked twice offline.
Template interpretation and production SDK/host correspondence remain open.
"""
import hashlib
from pathlib import Path

from . import codec_generator, codec_replay, trait_correspondence, type_compiler
from .evidence import fingerprint
from .execution import require, write_json
from .lean import theorem_commands
from .theorem_registry import dependency_commands

FORMAT = "srbl-codec-correspondence-v1"


def _validated(schema, expanded):
    require(expanded.strip() and hashlib.sha256(expanded.encode()).hexdigest() == schema.get("expanded_sha256"),
            "contract schema refers to a different expansion")
    declarations = type_compiler.expanded_types(expanded)["types"]
    matched = {}
    diagnostics = []
    for decl in schema["types"]:
        name = decl["name"]
        origin = decl.get("origins", {}).get("expanded")
        if not origin:
            diagnostics.append(f"{name}: no expanded declaration in the contract schema")
            continue
        supplied = {k: decl[k] for k in ("name", "kind", "fields", "variants") if k in decl}
        candidate = {**supplied, **origin}
        require(declarations.count(candidate) == 1, f"{name}: changed or ambiguous expanded type")
        qualified = "::".join(filter(None, (origin.get("module"), name)))
        require(qualified not in matched, f"{qualified}: duplicate expanded declaration")
        matched[qualified] = decl
    return matched, diagnostics


def _composed(record, decl, known):
    """Use concrete encode/decode equalities to transfer the model laws."""
    namespace = record["theorems"][0].rsplit(".", 1)[0]
    name = "T_" + decl["name"]
    kind = decl["kind"]
    args = [codec_generator._type(t, known).term
            for field in decl.get("fields", decl.get("variants"))
            for t in (field["args"] if "args" in field else [field["type"]])]
    codecs = " ".join(args)
    encoded = "encode x"
    rewrite = "rw [concrete_decode, concrete_encode]"
    if kind == "struct":
        values = codec_generator._product([f"x.f_{f['name']}" for f in decl["fields"]])
        payload = f"(encode {codecs} {values})"
        encoded = f"RuntimeVal.map (StructFields.symbols {payload})"
        fields = ", ".join(codec_generator._projections(len(args)))
        decoded = f"(decode {codecs} {payload}).map (fun p => (⟨{fields}⟩ : {name}))"
        rewrite = f"rw [concrete_decode {payload} (by simp [encode, keys, values] <;> decide), concrete_encode]"
    elif kind == "enum":
        encoded = f"encode {codecs} (toProjected x)"
        decoded = f"(decode {codecs} ({encoded})).map toModel"
    elif kind == "tuple_struct":
        decoded = "decode " + " ".join(f"({t}.encode x.f_{i})" for i, t in enumerate(args))
        rewrite = f"rw [concrete_decode]\n  exact (congrArg {name}.codec.decode (concrete_encode x)).trans ({name}.codec.roundtrip x)"
    else:
        decoded = "decode (encode x)"
    finish = "" if kind == "tuple_struct" else f"\n  exact {name}.codec.roundtrip x"
    return f"""
namespace {namespace}
theorem concrete_roundtrip (x : {name}) :
    {decoded} = .ok x := by
  {rewrite}{finish}

theorem concrete_injective : Function.Injective (fun x : {name} => {encoded}) := by
  intro x y h
  exact {name}.codec.injective ((concrete_encode x).symm.trans (h.trans (concrete_encode y)))
end {namespace}
"""


def _nested(records, schema):
    """Bind each concrete projection to its transitive custom conversion dependencies."""
    by_name = {r["rust_type"].split("::")[-1]: r for r in records if r.get("declaration_sha256")}
    require(len(by_name) == sum(bool(r.get("declaration_sha256")) for r in records),
            "ambiguous nested conversion names")
    checked, diagnostics = {}, []
    for decl in schema["types"]:
        row = by_name.get(decl["name"])
        if row is None:
            continue
        members = decl.get("fields", decl.get("variants"))
        deps = sorted({dep for member in members
                       for ty in (member["args"] if "args" in member else [member["type"]])
                       for dep in type_compiler._dependencies(ty)})
        require(deps == decl["dependencies"], "different nested conversion dependencies")
        if deps:
            row["nested_conversions"] = {name: checked.get(name) for name in deps}
            missing = [name for name in deps if name not in checked]
            if missing:
                diagnostics.append(f"{row['rust_type']}: unresolved nested conversions {', '.join(missing)}")
                continue
        if row.get("typed_signatures") != "open":
            checked[decl["name"]] = fingerprint({
                name: row.get(name) for name in ("rust_type", "declaration_sha256", "implementations",
                                                "typed_conversions", "nested_conversions")})
    return diagnostics


def plan(schema, expanded):
    """Build only from matched expansion bodies and the exact schema under replay."""
    matched, gaps = _validated(schema, expanded)
    result = trait_correspondence.plan(schema, expanded)
    model = codec_generator.plan(schema)
    require(result["codecs"] == model["codecs"] and result["model_theorems"] == model["theorems"]
            and result["source"].startswith(model["source"]), "trait projection used a different codec model")
    known = dict.fromkeys(d["name"] for d in schema["types"])
    for decl in schema["types"]:
        if decl["name"] in model["codecs"]:
            known[decl["name"]] = codec_generator._compile(decl, known)[1]
    laws_source, names = [], []
    for record in result["records"]:
        key = record["rust_type"]
        decl = matched.pop(key, None)
        if not decl or not record.get("codec"):
            gaps.append(f"{key}: no unique concrete projection for this declaration")
            continue
        require(record["codec"] == model["codecs"].get(decl["name"]), "projection codec mismatch")
        require(record["kind"] == decl["kind"] and all(record.get(k) == decl.get(k)
                for k in ("fields", "variants")), "projection layout mismatch")
        laws = {name.rsplit(".", 1)[-1] for name in record["theorems"]}
        require({"concrete_encode", "concrete_decode"} <= laws, "missing concrete codec equality")
        record["declaration_sha256"] = fingerprint(decl)
        laws_source.append(_composed(record, decl, known))
        namespace = record["theorems"][0].rsplit(".", 1)[0]
        derived = [f"{namespace}.concrete_{law}" for law in ("roundtrip", "injective")]
        record["theorems"].extend(derived)
        names.extend(derived)
    if names:
        result["theorems"].extend(names)
        result["source"] = "\n".join([result["source"], *laws_source, theorem_commands(names, True),
                                        dependency_commands(names), "#assert_module_standard_axioms", ""])
    gaps.extend(f"{name}: conversion implementation unresolved" for name in sorted(matched))
    gaps.extend(_nested(result["records"], schema))
    result["diagnostics"] = list(dict.fromkeys([*result["diagnostics"], *gaps]))
    return result


def _link_mir(records, expanded, macro):
    """Match concrete compiler signatures. Body semantics stay open at this boundary."""
    from . import macro_resolution

    unsigned = {k: v for k, v in macro.items() if k != "sha256"}
    require(macro.get("status") == "captured" and macro_resolution.fingerprint(unsigned) == macro.get("sha256")
            and macro["expanded_sha256"] == hashlib.sha256(expanded.encode()).hexdigest()
            and macro_resolution.implementations(expanded) == macro["implementations"],
            "inconsistent compiler evidence for codec projection")
    typed = macro["typed_conversions"]
    unmatched = set(range(len(typed)))
    diagnostics = []
    for row in records:
        name = row["rust_type"]
        val = "soroban_sdk::Val"
        parts = {"decode": (val, name), "encode": (name, val), "borrow": ("&" + name, val)}
        found = {}
        for direction, (src, dst) in parts.items():
            selected = [i for i, t in enumerate(typed) if t["method"] == "try_from_val"
                        and t["arguments"] == f"_1: &Env, _2: &{src}"
                        and t["result"] == f"core::result::Result<{dst}, ConversionError>"]
            if len(selected) != 1 or selected[0] not in unmatched:
                diagnostics.append(f"{name}: no unique typed {direction} conversion")
                continue
            index, = selected
            unmatched.remove(index)
            found[direction] = typed[index]
        locations = {(t["file"], tuple(t["start"]), tuple(t["end"])) for t in found.values()}
        if len(locations) > 1:
            diagnostics.append(f"{name}: inconsistent compiler source spans for conversion implementations")
        row["typed_conversions"] = found
        row["typed_signatures"] = "matched" if len(found) == 3 and len(locations) == 1 else "open"
    diagnostics.extend(f"{typed[i]['file']}:{typed[i]['start'][0]}: unmatched typed {typed[i]['method']}"
                       for i in sorted(unmatched))
    return diagnostics


def replay(schema: dict, expanded: str, library: Path, out: Path, *, expected=None, macro=None):
    """Rebuild and compare the combined theorem types and transitive Lean dependencies."""
    inputs = fingerprint(schema)
    projection = plan(schema, expanded)
    macro_pin = fingerprint(macro)
    links = {} if macro is None else dict(macro_sha256=macro["sha256"], typed_mir_sha256=macro["mir_sha256"])
    result = codec_replay._replay(schema, library, out, expected=expected,
                                  generator=lambda current: plan(current, expanded),
                                  scope="conditional_codec_projection")
    require(result["schema_sha256"] == inputs == fingerprint(schema)
            and projection == plan(schema, expanded), "codec correspondence inputs changed")
    statements = result["statements"]
    records = projection["records"]
    if macro is not None:
        require(fingerprint(macro) == macro_pin, "compiler receipt changed during codec replay")
        result["diagnostics"].extend(_link_mir(records, expanded, macro))
        result["diagnostics"] = list(dict.fromkeys([*result["diagnostics"], *_nested(records, schema)]))
    for row in records:
        row["statements"] = {name: statements[name] for name in row["theorems"]}
        row["status"] = ("conditional" if row.get("declaration_sha256") and row.get("typed_signatures") != "open"
                         and all(row.get("nested_conversions", {}).values()) else "open")
    complete = bool(records) and all(row["status"] == "conditional" for row in records)
    complete = complete and result["status"] == "replayed" and not projection["unresolved"] and not result["diagnostics"]
    result.update(**links, format=FORMAT, status="conditional" if complete else "open", records=records,
                  expanded_sha256=schema["expanded_sha256"], wasm_sha256=schema.get("wasm_sha256"),
                  unresolved=projection["unresolved"], source_correspondence="open",
                  model_statements={n: statements[n] for n in projection["model_theorems"]})
    write_json(out / "report.json", result)
    return result
