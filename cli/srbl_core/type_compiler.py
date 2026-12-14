"""Contract type descriptions for the checked SDK codec generator.

Read declarations from actual compiled interfaces, SDK-expanded Rust, and
literal contracttype/contracterror declarations in the crate module graph.
The ABI can omit storage-only types. Keep the three origins distinct and
quarantine conflicting layouts. No syntax match establishes correspondence.
"""

from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re

from .evidence import fingerprint
from .execution import CheckError, digest, require, run
from .infer import _CLOSE, _IDENT, _Unsupported, _spans
from .project import cargo_metadata, contract_targets
from .source_resolution import _Package


_SCALARS = "Val bool u32 i32 u64 i64 Timepoint Duration u128 i128 U256 I256 Bytes String Symbol Address"
_ABI_NAMES = {s.lower(): s for s in _SCALARS.split()} | {
    "muxed_address": "MuxedAddress", "void": "()", "error": "soroban_sdk::Error"}
_ARITY = {"Option": 1, "Result": 2, "Vec": 1, "Map": 2}
_ATTRS = {"contracttype", "contracterror"}


def _name(value):
    require(isinstance(value, str), "expected an identifier")
    name = value.removeprefix("r#")
    require(_IDENT.fullmatch(name) and name != "_", f"unsupported name {value!r}")
    return name


def _number(text):
    literal = text.replace("_", "").removesuffix("u32").removesuffix("usize")
    require(re.fullmatch(r"(?:[0-9]+|0x[0-9a-fA-F]+|0b[01]+|0o[0-7]+)", literal),
            "expected literal discriminant or length")
    n = int(literal, 0 if literal.startswith(("0x", "0o", "0b")) else 10)
    require(n < 2**32, "literal exceeds u32")
    return n


def _parts(ts):
    """Split a comma list without splitting tuple, generic and attribute payloads."""
    start, stack = 0, []
    brackets = _CLOSE | {"<": ">"}
    for i, t in enumerate(ts):
        if t in brackets:
            stack.append(brackets[t])
        elif t in brackets.values():
            require(stack and stack.pop() == t, "unbalanced type delimiters")
        elif t == "," and not stack:
            require(i > start, "empty list item")
            yield ts[start:i]
            start = i + 1
    require(not stack, "unterminated type")
    if start < len(ts):
        yield ts[start:]


def _prefix(ts):
    """Read attributes and visibility on fields and variants."""
    while ts[:2] == ["#", "["]:
        depth = 1
        for i in range(2, len(ts)):
            depth += (ts[i] == "[") - (ts[i] == "]")
            if depth == 0:
                break
        require(not depth and ts[2] not in ("cfg", "cfg_attr"), "conditional field requires expansion")
        ts = ts[i+1:]
    if ts[:1] == ["pub"]:
        ts = ts[1:]
        if ts[:1] == ["("]:
            ts = ts[ts.index(")")+1:]
    require(ts, "missing field or case")
    return ts


def _ty(ts):
    require(ts, "missing type")
    if ts[0] == "(" and ts[-1] == ")":
        args = [_ty(item) for item in _parts(ts[1:-1])]
        if len(args) == 1 and ts[-2] != ",":
            return args[0]
        return dict(kind="Tuple", args=args) if args else "()"
    if ts[0] == "[" and ts[-1] == "]" and ts[-3:-2] == [";"]:
        return dict(kind="Array", args=[_ty(ts[1:-3])], size=_number(ts[-2]))
    if ts[0] == "::":
        ts = ts[1:]
    if ts == ["soroban_sdk", "::", "Error"]:
        return "soroban_sdk::Error"
    while len(ts) >= 3 and ts[1] == "::":
        _name(ts[0])
        ts = ts[2:]
    name = _name(ts[0])
    if len(ts) == 1:
        return name
    require(ts[1] == "<" and ts[-1] == ">", "unsupported type " + "".join(ts))
    if name == "BytesN" and len(ts) == 4:
        return dict(kind=name, args=[], size=_number(ts[2]))
    args = [_ty(item) for item in _parts(ts[2:-1])]
    require(_ARITY.get(name) == len(args), f"unsupported generic type or arity {name}")
    return dict(kind=name, args=args)


def parse_type(text):
    """Canonical representation for a directly spelled SDK type."""
    try:
        return _ty([t for t, _, _ in _spans(text)])
    except (_Unsupported, IndexError, ValueError) as err:
        raise CheckError("unsupported Rust type") from err


def _alias(ts):
    """Recognize plain Rust type parameters. Leave bounds, lifetimes and constants open."""
    if ts[:1] == ["="]:
        return (), ts[1:]
    if ts[:1] != ["<"] or ">" not in ts:
        return None
    end = ts.index(">")
    if ts[end+1:end+2] != ["="]:
        return None
    params = list(_parts(ts[1:end]))
    if not params or not all(len(p) == 1 and _IDENT.fullmatch(p[0]) for p in params):
        return None
    names = tuple(p[0] for p in params)
    return (names, ts[end+2:]) if len(set(names)) == len(names) else None


def _expand_local(tokens, aliases, renames):
    """Expand only local aliases in type positions, before parsing SDK constructors."""
    remaining = 16384

    def expand(ts, path=(), bindings=None):
        nonlocal remaining
        require(len(path) <= 64, "type alias nesting limit")
        result = []
        i = 0
        while i < len(ts):
            name = ts[i]
            qualified = i > 0 and ts[i-1] == "::"
            i += 1
            if qualified:
                part = [name]
            elif bindings and name in bindings:
                part = bindings[name]
            elif name in aliases:
                require(name not in path, f"recursive alias {name}")
                definition = aliases[name]
                require(definition is not None, f"unsupported or ambiguous alias {name}")
                params, body = definition
                args = []
                if ts[i:i+1] == ["<"]:
                    start = i + 1
                    depth = 1
                    i = start
                    while i < len(ts) and depth:
                        depth += (ts[i] == "<") - (ts[i] == ">")
                        i += 1
                    require(not depth, f"unterminated alias {name}")
                    args = list(_parts(ts[start:i-1]))
                require(len(params) == len(args), f"wrong type argument count for alias {name}")
                actual = {p: expand(arg, path, bindings) for p, arg in zip(params, args)}
                part = expand(body, (*path, name), actual)
            else:
                part = [renames.get(name, name)]
            remaining -= len(part)
            require(remaining >= 0, "expanded type exceeds alias budget")
            result.extend(part)
        return result

    return expand(tokens)


def _declaration(kind, name, brace, body, error, aliases, renames):
    def field(tokens):
        return _ty(_expand_local(tokens, aliases, renames))

    if kind == "struct":
        fields = []
        for i, part in enumerate(_parts(body)):
            ts = _prefix(part)
            if brace == "(":
                fields.append(dict(name=str(i), type=field(ts)))
            else:
                require(ts[1:2] == [":"], "expected named field")
                fields.append(dict(name=_name(ts[0]), type=field(ts[2:])))
        if brace == "{":
            # The SDK sorts field symbols, independent of Rust declaration order.
            fields.sort(key=lambda f: f["name"])
        return dict(name=name, kind="struct" if brace == "{" else "tuple_struct", fields=fields)
    variants = []
    for part in _parts(body):
        ts = _prefix(part)
        v = dict(name=_name(ts[0]), args=[], value=None)
        if ts[1:2] == ["("] and ts[-1] == ")":
            v["args"] = [field(arg) for arg in _parts(ts[2:-1])]
        elif ts[1:2] == ["="] and len(ts) == 3:
            v["value"] = _number(ts[2])
        else:
            require(len(ts) == 1, f"unsupported variant {v['name']}")
        variants.append(v)
    integer = any(v["value"] is not None for v in variants)
    require(all((v["value"] is not None) == integer for v in variants) and (integer or not error),
            "expected explicit integer discriminants")
    kind = "error_enum" if error else "int_enum" if integer else "enum"
    return dict(name=name, kind=kind, variants=variants)


def _rust(text, *, expanded=False, prefix=(), file="expanded.rs"):
    spans = list(_spans(text))
    ts = [t for t, _, _ in spans]
    end, stack = {}, []
    for i, t in enumerate(ts):
        if t in _CLOSE:
            stack.append(i)
        elif t in _CLOSE.values():
            require(stack and _CLOSE[ts[stack[-1]]] == t, "unbalanced Rust delimiters")
            end[stack.pop()] = i
    require(not stack, "unterminated Rust delimiter")
    decls, diagnostics = [], []

    def scope(i, stop, module):
        items, conversions, errors, attrs = [], set(), set(), []
        aliases, renames = {}, {}
        while i < stop:
            if ts[i] == "#":
                mark = i + 1 + (ts[i+1:i+2] == ["!"])
                if ts[mark:mark+1] == ["["]:
                    if mark == i + 1:
                        attrs.append(ts[mark+1:end[mark]])
                    i = end[mark] + 1
                    continue
            if ts[i] == "pub":
                i += 1
                if ts[i] == "(":
                    i = end[i] + 1
            j = i
            while j < stop and ts[j] not in (";", "{"):
                j = end.get(j, j) + 1
            if j == stop:
                break
            block = ts[j] == "{"
            last = end[j] if block else j
            if ts[i] == "mod" and j == i + 2 and block:
                if not any(a[:1] in (["cfg"], ["cfg_attr"]) for a in attrs):
                    scope(j+1, last, module + (ts[i+1],))
            elif ts[i] == "type" and not block and i + 1 < j:
                name = ts[i+1]
                conditional = any(a[:1] in (["cfg"], ["cfg_attr"]) for a in attrs)
                aliases[name] = None if conditional or name in aliases else _alias(ts[i+2:j])
            elif ts[i:i+3] == ["use", "soroban_sdk", "::"]:
                imported = list(_parts(ts[j+1:last])) if block else [ts[i+3:j]]
                for part in imported:
                    if len(part) == 3 and part[1] == "as":
                        renames[part[2]] = part[0]
                    if part == ["Error"] or part[:2] == ["Error", "as"]:
                        aliases[part[-1]] = ((), ["soroban_sdk", "::", "Error"])
            elif ts[i] in ("struct", "enum"):
                items.append((i, j, attrs))
            elif expanded and ts[i] == "impl" and ts[j-2:j-1] == ["for"]:
                header = ts[i+1:j-2]
                if "TryFromVal" in header and header[-3:] == ["::", "Val", ">"]:
                    conversions.add(ts[j-1])
                if "TryFrom" in header and "InvokeError" in header:
                    errors.add(ts[j-1])
            attrs, i = [], last + 1
        for i, j, attrs in items:
            label = ts[i+1]
            flags = {a[a.index("(")-1] if "(" in a else a[-1] for a in attrs if a}
            flags = {renames.get(a, a) for a in flags}
            if label not in conversions and not flags.intersection(_ATTRS):
                continue
            line = text.count("\n", 0, spans[i][1]) + 1
            try:
                require(not flags.intersection({"cfg", "cfg_attr"}), "conditional type requires expansion")
                require(i + 2 <= j and ts[i+2] in ("(", "{"), "generic or unit declaration")
                close = end[i+2]
                # Expand SDK aliases only in type positions, never in field names.
                row = _declaration(ts[i], _name(label), ts[i+2], ts[i+3:close],
                                   "contracterror" in flags or label in errors, aliases, renames)
                decls.append(dict(**row, file=file, module="::".join(module), line=line,
                                  sha256=hashlib.sha256(text[spans[i][1]:spans[close][2]].encode()).hexdigest()))
            except (CheckError, IndexError, ValueError, RecursionError) as err:
                diagnostics.append(f"{file}:{line} {label}: {err}")
    scope(0, len(ts), prefix)
    return dict(types=decls, diagnostics=diagnostics)


def expanded_types(expanded):
    """Recover declarations with SDK TryFromVal<Env, Val> implementations."""
    try:
        return _rust(expanded, expanded=True)
    except (_Unsupported, CheckError, IndexError, ValueError) as err:
        return dict(types=[], diagnostics=[f"unsupported expanded Rust: {err}"])


def _one(row):
    require(isinstance(row, dict) and len(row) == 1, "expected a single spec tag")
    tag, arg = next(iter(row.items()))
    require(isinstance(arg, dict), f"invalid {tag} descriptor")
    return tag, arg


def _abi_name(value):
    """SDK 30 can qualify UDT names with the Rust crate and module path."""
    require(isinstance(value, str), "expected a contract type name")
    return [_name(s) for s in value.removeprefix("::").split("::")][-1]


def _abi_paths(value):
    if isinstance(value, list):
        for v in value:
            yield from _abi_paths(v)
    elif isinstance(value, dict):
        for key, v in value.items():
            if (key == "udt" or key.startswith("udt_")) and isinstance(v, dict) and "name" in v:
                yield _abi_name(v["name"]), v["name"]
            yield from _abi_paths(v)


def _abi_ty(ty):
    if isinstance(ty, str):
        require(ty in _ABI_NAMES, f"unknown primitive {ty}")
        return _ABI_NAMES[ty]
    tag, arg = _one(ty)
    if tag == "udt":
        name = _abi_name(arg["name"])
        require(name not in _ABI_NAMES.values(), f"custom type collides with SDK name {name}")
        return name
    if tag == "bytes_n":
        return dict(kind="BytesN", args=[], size=_number(str(arg["n"])))
    if tag == "tuple":
        values = [_abi_ty(t) for t in arg["value_types"]]
        return dict(kind="Tuple", args=values) if values else "()"
    fields = {"vec": ["element_type"], "map": ["key_type", "value_type"],
              "option": ["value_type"], "result": ["ok_type", "error_type"]}
    require(tag in fields, f"unknown ABI type {tag}")
    return dict(kind=tag.title(), args=[_abi_ty(arg[key]) for key in fields[tag]])


def _abi_decl(tag, item):
    name = _abi_name(item["name"])
    if tag == "udt_struct_v0":
        fields = [dict(name=f["name"], type=_abi_ty(f["type"])) for f in item["fields"]]
        names = [f["name"] for f in fields]
        if names == [str(i) for i in range(len(fields))] and fields:
            return dict(name=name, kind="tuple_struct", fields=fields)
        require(names == sorted(_name(n) for n in names), "unordered or invalid SDK field names")
        return dict(name=name, kind="struct", fields=fields)
    kinds = {"udt_union_v0": "enum", "udt_enum_v0": "int_enum", "udt_error_enum_v0": "error_enum"}
    require(tag in kinds, f"unknown ABI declaration {tag}")
    variants = []
    for case in item["cases"]:
        args, value = [], None
        if tag == "udt_union_v0":
            key, case = _one(case)
            require(key in ("void_v0", "tuple_v0"), "unsupported case")
            if key == "tuple_v0":
                args = [_abi_ty(t) for t in case["type"]]
        else:
            value = _number(str(case["value"]))
        variants.append(dict(name=_name(case["name"]), args=args, value=value))
    return dict(name=name, kind=kinds[tag], variants=variants)


def _dependencies(ty):
    if isinstance(ty, str):
        if ty not in _ABI_NAMES.values():
            yield ty
    elif ty["kind"] != "Array" or ty["args"] != ["u8"]:
        for arg in ty["args"]:
            yield from _dependencies(arg)


def _merge(sources, diagnostics, ambiguous):
    """Deduplicate by SDK name, then resolve in dependency order."""
    groups = defaultdict(list)
    for origin, rows in sources.items():
        for row in rows:
            groups[row["name"]].append((origin, row))
    pending, ordered = {}, []
    for name, entries in sorted(groups.items()):
        layouts = [{k: row[k] for k in ("name", "kind", "variants", "fields") if k in row}
                   for _, row in entries]
        if name in ambiguous or name in _ABI_NAMES.values() or len({o for o, _ in entries}) != len(entries):
            diagnostics.append(f"{name}: ambiguous declaration or SDK name collision")
            continue
        modules = {row["module"] for _, row in entries if "module" in row}
        if len(modules) > 1:
            diagnostics.append(f"{name}: source and expansion module paths differ")
            continue
        if any(layout != layouts[0] for layout in layouts[1:]):
            diagnostics.append(f"{name}: conflicting type layouts across origins")
            continue
        decl = layouts[0]
        children = decl.get("fields", decl.get("variants"))
        if len(set(f["name"] for f in children)) != len(children):
            diagnostics.append(f"{name}: duplicate field or variant")
            continue
        deps = sorted({dep for f in children for ty in (f["args"] if "args" in f else [f["type"]])
                       for dep in _dependencies(ty)})
        origins = {o: {k: v for k, v in row.items() if k not in decl} for o, row in entries}
        decl.update(dependencies=deps, origins=origins, correspondence="open")
        pending[name] = decl
    resolved = set()
    while pending:
        ready = [n for n, d in pending.items() if resolved.issuperset(d["dependencies"])]
        if not ready:
            for n, d in pending.items():
                missing = sorted(set(d["dependencies"]) - resolved)
                diagnostics.append(f"{n}: unresolved or recursive types {', '.join(missing)}")
            break
        for n in ready:
            ordered.append(pending.pop(n))
            resolved.add(n)
    return ordered


def _crate(crate, source, diagnostics):
    manifest = crate / "Cargo.toml"
    if source is None:
        targets = [target for package, target in contract_targets(cargo_metadata(crate, manifest))
                   if Path(package["manifest_path"]) == manifest]
        require(len(targets) == 1, "expected one crate cdylib target")
        source = targets[0]["src_path"]
    package = _Package(crate, "crate", dict(source=source))
    types, files = [], {}
    for rust, prefix in package._modules():
        files[rust.file] = rust.digest
        found = _rust(rust.text, prefix=prefix[1:], file=rust.file)
        types.extend(found["types"])
        diagnostics.extend(found["diagnostics"])
    return types, files


def compile_schema(interface, *, crate=None, source=None, expanded=None):
    """Compile the selected SDK type model. Unresolved declarations stay open."""
    require(isinstance(interface, list), "expected an array of contract interface entries")
    sources, diagnostics = {"abi": []}, []
    result = dict(version=1, interface_sha256=fingerprint(interface), diagnostics=diagnostics,
                  correspondence="open", functions=[])
    paths = defaultdict(set)
    for i, entry in enumerate(interface):
        try:
            tag, item = _one(entry)
            for name, path in _abi_paths(entry):
                paths[name].add(path)
            if tag == "function_v0":
                result["functions"].append(dict(name=item["name"],
                    inputs=[dict(name=f["name"], type=_abi_ty(f["type"])) for f in item["inputs"]],
                    outputs=[_abi_ty(t) for t in item["outputs"]]))
            elif tag == "event_v0":
                params = [dict(name=_name(p["name"]), location=p["location"], type=_abi_ty(p["type"]))
                          for p in item["params"]]
                result.setdefault("events", []).append(dict(name=item["name"], prefix_topics=item["prefix_topics"],
                    params=params, data_format=item["data_format"], correspondence="open", sha256=fingerprint(entry)))
                diagnostics.append(f"{item['name']}: event topic and data binding remains open")
            else:
                sources["abi"].append(dict(**_abi_decl(tag, item), entry=i, path=item["name"],
                                           sha256=fingerprint(entry)))
        except (CheckError, KeyError, TypeError, ValueError) as err:
            diagnostics.append(f"interface entry {i}: {err}")
    if crate is not None:
        try:
            sources["rust"], result["sources"] = _crate(Path(crate).resolve(), source, diagnostics)
        except (_Unsupported, CheckError, OSError, ValueError, IndexError) as err:
            diagnostics.append(f"source module graph unresolved: {err}")
    if expanded is not None:
        raw = Path(expanded).read_bytes()
        result["expanded_sha256"] = hashlib.sha256(raw).hexdigest()
        found = expanded_types(raw.decode())
        sources["expanded"] = found["types"]
        diagnostics.extend(found["diagnostics"])
        if not raw.strip():
            diagnostics.append("empty Rust expansion")
        provided = {r["name"] for r in sources["expanded"]}
        for name in sorted({r["name"] for rows in sources.values() for r in rows} - provided):
            diagnostics.append(f"{name}: no expanded conversion declaration")
    result["declarations"] = {origin: [d["name"] for d in rows] for origin, rows in sources.items()}
    ambiguous = {n for n, names in paths.items() if len(names) != 1}
    for name in sorted(ambiguous):
        diagnostics.append(f"{name}: distinct ABI paths {sorted(paths[name])}")
    result["types"] = _merge(sources, diagnostics, ambiguous)
    names = {r["name"] for r in result["types"]}
    for fn in result["functions"]:
        unresolved = {n for ty in [f["type"] for f in fn["inputs"]] + fn["outputs"]
                      for n in _dependencies(ty)} - names
        if unresolved:
            diagnostics.append(f"{fn['name']}: unknown interface types {', '.join(sorted(unresolved))}")
    return result


def extract(wasm, *, crate=None, source=None, expanded=None):
    """Use a local Wasm artifact. The optional crate is its Cargo.toml directory."""
    wasm = Path(wasm).resolve(strict=True)
    sha = digest(wasm)
    raw = run(["stellar", "contract", "info", "interface", "--wasm", wasm, "--output", "json"], wasm.parent)
    require(sha == digest(wasm), "Wasm changed during contract type extraction")
    return dict(**compile_schema(json.loads(raw), crate=crate, source=source, expanded=expanded),
                wasm_sha256=sha)
