"""Offline SDK dependency discovery. Neither a name nor a call edge proves behavior.

inventory() only reads files. capture() additionally runs Cargo on trusted inputs
to enumerate expanded declarations and their configuration-specific call sites.
"""
from bisect import bisect_right
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

from . import host
from .execution import require
from .infer import _CLOSE, _IDENT, _Unsupported, _spans


def _digest(data):
    return hashlib.sha256(data).hexdigest()


def _pin(data):
    return _digest(json.dumps(data, sort_keys=True, separators=(",", ":")).encode())


def _manifest(root):
    source = (root / "Cargo.toml").read_text()
    package = source.split("[package]", 1)[-1].split("\n[", 1)[0]
    fields = dict(re.findall(r'^\s*(name|version)\s*=\s*"([^"]+)"', package, re.M))
    require(fields.get("name") == "soroban-sdk" and fields.get("version"), "expected packaged soroban-sdk")
    features = source.split("[features]", 1)[-1].split("\n[", 1)[0] if "[features]" in source else ""
    return fields["version"], sorted(re.findall(r'^([\w-]+)\s*=', features, re.M))


def _calls(tokens):
    return sorted({name for i, name in enumerate(tokens[:-1]) if _IDENT.fullmatch(name)
                   and (tokens[i+1] == "(" or tokens[i+1:i+3] == ["::", "<"]) and (i == 0 or tokens[i-1] != "fn")
                   and name not in ("if", "while", "for", "match", "return", "let")})


def _identity(header):
    """Recover the outer type and trait names, retaining exact header separately."""
    depth, trait, target = 0, None, None
    for word in header:
        if word == "<":
            depth += 1
        elif word == ">":
            depth -= 1
        elif not depth:
            if word == "where":
                break
            if word == "for":
                trait, target = target, None
            elif word not in ("const", "mut") and _IDENT.fullmatch(word) and target is None:
                target = word
    return target or "?", trait


def _source(text, file, names):
    # Source evidence is intentionally inclusive. Preserve private helper
    # bodies, conditional definitions and templates even if rustdoc hides them.
    spans = list(_spans(text))
    t = [entry[0] for entry in spans]
    starts = [0] + [m.end() for m in re.finditer("\n", text)]
    stack, end = [], {}
    for i, word in enumerate(t):
        if word in _CLOSE:
            stack.append(i)
        elif word in _CLOSE.values():
            if not stack or _CLOSE[t[stack[-1]]] != word:
                raise _Unsupported
            end[stack.pop()] = i
    if stack:
        raise _Unsupported

    def fragment(a, b):
        return text[spans[a][1]:spans[b][2]]

    def scope(begin, stop, owner=None, impl=None, guards=()):
        pos = begin
        while pos < stop:
            if t[pos:pos+3] == ["#", "!", "["]:
                pos = end[pos+2] + 1
                continue
            start = pos
            attrs = []
            while t[pos:pos+2] == ["#", "["]:
                attrs.append(fragment(pos, end[pos+1]))
                pos = end[pos+1] + 1
            public = t[pos:pos+1] == ["pub"]
            if public:
                pos += 1
                if t[pos:pos+1] == ["("]:
                    pos = end[pos] + 1
                    public = False
            while t[pos:pos+1] in (["unsafe"], ["async"], ["default"]):
                pos += 1
            if t[pos:pos+2] == ["const", "fn"]:
                pos += 1
            if pos >= stop:
                break
            kind = t[pos]
            j = pos
            while j < stop and t[j] != ";" and (t[j] != "{" or kind == "use"):
                j = end.get(j, j) + 1
            if j == stop:
                break
            k = end.get(j, j)
            cfg = guards + tuple(a for a in attrs if a.startswith("#[cfg"))
            if kind in ("trait", "impl", "mod") and t[j] == "{":
                if kind == "impl":
                    target, trait = _identity(t[pos+1:j])
                    name = f"<{target} as {trait}>" if trait else target
                    yield from scope(j+1, k, name, fragment(pos, j-1), cfg)
                else:
                    yield from scope(j+1, k, t[pos+1] if kind == "trait" else None, None, cfg)
            if kind in {"struct", "enum", "trait", "type", "union", "const", "static",
                        "fn", "macro_rules", "impl", "mod", "use"} and pos + 1 < j:
                name = t[pos+2] if kind == "macro_rules" else t[pos+1]
                if kind == "impl":
                    name = fragment(pos, j-1)
                elif kind == "use":
                    name = fragment(pos+1, k-1)
                elif kind == "fn" and any(a.startswith("#[proc_macro") for a in attrs):
                    kind = "proc_macro"
                crate = "soroban_sdk_macros" if file.startswith("macros/") else "soroban_sdk"
                ident = crate + "::" + (owner + "::" if owner else "") + name
                calls = _calls(t[j+1:k]) if kind in ("fn", "proc_macro") else []
                yield dict(id=f"{file}:{spans[pos][1]}", file=file,
                           line=bisect_right(starts, spans[pos][1]), symbol=ident,
                           kind=kind, public=public, cfg=list(cfg), implementation=impl,
                           sha256=_digest(fragment(start, k).encode()), calls=calls,
                           host_dependencies=sorted(names.intersection(calls)),
                           source_correspondence="open", host_correspondence="open", replay="required")
            pos = k + 1

    yield from scope(0, len(t))


def inventory(sdk_root: Path, *, macros_root=None):
    """Read the entire packaged SDK source tree, including inactive configurations."""
    root = Path(sdk_root)
    version, features = _manifest(root)
    macros = Path(macros_root) if macros_root else root.with_name("soroban-sdk-macros-" + version)
    rows, files, gaps = [], {}, []
    catalog = host.report()
    names = {r["name"] for r in catalog["imports"]}
    for crate, location in (("sdk", root), ("macros", macros)):
        if not (location / "src/lib.rs").is_file():
            gaps.append(f"{crate} sources missing")
            continue
        paths = sorted((location / "src").rglob("*"))
        paths += [location / p for p in ("Cargo.toml", "build.rs", "Cargo.lock")]
        for path in paths:
            if not path.is_file():
                continue
            key = crate + "/" + path.relative_to(location).as_posix()
            raw = path.read_bytes()
            files[key] = _digest(raw)
            if key.startswith(crate + "/src/") and path.suffix == ".rs":
                try:
                    rows.extend(_source(raw.decode(), key, names))
                except (UnicodeDecodeError, _Unsupported):
                    gaps.append(f"unparsed source {key}")
    return dict(schema="srbl-sdk-source-v1", sdk_version=version, features=features,
                files=files, source_sha256=_pin(files), host_protocol=catalog["protocol"],
                host_catalog_sha256=_pin(catalog["imports"]), symbols=rows,
                counts=dict(Counter(r["kind"] for r in rows)), diagnostics=gaps,
                scope="Source candidates including private and inactive declarations. "
                      "Calls are name matches, without trait or receiver resolution. "
                      "Expanded declarations and active configurations require compiler inventory.",
                correspondence="open")


# Pinned compiler dump syntax. Keep each crate disambiguator in the actual
# graph key, even when two crates render the same path.
_BODY = re.compile(r"^DefId\(0:\d+ ~ (soroban_(?:sdk|env_common|env_guest)\[[0-9a-f]+\]::.+)\):$", re.M)
_CALL = re.compile(r"kind: Call \{\s+ty: FnDef\(\s+DefId\(\d+:\d+ ~ ([^\n]+)\),")
_HOST = re.compile(r"soroban_env_common\[[0-9a-f]+\]::env::Env::(\w+)$")
_SPAN = re.compile(r"\bspan: ([^\n]+?\.rs):(\d+):(\d+): (\d+):(\d+) \(#\d+\)")


def _graph(text, root, names, crate="soroban_sdk"):
    nodes = {}
    starts = list(_BODY.finditer(text))
    require(starts and len(starts) == text.count("\nDefId(") + text.startswith("DefId("),
            "unrecognized compiler bodies")
    for i, match in enumerate(starts):
        key = match[1]
        require(key.startswith(crate + "["), "unexpected compiler crate")
        require(key not in nodes, "duplicate compiler body")
        code = text[match.end():starts[i+1].start() if i + 1 < len(starts) else len(text)]
        require(code.startswith("\nThir {") and code.rstrip().endswith("}"), "incomplete compiler body")
        calls = _CALL.findall(code)
        candidates = sorted({m[1] for c in calls if (m := _HOST.fullmatch(c)) and m[1] in names})
        signature = re.search(r"body_type: Fn\(\s+([^\n]+),\n", code)
        span = next((m for m in _SPAN.finditer(code) if Path(m[1]).is_relative_to(root)), None)
        loc = None
        if span:
            loc = dict(file=Path(span[1]).relative_to(root).as_posix(), start=list(map(int, span.group(2, 3))),
                       end=list(map(int, span.group(4, 5))))
        nodes[key] = dict(calls=sorted(set(calls)), location=loc, closures=[],
                          signature=signature[1] if signature else None,
                          unresolved_calls=code.count("kind: Call {") - len(calls),
                          direct_host_dependencies=candidates,
                          sha256=_digest(code.replace(str(root), "SDK").encode()))
    # Include nested closures conservatively. A closure declaration does
    # not imply its execution, and a trait path need not be a concrete body.
    for key in nodes:
        parent, _, child = key.rpartition("::")
        if parent in nodes and child.startswith("{closure#"):
            nodes[parent]["closures"].append(key)
    for node in nodes.values():
        node["external_or_opaque"] = [c for c in node["calls"] if c not in nodes]
    return nodes


def _reachable(nodes, key):
    pending, visited, hosts = [key], set(), set()
    while pending:
        current = pending.pop()
        if current in visited or current not in nodes:
            continue
        visited.add(current)
        node = nodes[current]
        pending.extend(node["calls"] + node["closures"])
        hosts.update(node["direct_host_dependencies"])
    return sorted(hosts)


def _conversion(item):
    """Key simple TryFromVal candidates by nominal input types and reference depth.

    Macros emit several trait impls at one span. A candidate is still only a
    hint, because distinct types can share a terminal name.
    """
    impl = item.get("impl", {})
    trait = impl.get("trait") or {}
    if trait.get("id") != "soroban_env_common::convert::TryFromVal":
        return None

    def nominal(ty):
        if "borrowed_ref" in ty:
            ref = ty["borrowed_ref"]
            inner = nominal(ref["type"])
            return "&" + inner if inner and not ref["is_mutable"] else None
        if "tuple" in ty:
            fields = ty["tuple"]
            if fields and fields == [{"generic": f"T{i}"} for i in range(len(fields))]:
                return f"tuple/{len(fields)}"
        path = ty.get("resolved_path", {})
        if path.get("id") == "soroban_sdk::vec::Vec" and path.get("args"):
            parameters = path["args"].get("angle_bracketed", {}).get("args", [])
            if len(parameters) == 1 and nominal(parameters[0].get("type", {})) == "Val":
                return "Vec<Val>"
        if path.get("id") and not path.get("args"):
            return path["id"].split("::")[-1]
        return ty.get("primitive")

    args = trait["args"]["angle_bracketed"]["args"]
    if len(args) == 2:
        key = (nominal(args[0]["type"]), nominal(args[1]["type"]), nominal(impl["receiver"]))
        if all(key):
            return key


def _conversion_body(node):
    signature = node["signature"] or ""
    plain = re.sub(r"(?:\w+::)+", "", signature.replace("&'{erased} ", "&"))
    match = re.fullmatch(r"fn\(&(&*\w+), &(&*\w+)\) -> Result<(&*\w+), .+>", plain)
    if match:
        return match.groups()
    # The SDK tuple macro binds its nth element to Tn. Match declaration
    # order, parameter indices and arity, not just the shared macro span.
    match = re.fullmatch(r"fn\(&Env, &\(([^()]+)\)\) -> Result<Vec<Val>, .+>", plain)
    if match:
        fields = match[1].removesuffix(",").split(", ")
        if fields == [f"T{i}/#{i}" for i in range(len(fields))]:
            return "Env", f"tuple/{len(fields)}", "Vec<Val>"


def _nominal(ty, owner):
    if not ty:
        return None
    if "borrowed_ref" in ty:
        ref = ty["borrowed_ref"]
        inner = _nominal(ref["type"], owner)
        return ("&mut " if ref["is_mutable"] else "&") + inner if inner else None
    if ty.get("generic") == "Self":
        return owner
    if ty.get("slice") == {"primitive": "u8"}:
        return "[u8]"
    if ty.get("array", {}).get("type") == {"primitive": "u8"}:
        return "[u8; " + ty["array"]["len"] + "]"
    if path := ty.get("resolved_path", {}).get("id"):
        return path.split("::")[-1]
    return ty.get("primitive")


def _shape(signature):
    """Retain arity, nominal heads and borrow modes of a rustc function type."""
    if not signature or not signature.startswith("fn("):
        return None
    plain = re.sub(r"(?:\w+::)+", "", signature.replace("&'{erased} ", "&"))
    def head(word):
        word = re.sub(r"(?<=\d)_usize(?=\])", "", word.strip())
        match = re.match(r"(?:&(?:mut )?)*(?:\w+|\[u8(?:; \w+)?\])", re.sub(r"/#\d+", "", word))
        return match[0] if match else None
    depth, start, args = 0, 3, []
    for i, t in enumerate(plain[3:], 3):
        if not depth and t in ",)":
            if i != start:
                args.append(head(plain[start:i]))
            if t == ")":
                return args, head(plain[i+5:]) if plain[i+1:].startswith(" -> ") else None
            start = i + 1
        elif t in "(<[":
            depth += 1
        elif t in ")]>" and plain[i-1] != "-":
            depth -= 1
    return None


def _compatible(item, body):
    shape = _shape(body["signature"])
    if not shape:
        return False
    sig = item["definition"]["sig"]
    owner = _nominal(item["impl"]["receiver"], None)
    inputs = [_nominal(ty, owner) for _, ty in sig["inputs"]]
    result = _nominal(sig["output"], owner)
    args, output = shape
    if owner and result == "Result":
        params = sig["output"]["resolved_path"].get("args") or {}
        fields = params.get("angle_bracketed", {}).get("args", [])
        if fields and fields[0] == {"type": {"generic": "Self"}}:
            success = re.search(r"\) -> (?:\w+::)*Result<((?:\w+::)*\w+)[,<]", body["signature"])
            if not success or success[1].split("::")[-1] != owner:
                return False
    return (len(args) == len(inputs) and (result is None or result == output)
            and all(a is None or a == b for a, b in zip(inputs, args)))


def _link(items, nodes):
    from collections import defaultdict
    index, conversions, by_module = defaultdict(list), defaultdict(list), defaultdict(list)
    for key, node in nodes.items():
        path = key.split("::")
        if len(path) >= 3 and path[-2].startswith("{impl#"):
            by_module[("::".join(path[1:-2]), path[-1])].append(key)
        if key.endswith("::try_from_val") and (ty := _conversion_body(node)):
            conversions[ty].append(key)
        loc = node["location"]
        if loc:
            index[(loc["file"], key.split("::")[-1])].append(key)
    rows = []
    for item in items:
        loc = item.get("location")
        matches = []
        implemented = item["kind"] == "function" and item.get("definition", {}).get("has_body", True)
        if implemented and loc:
            for key in index[(loc["file"], item["path"].split("::")[-1])]:
                body = nodes[key]["location"]
                if loc["start"] <= body["start"] and body["end"] <= loc["end"]:
                    matches.append(key)
        via = "name_span"
        if implemented and (ty := _conversion(item)):
            via = "nominal_conversion"
            compatible = conversions[ty]
            matches = [k for k in matches if k in compatible] or compatible
        elif (len(matches) != 1 and loc and "impl" in item and item["kind"] == "function"
              and item["definition"].get("has_body")):
            module = loc["file"].removeprefix("src/").removesuffix(".rs").replace("/", "::")
            options = matches or by_module[(module, item["path"].split("::")[-1])]
            filtered = [k for k in options if _compatible(item, nodes[k])]
            if filtered:
                matches = filtered
                via = "nominal_signature"
        deps = sorted({d for k in matches for d in _reachable(nodes, k)})
        rows.append(dict(symbol=item["path"], kind=item["kind"], sha256=item["sha256"],
                         bodies=matches, host_dependencies=deps, replay="required", resolution=via if matches else None,
                         disposition=("declaration" if item["kind"] != "function" else
                                      "requires_implementation" if item.get("definition", {}).get("has_body") is False else
                                      "candidate" if len(matches) == 1 else "ambiguous" if matches else "unresolved"),
                         source_correspondence="open", host_correspondence="open"))
    owners = Counter(r["bodies"][0] for r in rows if r["disposition"] == "candidate")
    for row in rows:
        if row["disposition"] == "candidate" and owners[row["bodies"][0]] > 1:
            row["disposition"] = "ambiguous"
    return rows


def relink(api, typed):
    """Regenerate candidate edges from pinned THIR nodes and rustdoc declarations.

    This refreshes the name resolver only. Call capture to rebuild with Rust.
    """
    pins = typed["pins"]
    require(typed["schema"] == pins["schema"] == "srbl-sdk-compiler-v1" and typed["identity"] == _pin(pins)
            and _pin(typed["nodes"]) == pins["graph_sha256"] and _pin(typed["symbols"]) == pins["registry_sha256"]
            and pins["target"] == api["target"] and pins["compiler"] == api["compiler"]
            and pins["features"] == api["resolved_features"] and pins["lock_sha256"] == api["lock_sha256"]
            and pins["api_sha256"] == api["api_sha256"] == _pin(api["items"]), "changed compiler capture")
    return _assemble(api["items"], typed["nodes"], pins, typed["sdk_version"])


def _assemble(items, nodes, pins, version):
    rows = _link(items, nodes)
    pins = dict(pins, registry_sha256=_pin(rows))
    return dict(schema=pins["schema"], sdk_version=version, pins=pins, identity=_pin(pins),
                symbols=rows, nodes=nodes, counts=dict(Counter(r["disposition"] for r in rows)),
                scope="Rustdoc candidates by span or simple conversion type names and reference depth. "
                      "Host candidates follow known internal FnDef calls and nested closures. "
                      "Opaque calls and trait dispatch can add further dependencies.", correspondence="open")


def capture(sdk_root: Path, artifact_dir: Path, *, cache=None):
    """Enrich a trusted scripts/compat/sdk_inventory.py build with typed call edges.

    Uses an existing offline Cargo workspace. Never count a rustdoc name,
    span candidate or THIR path as a verified binding.
    """
    import os
    import subprocess
    root, build = Path(sdk_root).resolve(), Path(artifact_dir).resolve()
    report = json.loads((build / "inventory.json").read_bytes())
    version, _ = _manifest(root)
    target = report["target"]
    require(report["format"] == "srbl-sdk-inventory-v1" and report["sdk"] == version == "30.0.0"
            and report["toolchain"] == "nightly-2026-11-25"
            and target in ("wasm32v1-none", "x86_64-unknown-linux-gnu"), "unsupported compiler inventory")
    items = report["items"]
    require(items and len(items) == report["entries"] and _pin(items) == report["api_sha256"]
            and all(_pin({k: v for k, v in item.items() if k != "sha256"}) == item["sha256"]
                    for item in items), "changed compiler inventory")
    files = {"Cargo.lock": "lock_sha256", "Cargo.toml": "manifest_sha256",
             f"target/{target}/doc/soroban_sdk.json": "rustdoc_sha256"}

    def check_inputs():
        for path, digest in files.items():
            require(_digest((build / path).read_bytes()) == report[digest], "changed " + path)
    check_inputs()
    env = dict(os.environ, RUSTUP_TOOLCHAIN=report["toolchain"], RUSTUP_AUTO_INSTALL="0",
               CARGO_NET_OFFLINE="true", CARGO_TARGET_DIR=str(Path(cache).resolve() if cache else build / "target"), RUSTC_WRAPPER="")
    for key in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC", "RUSTC_WORKSPACE_WRAPPER", "STELLAR_CLI_VERSION"):
        env.pop(key, None)

    def run(*cmd):
        return subprocess.check_output(cmd, cwd=build, env=env, text=True, timeout=900)

    require(run("rustc", "-Vv").strip() == report["compiler"], "compiler changed")
    common = ["--offline", "--locked"]
    meta = json.loads(run("cargo", "metadata", *common, "--format-version", "1", "--filter-platform", target))
    packages = [p for p in meta["packages"] if p["name"] == "soroban-sdk"]
    macros = [p for p in meta["packages"] if p["name"] == "soroban-sdk-macros"]
    require(len(packages) == len(macros) == 1 and Path(packages[0]["manifest_path"]).resolve().parent == root,
            "ambiguous or different SDK")
    macro_root = Path(macros[0]["manifest_path"]).parent
    features = next(n["features"] for n in meta["resolve"]["nodes"] if n["id"] == packages[0]["id"])
    require(sorted(features) == report["resolved_features"], "feature selection changed")
    std = []
    if target == "wasm32v1-none":
        cli = run("stellar", "--version").splitlines()[0]
        require(cli == report["stellar_cli"], "Stellar CLI changed")
        env["STELLAR_CLI_VERSION"] = cli.split()[1]
        std = ["-Z", "build-std=core,alloc"]
    source = inventory(root, macros_root=macro_root)
    text = run("cargo", "rustc", *common, "--target", target, "-p", "soroban-sdk", "--lib",
               "--profile", "check", *std, "-j", "1", "--", "-Zunpretty=thir-flat")
    nodes = _graph(text, root, {r["name"] for r in host.report()["imports"]})
    check_inputs()
    require(source["source_sha256"] == inventory(root, macros_root=macro_root)["source_sha256"],
            "SDK source changed during capture")
    pins = dict(schema="srbl-sdk-compiler-v1", graph_sha256=_pin(nodes),
                source_sha256=source["source_sha256"], host_catalog_sha256=source["host_catalog_sha256"],
                compiler=report["compiler"], target=target, features=features, lock_sha256=report["lock_sha256"],
                api_sha256=report["api_sha256"], thir_sha256=_digest(text.encode()))
    return _assemble(items, nodes, pins, version)
