"""Join native LLBC source locations to versioned SDK candidates and module imports.

A candidate is an index lookup, never evidence of a particular dynamic call.
"""
from collections import defaultdict
from pathlib import Path
import re

from .execution import digest, require, write_json
from .pipeline import read, ERRORS
from .sdk_inventory import _pin


def validate(index, source, target, features):
    pins = index["pins"]
    require(index["schema"] == pins["schema"] == "srbl-sdk-compiler-v1" and
            index["identity"] == _pin(pins) and _pin(index["nodes"]) == pins["graph_sha256"] and
            _pin(index["symbols"]) == pins["registry_sha256"], "changed SDK compiler index")
    require(index["sdk_version"] == source["sdk_version"] and
            pins["source_sha256"] == source["source_sha256"] and
            pins["host_catalog_sha256"] == source["host_catalog_sha256"] and
            pins["target"] == target and sorted(pins["features"]) == sorted(features),
            "different SDK sources, catalog, target or features")
    return index


def _profile(directory, index_root, source):
    from .macro_resolution import validate_capture
    path = directory / "macro"
    receipt = read(path / "macro-resolution.json")
    validate_capture(path, receipt["sha256"])
    target = receipt["target"]
    require(target == "wasm32v1-none", "expected a Wasm macro capture")
    sdk = {line.partition("\t")[2].strip() for line in (path / "dependencies.txt").read_text().splitlines()
           if re.match(r"^\d+soroban-sdk v" + re.escape(source["sdk_version"]) + r"(?:\s|$)", line)}
    require(len(sdk) == 1, "ambiguous SDK dependency features")
    features = sorted(filter(None, sdk.pop().removesuffix(" (*)").split(",")))
    require(all(re.fullmatch(r"[a-zA-Z0-9_-]+", f) for f in features), "unknown SDK feature spelling")
    name = target + "--" + ("+".join(features) or "default") + ".json"
    path = index_root / "sdk" / name
    require(path.is_file(), f"missing SDK compiler inventory {name}")
    index = validate(read(path), source, target, features)
    write_json(directory / "sdk-compiler.json", index)
    return index


def links(graph, source, index, imports, host_rows):
    locations = defaultdict(list)
    for row in source["symbols"]:
        if row["kind"] in {"fn", "struct", "enum", "type", "trait"}:
            locations[row["file"], row["line"], row["symbol"].split("::")[-1]].append(row)
    symbols = defaultdict(list)
    for row in index.get("symbols", []):
        if row["kind"] == "function":
            symbols[row["symbol"]].append(row)
    observed = {r["name"]: r["symbol"] for r in imports if r.get("name")}
    forwarders = defaultdict(list)
    by_span = defaultdict(list)
    by_body = defaultdict(list)
    for row in index.get("symbols", []):
        if row.get("disposition") == "candidate" and len(row["bodies"]) == 1:
            by_body[row["bodies"][0]].append(row)
    for body, node in index.get("nodes", {}).items():
        name = body.split("::")[-1]
        location = node.get("location") or {}
        if location.get("start"):
            by_span[location["file"], location["start"][0], name].append(body)
        if (re.fullmatch(r"soroban_sdk\[[0-9a-f]+\]::env::\{impl#\d+\}::\w+", body)
                and location.get("file") == "src/env.rs"
                and (node["direct_host_dependencies"] == [name] or
                     (name in {"dummy0", "protocol_gated_dummy"} and not node["direct_host_dependencies"]))
                and any(re.fullmatch(r"soroban_env_common\[[0-9a-f]+\]::env::Env::" + re.escape(name),
                                     call) for call in node["calls"])):
            forwarders[name].append(body)
    results = []
    for node in graph.get("nodes", []):
        if not node["path"].startswith("soroban_sdk::"):
            continue
        entry = dict(node=node["id"], path=node["path"], status="unresolved", correspondence="open")
        results.append(entry)
        prefix = "/soroban-sdk-" + source["sdk_version"] + "/"
        _, found, relative = (node.get("file") or "").partition(prefix)
        candidates = locations["sdk/" + relative, node.get("line"), node["name"]] if found else []
        if len(candidates) != 1:
            # Charon includes the whole native Env trait implementation. Keep
            # this group separate from calls reachable in a specific function.
            bodies = forwarders[node["name"]]
            if len(bodies) > 1:
                bodies = [b for b in bodies if any(
                    call.endswith("::env::internal::reject_err") for call in index["nodes"][b]["calls"])]
            if (not candidates and found and relative == "src/env.rs" and len(bodies) == 1
                    and node["path"] == "soroban_sdk::env::" + node["name"]):
                body, = bodies
                entry.update(status=("forwarder_candidate" if index["nodes"][body]["direct_host_dependencies"]
                                     else "uncatalogued_forwarder"),
                             body=body, body_sha256=index["nodes"][body]["sha256"],
                             module_import=observed.get(node["name"]))
            continue
        row = candidates[0]
        entry.update(status="source_candidate", symbol=row["symbol"], source_sha256=row["sha256"])
        if row["kind"] != "fn":
            entry["kind"] = row["kind"]
            continue
        module = "::".join(Path(relative).with_suffix("").parts[1:])
        symbol = row["symbol"].replace("soroban_sdk::", "soroban_sdk::" + module + "::", 1)
        bodies = symbols[symbol]
        # Multiple TryFromVal implementations can share one rustdoc symbol.
        # Only accept a unique typed body at the source method's own line.
        at_line = by_span[relative, node.get("line"), node["name"]]
        if len(at_line) == 1 and len(by_body[at_line[0]]) == 1:
            bodies = by_body[at_line[0]]
            symbol = bodies[0]["symbol"]
        elif len(at_line) > 1:
            continue
        if len(bodies) != 1 or len(bodies[0]["bodies"]) != 1 or bodies[0]["disposition"] != "candidate":
            continue
        body = bodies[0]["bodies"][0]
        if body not in index["nodes"]:
            continue
        entry.update(status="typed_candidate", compiler_symbol=symbol,
                     body=body, body_sha256=index["nodes"][body]["sha256"], host=[])
        for name in bodies[0]["host_dependencies"]:
            roots = [r for r in host_rows if r["name"] == name]
            entry["host"].append(dict(name=name, module_import=observed.get(name),
                                      roots=[dict(import_id=r["import_id"], root=r["root"],
                                                  model=r["lean_model"]) for r in roots],
                                      correspondence="open"))
    return results


def resolve(root, index_root, inventory, packages, storage):
    sources, host_rows = defaultdict(list), []
    for row in inventory.get("crates", []):
        path = root / row["file"]
        require(digest(path) == row["sha256"], "inventory changed during SDK linking")
        data = read(path)
        if row["crate"] == "soroban-sdk" and data.get("symbols"):
            sources[row["version"]].append(data)
        elif row["crate"] == "soroban-env-host":
            host_rows.extend(data.get("imports", []))
    for name, package in packages.items():
        dest = root / package["directory"]
        if len(package.get("sdk", [])) != 1 or len(sources[package["sdk"][0]]) != 1:
            package["sdk_links"] = dict(status="open", diagnostics=["no unique SDK source inventory"])
            continue
        source, = sources[package["sdk"][0]]
        diagnostics = []
        try:
            index = _profile(dest, index_root, source)
        except ERRORS as error:
            index = {}
            diagnostics.append(str(error))
        endpoints = {}
        for endpoint, row in storage.get("endpoints", {}).items():
            if endpoint.startswith(name + "::"):
                endpoints[endpoint] = links(row["dependency_graph"], source, index, package["imports"], host_rows)
        evidence = dict(scope="Static cross-target candidates only. Dependencies stay open.",
                        endpoints=endpoints, compiler=index.get("identity"), diagnostics=diagnostics)
        path = dest / "sdk-links.json"
        write_json(path, evidence)
        package["sdk_links"] = dict(status="open", sha256=digest(path), diagnostics=diagnostics,
                                    compiler=index.get("identity"), endpoints={
            key: dict(total=len(items), typed=sum(v["status"] == "typed_candidate" for v in items),
                      source=sum(v["status"] in ("source_candidate", "typed_candidate") for v in items),
                      forwarders=sum(v["status"] == "forwarder_candidate" for v in items),
                      uncatalogued=sum(v["status"] == "uncatalogued_forwarder" for v in items),
                      unresolved=sum(v["status"] == "unresolved" for v in items))
            for key, items in endpoints.items()})
