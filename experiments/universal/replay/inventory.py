"""Reconstruct the production interface independently of the model references."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST = ROOT / "experiments/wasm/host30"
TARGET = "x86_64-unknown-linux-gnu"
INDEX = ROOT / "cli/srbl_core/host30.json"
REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"
VERSION = "30.0.1"
TOTAL = 200


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    return sha(path.read_bytes())


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode()


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate key {key}")
        result[key] = value
    return result


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def verify_tree(directory, expected):
    archive = directory.parents[2] / "cache" / directory.parent.name / (directory.name + ".crate")
    require(digest(archive) == expected, f"crate checksum changed: {directory.name}")
    files = set()
    with tarfile.open(archive, "r:gz") as crate:
        for entry in crate:
            if entry.isdir():
                continue
            path = Path(entry.name)
            require(entry.isfile() and path.parts[0] == directory.name and ".." not in path.parts,
                    f"unexpected crate entry: {entry.name}")
            file = directory.parent / path
            require(file not in files and file.read_bytes() == crate.extractfile(entry).read(),
                    f"source disagrees with locked crate: {entry.name}")
            files.add(file)
    actual = set()
    for file in directory.rglob("*"):
        require(not file.is_symlink(), f"unexpected dependency symlink: {file}")
        if file.is_file() and file != directory / ".cargo-ok":
            actual.add(file)
    require(actual == files, f"unexpected files in {directory.name}")
    return len(files)


def graph(data, lock):
    resolved = data["resolve"]
    root = resolved["root"]
    packages = {p["id"]: p for p in data["packages"]}
    nodes = {n["id"]: n for n in resolved["nodes"]}
    require(len(nodes) == len(resolved["nodes"]) == len(data["packages"]) and
            packages.keys() == nodes.keys(), "dependency inventory mismatch")
    require(packages[root]["name"] == "srbl-host30" and packages[root]["source"] is None,
            "wrong host build root")
    reachable = set()
    stack = [root]
    while stack:
        key = stack.pop()
        if key not in reachable:
            reachable.add(key)
            stack.extend(nodes[key]["dependencies"])
    require(nodes.keys() == reachable, "disconnected dependencies")
    checksums = {(p["name"], p["version"]): p["checksum"] for p in lock["package"]
                 if p.get("source") == REGISTRY}
    crates = {}
    for key, package in packages.items():
        if key == root:
            continue
        name = package["name"], package["version"]
        require(package["source"] == REGISTRY and name in checksums and name not in crates,
                f"unexpected resolved package {name}")
        crates[name] = (Path(package["manifest_path"]).parent, checksums[name])
    for name in ("soroban-env-host", "soroban-env-common"):
        require((name, VERSION) in crates, f"wrong {name} version")
    require(not nodes[f"{REGISTRY}#soroban-env-host@{VERSION}"]["features"],
            "unexpected host features")
    # Only the path of the newly created scratch package varies.
    normalized = [dict(node, id="srbl-host30" if key == root else key) for key, node in nodes.items()]
    return crates, sha(canonical(sorted(normalized, key=lambda n: n["id"])))


def inventory(interface, index):
    items = {}
    for module in interface["modules"]:
        if module["name"] == "test":
            continue
        for function in module["functions"]:
            if (function.get("min_supported_protocol", 0) > 30 or
                    function.get("max_supported_protocol", 30) < 30):
                continue
            key = module["export"] + "." + function["export"]
            require(key not in items, f"duplicate production import {key}")
            signature = [function["name"], [a["type"] for a in function["args"]], function["return"]]
            require(key in index and len(index[key]) == 4 and index[key][:3] == signature,
                    f"stale ABI for {key}")
            items[key] = dict(id=key, module=module["name"], name=function["name"],
                              args=function["args"], **{"return": function["return"]},
                              min_supported_protocol=function.get("min_supported_protocol"),
                              max_supported_protocol=function.get("max_supported_protocol"),
                              model_reference=index[key][3])
    require(items.keys() == index.keys() and len(items) == TOTAL, "wrong protocol 30 import set")
    require(index["x.3"][:3] == ["get_ledger_sequence", [], "U32Val"], "wrong first target")
    return [items[key] for key in sorted(items)]


def resolve(out, env, pins):
    out.mkdir()
    for name in ("Cargo.toml", "main.rs", "host.lock"):
        shutil.copyfile(HOST / name, out / ("Cargo.lock" if name == "host.lock" else name))
    raw = subprocess.check_output(["cargo", "metadata", "--offline", "--locked", "--format-version",
                                   "1", "--filter-platform", TARGET], cwd=out, env=env, timeout=120)
    data = json.loads(raw)
    crates, fingerprint = graph(data, tomllib.loads((out / "Cargo.lock").read_text()))
    require(fingerprint == pins["graph"], "locked Cargo graph changed")
    files = sum(verify_tree(directory, checksum) for directory, checksum in crates.values())
    path = crates["soroban-env-common", VERSION][0] / "env.json"
    require(digest(path) == pins["interface"], "unexpected production env.json")
    return inventory(read(path), read(INDEX)), dict(target=TARGET, dependencies=len(crates),
                                                    files=files, graph=fingerprint), crates
