"""Offline compiler-visible SDK inventory. Run with --out NEW_DIR, then reuse --lock NEW_DIR/Cargo.lock.

Select one target and one comma-separated SDK feature set per run. Wasm uses
the pinned rust-src and the installed Stellar CLI version for SDK build checks.
This produces documentation, not a deployable artifact. External crates and
hidden items are excluded. No declaration grants proof credit.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import shutil
import tomllib

TOOLCHAIN = "nightly-2026-11-25"
TARGET = "x86_64-unknown-linux-gnu"
WASM = "wasm32v1-none"
FEATURES = {"alloc", "docs", "hazmat", "hazmat-crypto", "hazmat-address", "testutils"}
SDK = "30.0.0"
CHECKSUM = "80af0935fffbfbc58a2ea9ff69ad2922fbc7f5253748f5d8b00803837d6c0bc5"
MANIFEST = f"""[package]
name="inventory"
version="0.0.0"
edition="2021"
[dependencies]
soroban-sdk="={SDK}"
[workspace]
"""


def selection(target, features):
    if target not in (TARGET, WASM):
        raise ValueError("unsupported target")
    names = sorted(set(features))
    if set(names) - FEATURES:
        raise ValueError(f"unknown SDK feature, choose from {sorted(FEATURES)}")
    if target == WASM and "testutils" in names:
        raise ValueError("SDK testutils is unavailable on Wasm")
    return names


def manifest(features):
    if not features:
        return MANIFEST
    return MANIFEST.replace(f'"={SDK}"', f'{{version="={SDK}", features={json.dumps(features)}}}')


def resolved_features(tree, features):
    match = re.fullmatch(rf"soroban-sdk v{re.escape(SDK)}(?: ([a-z,-]*))?", tree.strip())
    if not match:
        raise ValueError("unexpected SDK feature graph")
    resolved = set(filter(None, (match.group(1) or "").split(",")))
    expected = set(features)
    if "hazmat" in expected:
        expected.update(("hazmat-address", "hazmat-crypto"))
    if resolved != expected:
        raise ValueError(f"unexpected resolved SDK features {sorted(resolved)}")
    return sorted(resolved)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(value):
    return digest(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())


def check_lock(data):
    entries = [p for p in tomllib.loads(data.decode())["package"] if p["name"] == "soroban-sdk"]
    if len(entries) != 1 or entries[0]["version"] != SDK or entries[0].get("checksum") != CHECKSUM:
        raise ValueError("unexpected SDK version or registry checksum")


def inventory(doc, target=TARGET, features=()):
    features = selection(target, features)
    if (doc["format_version"] != 61 or doc["crate_version"] != SDK or doc["includes_private"]
            or doc["target"]["triple"] != target):
        raise ValueError("unexpected rustdoc version, SDK, target or visibility")
    index = doc["index"]
    root = index[str(doc["root"])]
    if root["name"] != "soroban_sdk" or not root["inner"]["module"]["is_crate"]:
        raise ValueError("expected soroban_sdk crate root")

    def canonical(value):
        if isinstance(value, list):
            return [canonical(x) for x in value]
        if isinstance(value, dict):
            return {k: ("::".join(doc["paths"][str(v)]["path"]) if str(v) in doc["paths"] else None)
                    if k == "id" else canonical(v) for k, v in value.items()}
        return value

    def path(item):
        return "::".join(doc["paths"].get(str(item["id"]), {}).get("path", [item["name"]]))

    owners = {}
    for item in index.values():
        if item["crate_id"] != root["crate_id"]:
            continue
        kind, data = next(iter(item["inner"].items()))
        if kind == "impl" and not data["is_synthetic"] and data["blanket_impl"] is None:
            receiver = canonical(data["for"])
            owner = receiver.get("resolved_path", {}).get("id") or receiver.get("primitive") or "<type>"
            trait = canonical(data["trait"])
            context = dict(receiver=receiver, trait=trait, generics=canonical(data["generics"]))
            for child in data["items"]:
                owners[child] = (owner, "trait_impl" if trait else "inherent", context)
        elif kind == "trait" and item["visibility"] == "public":
            for child in data["items"]:
                owners[child] = (path(item), "trait", {})
        elif kind == "enum" and item["visibility"] == "public":
            for child in data["variants"]:
                owners[child] = (path(item), "enum", {})
        elif kind == "struct" and item["visibility"] == "public" and isinstance(data["kind"], dict):
            for child in data["kind"].get("plain", {}).get("fields", []):
                owners[child] = (path(item), "struct", {})
        elif kind == "module":
            for child in data["items"]:
                owners[child] = (path(item), "module", {})

    rows = []
    for item in index.values():
        if item["crate_id"] != root["crate_id"] or item["id"] == doc["root"]:
            continue
        kind, data = next(iter(item["inner"].items()))
        owner, scope, context = owners.get(item["id"], (None, "declaration", {}))
        if kind == "impl" or (kind == "use" and scope != "module"):
            continue
        if not (item["visibility"] == "public" or
                (item["visibility"] == "default" and scope in ("trait", "trait_impl", "enum"))):
            continue
        name = data["name"] if kind == "use" else item["name"]
        if not name:
            continue
        label = f"{owner}::{name}" if owner else path(item)
        row = dict(kind=kind, path=label, scope=scope, correspondence="open")
        if context:
            row["impl"] = context
        if kind in ("function", "use", "assoc_type", "assoc_const", "type_alias"):
            row["definition"] = canonical(data)
        if item["span"]:
            span = item["span"]
            filename = span["filename"].split(f"soroban-sdk-{SDK}/")[-1]
            row["location"] = dict(file=Path(filename).name if Path(filename).is_absolute() else filename,
                                   start=span["begin"], end=span["end"])
        row["sha256"] = fingerprint(row)
        rows.append(row)
    if not rows:
        raise ValueError("empty API")
    rows.sort(key=lambda r: (r["path"], r["kind"], r["sha256"]))
    return dict(format="srbl-sdk-inventory-v1", sdk=SDK, checksum=CHECKSUM, target=target,
                features=",".join(features) or "default", toolchain=TOOLCHAIN, rustdoc_format=61,
                scope="Public rustdoc graph, local declarations and reexport edges only",
                correspondence="open", counts=dict(Counter(r["kind"] for r in rows)),
                functions=dict(Counter(r["scope"] for r in rows if r["kind"] == "function")),
                entries=len(rows), api_sha256=fingerprint(rows), items=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--lock", type=Path, help="Reuse a previous inventory's offline Cargo.lock")
    parser.add_argument("--target", choices=(TARGET, WASM), default=TARGET)
    parser.add_argument("--features", help="Comma-separated additional SDK features")
    args = parser.parse_args()
    try:
        features = selection(args.target, args.features.split(",") if args.features is not None else [])
    except ValueError as exc:
        parser.error(str(exc))
    result = build(args.out, args.target, features, args.lock)
    print(json.dumps({k: v for k, v in result.items() if k != "items"}, sort_keys=True))


def build(out, target=TARGET, features=(), lockfile=None, *, cache=None, jobs=3):
    """Build one pinned rustdoc inventory, optionally sharing sequential Cargo outputs."""
    features = selection(target, features)
    out = out.resolve()
    out.mkdir(parents=True)
    (out / "src").mkdir()
    (out / "src/lib.rs").touch()
    source = manifest(features).encode()
    (out / "Cargo.toml").write_bytes(source)
    cargo_target = Path(cache).resolve() if cache else out / "target"
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_TARGET_DIR=str(cargo_target),
               RUSTUP_TOOLCHAIN=TOOLCHAIN, RUSTUP_AUTO_INSTALL="0")
    for key in ("RUSTFLAGS", "RUSTDOCFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_ENCODED_RUSTDOCFLAGS",
                "RUSTC", "RUSTDOC", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "STELLAR_CLI_VERSION"):
        env.pop(key, None)

    def run(*argv):
        return subprocess.check_output(argv, cwd=out, env=env, text=True)

    lock = out / "Cargo.lock"
    if lockfile:
        lock.write_bytes(lockfile.read_bytes())
    else:
        run("cargo", "generate-lockfile", "--offline")
    data = lock.read_bytes()
    check_lock(data)
    common = ["--offline", "--locked", "--target", target, "-p", "soroban-sdk"]
    tree = run("cargo", "tree", *common, "--depth", "0", "-e", "normal", "--format", "{p} {f}")
    resolved = resolved_features(tree, features)
    std = []
    stellar = None
    if target == WASM:
        stellar = run("stellar", "--version").splitlines()[0]
        if not stellar.startswith("stellar "):
            raise ValueError("unrecognized Stellar CLI version")
        env["STELLAR_CLI_VERSION"] = stellar.split()[1]
        std = ["-Z", "build-std=core,alloc"]
    run("cargo", "rustdoc", *common, "--lib", *std,
        "-j", str(jobs), "--", "-Z", "unstable-options", "--output-format", "json")
    if lock.read_bytes() != data:
        raise ValueError("Cargo.lock changed")
    doc = cargo_target / target / "doc/soroban_sdk.json"
    if cache:
        copy = out / "target" / target / "doc/soroban_sdk.json"
        copy.parent.mkdir(parents=True)
        shutil.copyfile(doc, copy)
    raw = doc.read_bytes()
    result = inventory(json.loads(raw), target, features)
    result.update(lock_sha256=digest(data), manifest_sha256=digest(source), rustdoc_sha256=digest(raw),
                  resolved_features=resolved, stellar_cli=stellar, build_std=std,
                  compiler=run("rustc", "-Vv").strip(), rustdoc=run("rustdoc", "-Vv").strip())
    (out / "inventory.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result


if __name__ == "__main__":
    main()
