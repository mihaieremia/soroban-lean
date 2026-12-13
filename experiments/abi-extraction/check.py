"""Rebuild soroban-env-common scalar conversions and check their Lean semantics."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGE = ROOT / "aeneas-bridge"
VERSIONS = ("30.0.0", "30.0.1")
# Include the macro invocation and the source of the generated method.
METHODS = {
    "num.rs": {"from_u32": [17], "from_i32": [22], "to_val": [12, 13]},
    "val.rs": {"get_payload": [706], "from_payload": [711], "from_body_and_tag": [754],
               "from_major_minor_and_tag": [760], "get_body": [732], "get_major": [782],
               "get_tag_u8": [721], "has_tag": [747], "from_bool": [797], "from_void": [792],
               "shallow_eq": [716], "is_void": [803], "to_val": [294, 312], "try_from": [417, 418, 419],
               "try_convert": [407, 500, 511, 522], "is_val_type": [492, 513, 524],
               "unchecked_from_val": [496, 517, 528]},
}
MACROS = {"to_val": 147, "try_from": 49}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    return sha(path.read_bytes())


def verify_mir(data, version):
    translated = data["translated"]
    files = {f["id"]: f for f in translated["files"] if f}

    def source(span):
        file = files[span["file_id"]]
        path = file["name"]["Local"]
        name = Path(path).name
        require(file["crate_name"] == "soroban_env_common" and
                path.endswith(f"/soroban-env-common-{version}/src/{name}"), "wrong source")
        return name, span["beg"]["line"]

    expected = {(file, name, line) for file, defs in METHODS.items()
                for name, lines in defs.items() for line in lines}
    seen = set()
    for decl in filter(None, translated["fun_decls"]):
        meta = decl["item_meta"]
        name = meta["name"][-1].get("Ident", [""])[0]
        if meta["is_local"] or not any(name in defs for defs in METHODS.values()):
            continue
        span = meta["span"]["Untagged"]
        file, line = source(span["data"])
        key = file, name, line
        require(key in expected and key not in seen, f"wrong origin {key}")
        require(isinstance(decl["body"], dict) and "Structured" in decl["body"], f"opaque {key}")
        if name in MACROS:
            require(source(span["generated_from_span"]) == ("wrapper_macros.rs", MACROS[name]),
                    "wrong generated body")
        seen.add(key)
    require(expected == seen, "missing production bodies")
    # Only the output path options are specific to the replay directory.
    options = dict(translated["options"])
    del options["dest_dir"], options["dest_file"]
    normalized = dict(data, translated=dict(translated, options=options))
    return sha(json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode())


def disambiguate(raw):
    # The Rust wrapper struct shadows Lean's builtin Bool in generated signatures.
    old = b"soroban_env_common.val.Bool"
    require(raw.count(old) == 5 and old + b"Val" not in raw, "unexpected Bool references")
    return raw.replace(old, old + b"Val")


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            require(row["name"] not in result, "duplicate theorem")
            result[row["name"]] = sha(row["type"].encode())
    return result


def verify_sources(pins):
    for path, h in pins["sources"].items():
        require(digest(ROOT / path) == h, f"source changed: {path}")


def check_version(base, version, pins):
    out = base / version
    out.mkdir()
    lock = pins["versions"][version]
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="3",
               CARGO_TARGET_DIR=str(base / "target"), LEAN_NUM_THREADS="3")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)

    def run(label, args, cwd=out):
        log = out / (label + ".log")
        # Cargo can print cache-lock progress on stderr during parallel replays.
        with log.open("w") as stream, log.with_suffix(".stderr").open("w") as diagnostics:
            result = subprocess.run(args, cwd=cwd, env=env, stdout=stream,
                                    stderr=diagnostics if label == "metadata" else subprocess.STDOUT,
                                    timeout=900)
        require(result.returncode == 0, f"{label} failed, see {log}")
        return log.read_text()

    tool = Path(os.environ["AENEAS_HOME"]).expanduser().resolve()
    for name, flag in (("charon", "version"), ("aeneas", "-version")):
        require(run(name + "-version", [tool / name, flag]).strip() == pins[name],
                f"unexpected {name} version")
    manifest = (HERE / "abi.toml").read_text().replace("=30.0.0", "=" + version)
    (out / "Cargo.toml").write_text(manifest)
    shutil.copyfile(HERE / f"{version}.lock", out / "Cargo.lock")
    shutil.copyfile(HERE / "abi.rs", out / "abi.rs")
    metadata = json.loads(run("metadata", ["cargo", "metadata", "--offline", "--locked",
                                          "--filter-platform", "x86_64-unknown-linux-gnu",
                                          "--format-version", "1"]))
    crate, = [Path(p["manifest_path"]).parent / "src" for p in metadata["packages"]
              if p["name"] == "soroban-env-common" and p["version"] == version]

    def check_crate():
        for path, h in pins["crate"].items():
            require(digest(crate / path) == h, f"dependency source changed: {path}")
        require(digest(out / "abi.rs") == digest(HERE / "abi.rs"), "wrapper changed")

    check_crate()
    llbc = out / "abi.llbc"
    run("charon", [tool / "charon", "cargo", "--preset=aeneas", "--duplicate-defaulted-methods",
                   "--include", "soroban_env_common::val", "--include", "soroban_env_common::num",
                   "--dest-file", llbc, "--", "--locked", "--lib"])
    check_crate()
    require(verify_mir(json.loads(llbc.read_text()), version) == lock["mir"], "MIR changed")
    run("aeneas", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false",
                   "-dest", out, "abi.llbc"])
    generated = out / "Abi.lean"
    raw = generated.read_bytes()
    require(sha(raw) == lock["raw"], "raw extraction changed")
    (out / "Raw.lean").write_bytes(raw)
    generated.write_bytes(disambiguate(raw))
    require(digest(generated) == lock["generated"], "normalized extraction changed")
    run("build", ["lake", "build", "SorobanLean.Host.LedgerImport", "SorobanLean.SDK.ScalarCodec"], ROOT)
    run("generated", ["lake", "env", "lean", "--root=" + str(out), "-o", out / "Abi.olean",
                      generated], BRIDGE)
    env["LEAN_PATH"] = str(out)
    proof = run("proof", ["lake", "env", "lean", HERE / "Conversion.lean"], BRIDGE)
    require(statements(proof) == pins["statements"], "theorems changed")
    require(digest(generated) == lock["generated"], "extraction changed during proof")
    check_crate()


def check(out):
    pins = json.loads((HERE / "pins.json").read_text())
    verify_sources(pins)
    out.mkdir(parents=True)
    for version in VERSIONS:
        check_version(out, version, pins)
    verify_sources(pins)
    report = dict(format="srbl-abi-extraction-v1", status="proved_under_extraction_assumptions",
                  pins=pins, methods=METHODS, production_import_equivalence="open",
                  assumptions=["Trusted Charon, Aeneas and scalar semantics, default Linux build.",
                               "Tag-only conversions are separate from host integrity checks.",
                               "SDK bridge uses the decoded model for canonical values.",
                               "The deadline bridge assumes the modeled ledger and charge trace."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
