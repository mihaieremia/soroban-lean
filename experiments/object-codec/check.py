"""Rebuild soroban-env-common object conversions and check their Lean semantics."""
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
ABI = HERE.parent / "abi-extraction"
VERSIONS = ("30.0.1",)
METHODS = {
    "object.rs": {"try_from": [13], "get_handle": [27], "as_val": [13],
                  "try_convert": [15], "is_val_type": [16], "unchecked_from_val": [20]},
    "val.rs": {"from_payload": [711], "get_major": [782], "get_body": [732],
               "get_tag_u8": [721], "is_object": [787], "u8_is_object": [177], "try_convert": [407]},
}
MACROS = {"as_val": 143, "try_from": 49}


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
    manifest = (ABI / "abi.toml").read_text().replace("=30.0.0", "=" + version)
    (out / "Cargo.toml").write_text(manifest.replace("srbl-abi", "srbl-object-codec").replace("abi.rs", "object.rs"))
    (out / "Cargo.lock").write_text((ABI / f"{version}.lock").read_text().replace("srbl-abi", "srbl-object-codec"))
    shutil.copyfile(HERE / "object.rs", out / "object.rs")
    metadata = json.loads(run("metadata", ["cargo", "metadata", "--offline", "--locked",
                                          "--filter-platform", "x86_64-unknown-linux-gnu",
                                          "--format-version", "1"]))
    crate, = [Path(p["manifest_path"]).parent / "src" for p in metadata["packages"]
              if p["name"] == "soroban-env-common" and p["version"] == version]

    def check_crate():
        for path, h in pins["crate"].items():
            require(digest(crate / path) == h, f"dependency source changed: {path}")
        require(digest(out / "object.rs") == digest(HERE / "object.rs"), "wrapper changed")

    check_crate()
    llbc = out / "object.llbc"
    run("charon", [tool / "charon", "cargo", "--preset=aeneas", "--duplicate-defaulted-methods",
                   "--include", "soroban_env_common::val", "--include", "soroban_env_common::object",
                   "--dest-file", llbc, "--", "--locked", "--lib"])
    check_crate()
    require(verify_mir(json.loads(llbc.read_text()), version) == lock["mir"], "MIR changed")
    run("aeneas", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false",
                   "-dest", out, "object.llbc"])
    generated = out / "Object.lean"
    require(digest(generated) == lock["generated"], "extraction changed")
    run("build", ["lake", "build", "SorobanLean.Host.Value", "SorobanLean.ProofAudit"], ROOT)
    run("generated", ["lake", "env", "lean", "--root=" + str(out), "-o", out / "Object.olean",
                      generated], BRIDGE)
    env["LEAN_PATH"] = str(out)
    proof = run("proof", ["lake", "env", "lean", "--root=" + str(HERE), "-o", out / "ObjectProof.olean",
                          HERE / "ObjectProof.lean"], BRIDGE)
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
    report = dict(format="srbl-object-codec-v1", status="proved_under_extraction_assumptions",
                  pins=pins, methods=METHODS, production_import_equivalence="open",
                  assumptions=["Trusted Charon, Aeneas and scalar semantics, default Linux build.",
                               "Tag-only conversions are separate from host integrity checks.",
                               "No table lookup, handle provenance or minor-field check."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
