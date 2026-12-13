"""Re-extract Val.is_good offline and replay its word-format proofs on both pins."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from unittest.mock import patch

if __package__:
    from . import lower, native
else:
    import lower
    import native

HERE = Path(__file__).resolve().parent
ABI = HERE.parent / "abi-extraction"
ROOT = HERE.parents[1]
VERSIONS = ("30.0.0", "30.0.1")
INCLUDES = ("soroban_env_common::val", "soroban_env_common::symbol", "soroban_env_common::error",
            "stellar_xdr::generated::sc_error_code", "stellar_xdr::generated::sc_error_type",
            "core::str::error::Utf8Error")
MODULES = ("Admission", "Native", "Fields", "Symbol", "Error", "Format", "Check", "Decoded", "Handles", "Export", "Returns")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_mir(data, version):
    translated = data["translated"]
    files = {f["id"]: f for f in translated["files"] if f}
    expected = {("val.rs", "is_good", 666), ("val.rs", "from_u8", 187),
                ("symbol.rs", "try_from_body", 164), ("error.rs", "try_from", 98)}
    for decl in filter(None, translated["fun_decls"]):
        meta = decl["item_meta"]
        span = meta["span"]["Untagged"]["data"]
        file = files[span["file_id"]]
        path = file["name"]["Local"]
        name = meta["name"][-1].get("Ident", [""])[0]
        key = Path(path).name, name, span["beg"]["line"]
        if key in expected:
            require(file["crate_name"] == "soroban_env_common" and
                    path.endswith(f"/soroban-env-common-{version}/src/{key[0]}"), "wrong source")
            require(isinstance(decl["body"], dict) and "Structured" in decl["body"], f"opaque {key}")
            expected.remove(key)
    require(not expected, f"missing production bodies: {expected}")
    options = dict(translated["options"])
    del options["dest_dir"], options["dest_file"]
    normalized = dict(data, translated=dict(translated, options=options))
    return hashlib.sha256(json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            require(row["name"] not in result, "duplicate theorem")
            result[row["name"]] = hashlib.sha256(row["type"].encode()).hexdigest()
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

    def run(label, args, cwd=out, expected=0):
        log = out / (label + ".log")
        with log.open("w") as stream:
            result = subprocess.run(args, cwd=cwd, env=env, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=900)
        require(result.returncode == expected, f"unexpected {label} status, see {log}")
        return log.read_text()

    tool = Path(os.environ["AENEAS_HOME"]).expanduser().resolve()
    for name, flag in (("charon", "version"), ("aeneas", "-version")):
        require(run(name + "-version", [tool / name, flag]).strip() == pins[name],
                f"unexpected {name} version")
    manifest = (ABI / "abi.toml").read_text().replace("=30.0.0", "=" + version)
    (out / "Cargo.toml").write_text(manifest)
    shutil.copyfile(ABI / f"{version}.lock", out / "Cargo.lock")
    shutil.copyfile(HERE / "abi.rs", out / "abi.rs")
    llbc = out / "admission.llbc"
    run("charon", [tool / "charon", "cargo", "--preset=aeneas", "--duplicate-defaulted-methods",
                   *(part for name in INCLUDES for part in ("--include", name)),
                   "--dest-file", llbc, "--", "--locked", "--lib"])
    require(verify_mir(json.loads(llbc.read_text()), version) == lock["mir"], "MIR changed")
    # Only the guarded u8-to-Tag transmute may fail. Also pin the complete partial file.
    log = run("aeneas", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false",
                        "-dest", out, "admission.llbc"], expected=1)
    require("Invalid input for unop: transmute<soroban_env_common::val::Tag> on u8" in log and
            "1 errors, including 1 unique errors" in log, "unexpected translation diagnostics")
    generated = out / "Admission.lean"
    require(digest(generated) == lock["raw"], "raw extraction changed")
    generated.rename(out / "Raw.lean")
    generated.write_text(lower.lower((out / "Raw.lean").read_text()))
    require(digest(generated) == lock["generated"], "lowered extraction changed")
    with patch.dict(os.environ, env, clear=True):
        native.generate(out)
    require(digest(out / "Native.lean") == lock["native"], "native observations changed")
    run("build", ["lake", "build", "SorobanLean.Host.GuestAbi", "SorobanLean.ProofAudit",
                  "SorobanLean.Wasm.Composition"], ROOT)
    env["LEAN_PATH"] = str(out)
    logs = []
    for module in MODULES:
        src = out if module in ("Admission", "Native") else HERE
        logs.append(run(module, ["lake", "env", "lean", "--root=" + str(src),
                                 "-o", out / (module + ".olean"), src / (module + ".lean")],
                        ROOT / "aeneas-bridge"))
    require(statements("\n".join(logs)) == pins["statements"], "theorems changed")
    require(digest(generated) == lock["generated"], "extraction changed during proof")
    require(digest(out / "Native.lean") == lock["native"], "observations changed during proof")


def check(out):
    pins = json.loads((HERE / "pins.json").read_text())
    verify_sources(pins)
    out.mkdir(parents=True)
    for version in VERSIONS:
        check_version(out, version, pins)
    verify_sources(pins)
    report = dict(format="srbl-admission-v1", status="proved_under_extraction_assumptions",
                  pins=pins, production_import_equivalence="open",
                  assumptions=["Trusted Charon, Aeneas and scalar semantics, default Linux build.",
                               "Guarded enum transmute lowered by table, checked against 256 native observations.",
                               "Frame lookup and U32 execution are modeled. Production correspondence remains open."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
