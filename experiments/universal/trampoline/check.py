"""Offline replay of the x.3 singleton tuple trampoline projection."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DISPATCH = HERE.parent / "dispatch"
HOST = ROOT / "experiments/wasm/host30"
sys.path.insert(0, str(DISPATCH))
from lower import SLICES, project, signature
from project import require

CRATES = {"host": "soroban-env-host-30.0.1", "wasmi": "soroban-wasmi-29.0.0", "core": "wasmi_core-0.13.0"}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path):
    return json.loads(path.read_text())


def local():
    return {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in
            (HERE / "Trampoline.lean", HERE / "lower.py", HERE / "check.py",
             DISPATCH / "project.py", DISPATCH / "pins.json", HOST / "host.lock",
             HOST / "Cargo.toml", ROOT / "SorobanLean/ProofAudit.lean", ROOT / "lean-toolchain")}


def load_registration(dispatch):
    mir = read(dispatch / "registration.llbc")
    options = mir["translated"]["options"]
    del options["dest_dir"], options["dest_file"]
    require(digest(json.dumps(mir, sort_keys=True, separators=(",", ":")).encode())
            == read(DISPATCH / "pins.json")["mir"]["registration"], "stale registration")
    return signature(mir["translated"])


def registry(out, env):
    shutil.copyfile(HOST / "Cargo.toml", out / "Cargo.toml")
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")
    (out / "main.rs").write_text("fn main() {}\n")
    meta = json.loads(subprocess.check_output(
        ["cargo", "metadata", "--offline", "--locked", "--format-version", "1",
         "--filter-platform", "x86_64-unknown-linux-gnu"], cwd=out, env=env))
    crates = {p["name"] + "-" + p["version"]: Path(p["manifest_path"]).parent
              for p in meta["packages"] if p["source"] == "registry+https://github.com/rust-lang/crates.io-index"}
    files = {}
    for key in SLICES:
        alias, filename = key.split("/", 1)
        files[key] = (crates[CRATES[alias]] / "src" / filename).read_bytes()
    return files


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            require(row["name"] not in result, "duplicate theorem")
            result[row["name"]] = digest(row["type"].encode())
    require(len(result) == 8, "missing theorem")
    return result


def check(dispatch, out):
    pins = read(HERE / "pins.json")
    require(local() == pins["sources"], "stale inputs")
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)
    sig = load_registration(dispatch)
    files = registry(out, env)
    require({k: digest(v) for k, v in files.items()} == pins["registry"], "changed registry")
    sources = {k: v.decode() for k, v in files.items()}
    wrapped = project(sources, *sig)
    require(digest(wrapped.encode()) == pins["wrapped"], "generated constants differ")

    def run(label, args, expected=0):
        log = out / (label + ".log")
        with log.open("w") as stream:
            result = subprocess.run(args, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                    timeout=240)
        require(result.returncode == expected, f"unexpected exit, see {log}")
        return log.read_text()

    def replay(directory, body, negative=False):
        directory.mkdir(exist_ok=True)
        (directory / "Wrapped.lean").write_text(body)
        shutil.copyfile(HERE / "Trampoline.lean", directory / "Trampoline.lean")
        env["LEAN_PATH"] = str(directory)
        for module in ("Wrapped", "Trampoline"):
            log = run(("positive" if directory == out else directory.name) + "-" + module,
                      ["lake", "env", "lean", "--root=" + str(directory),
                       "-o", directory / (module + ".olean"), directory / (module + ".lean")],
                      int(negative and module == "Trampoline"))
        return log

    run("build", ["lake", "build", "SorobanLean.ProofAudit"])
    require(statements(replay(out, wrapped)) == pins["statements"], "theorem drift")
    controls = {}
    for label, file, before, after, required in [
        ("guest", "wasmi/engine/mod.rs", "Some(&instance),", "None,", "mk ctx none"),
        ("cleanup", "wasmi/engine/stack/mod.rs", "self.values.drop(delta);\n                error",
         "error", "⊢ False")]:
        changed = dict(sources)
        changed[file] = changed[file].replace(before, after)
        mutant = project(changed, *sig)
        require(mutant != wrapped, "control inactive")
        log = replay(out / label, mutant, True)
        require("unsolved goals" in log and required in log and "heartbeat" not in log, "unexpected rejection")
        controls[label] = "rejected_by_lean"
    changed = dict(sources)
    key = "wasmi/linker.rs"
    changed[key] = changed[key].replace("&found_type != expected_type", "&found_type == expected_type")
    try:
        project(changed, *sig)
    except ValueError as exc:
        require("found_type != expected_type" in str(exc), "unexpected mismatch")
        controls["type_guard"] = "rejected_by_recognizer"
    else:
        raise ValueError("type guard inversion accepted")
    require(local() == pins["sources"], "changed during replay")
    report = dict(format="srbl-x3-trampoline-v1", status="conditional_segment", import_id="x.3",
                  pins=pins, controls=controls, production_import_equivalence="open",
                  assumptions=["Trusted Charon registration, tuple specialization and source projection.",
                               "Successful other slots, valid store and arena handles, signature lookup, caller adapter.",
                               "Wasm guest path with representable stack maximum and successful memory allocation."],
                  open=["General Rust semantics, interning and store implementation, frame execution and trap tagging.",
                        "Callback semantics, metering, caller aliasing and rollback."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["status"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--dispatch", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    check(args.dispatch.resolve(), args.out.resolve())
