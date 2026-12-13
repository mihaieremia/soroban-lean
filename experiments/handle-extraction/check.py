"""Fresh offline extraction of handle operations and composition with admission."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HOST = HERE.parent / "wasm" / "host30"
METHODS = {"is_relative_object_handle": 353, "handle_to_index": 357}
PREFIX = "soroban_env_host::host_object"
VERSION = "30.0.1"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def mir_digest(data):
    translated = data["translated"]
    options = dict(translated["options"])
    del options["dest_dir"], options["dest_file"]
    normalized = dict(data, translated=dict(translated, options=options))
    return hashlib.sha256(json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def roots(original):
    """Mark exactly the two dependency functions as Aeneas extraction roots."""
    data = deepcopy(original)
    translated = data["translated"]
    files = {f["id"]: f for f in translated["files"] if f}
    pending = dict(METHODS)
    for decl in filter(None, translated["fun_decls"]):
        if not isinstance(decl["body"], dict):
            continue
        meta = decl["item_meta"]
        name = meta["name"][-1]["Ident"][0]
        expected = [{"Ident": [part, 0]} for part in (*PREFIX.split("::"), name)]
        span = meta["span"]["Untagged"]["data"]
        source = files[span["file_id"]]
        require(name in pending and meta["name"] == expected and not meta["is_local"]
                and "Structured" in decl["body"] and span["beg"]["line"] == pending[name]
                and source["crate_name"] == "soroban_env_host"
                and source["name"]["Local"].endswith(f"/soroban-env-host-{VERSION}/src/host_object.rs"),
                f"unexpected body {name}")
        del pending[name]
        meta["is_local"] = True
    require(not pending, "missing production bodies")
    return data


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


def check(out):
    pins = json.loads((HERE / "pins.json").read_text())
    verify_sources(pins)
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="3",
               CARGO_TARGET_DIR=str(out / "target"), LEAN_NUM_THREADS="3")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)

    def run(label, args, cwd=out):
        log = out / (label + ".log")
        with log.open("w") as stream:
            subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                           check=True, timeout=1800)
        return log.read_text()

    def dependency(name):
        run(name, [sys.executable, "-B", HERE.parent / name / "check.py", "--out", out / name])
        report = json.loads((out / name / "report.json").read_text())
        require(report["status"] == "proved_under_extraction_assumptions", name)

    tool = Path(os.environ["AENEAS_HOME"]).expanduser().resolve()
    manifest = (HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"')
    (out / "Cargo.toml").write_text(manifest)
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")
    (out / "host.rs").write_text("extern crate soroban_env_host;\n")
    with ThreadPoolExecutor(max_workers=2) as pool:
        deps = [pool.submit(dependency, name) for name in ("admission", "object-codec")]
        raw = out / "handles.llbc"
        run("charon", [tool / "charon", "cargo", "--preset=aeneas",
                       *(x for name in METHODS for x in ("--start-from", f"{PREFIX}::{name}")),
                       "--include", PREFIX, "--dest-file", raw, "--", "--locked", "--lib"])
        data = json.loads(raw.read_text())
        require(mir_digest(data) == pins["original"], "production MIR changed")
        modified = roots(data)
        require(mir_digest(modified) == pins["roots"], "extraction roots changed")
        (out / "production.llbc").write_text(json.dumps(modified))
        run("aeneas", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false",
                       "production.llbc"])
        generated = out / "Production.lean"
        require(digest(generated) == pins["generated"], "production translation changed")
        for job in deps:
            job.result()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, out / "admission" / VERSION,
                                                out / "object-codec" / VERSION]))
    for name, src in (("Production", out), ("Lookup", HERE)):
        log = run(name, ["lake", "env", "lean", "--root=" + str(src),
                         "-o", out / (name + ".olean"), src / (name + ".lean")], ROOT / "aeneas-bridge")
    require(statements(log) == pins["statements"], "theorems changed")
    require(digest(generated) == pins["generated"], "translation changed during replay")
    verify_sources(pins)
    report = dict(format="srbl-handle-lookup-v1", status="proved_under_extraction_assumptions",
                  pins=pins, version=VERSION, production_import_equivalence="open",
                  assumptions=["Trusted Charon, Aeneas and scalar semantics on the pinned build.",
                               "Only two is_local metadata flags changed for dependency extraction.",
                               "Uses admission's finite tag lowering and extracted object conversion.",
                               "Table access, errors, metering and host control flow remain modeled."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
