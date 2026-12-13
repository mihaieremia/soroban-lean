"""Re-extract production error operations and callback precedence, offline."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from project import abstract, projection, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST = ROOT / "experiments/wasm/host30"
INCLUDES = ("soroban_env_host::host::error",
            "soroban_env_host::host::{soroban_env_common::env::EnvBase}::augment_err_result",
            "soroban_env_common::val", "soroban_env_common::error",
            "stellar_xdr::generated::sc_error_type", "stellar_xdr::generated::sc_error_code")
TARGET = "soroban_env_host::vm::dispatch::get_ledger_sequence"
ORIGINS = {
    "augment_err_result": ("host", "host.rs", 895),
    "from": ("host", "host/error.rs", 174),
    "maybe_get_debug_info": ("host", "host/error.rs", 318),
    "from_type_and_code": ("common", "error.rs", 311),
    "from_major_minor": ("common", "error.rs", 23),
    "from_major_minor_and_tag": ("common", "val.rs", 760),
    "from_body_and_tag": ("common", "val.rs", 754),
    "get_payload": ("common", "val.rs", 706),
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    files = [HERE / name for name in ("host.rs", "project.py", "FailureFacts.lean",
                                      "FailureTail.lean", "Precedence.lean")]
    files += [HOST / "host.lock", HOST / "Cargo.toml", ROOT / "SorobanLean/Host/GuestAbi.lean",
              HERE.parent / "BOUNDARY.md"]
    return {str(p.relative_to(ROOT)): digest(p) for p in files}


def mir_digest(data):
    translated = data["translated"]
    options = dict(translated["options"])
    del options["dest_dir"], options["dest_file"]
    normalized = dict(data, translated=dict(translated, options=options))
    return hashlib.sha256(json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def origins(data):
    translated = data["translated"]
    found = set()
    for f in filter(None, translated["fun_decls"]):
        meta = f["item_meta"]
        name = meta["name"][-1].get("Ident", [""])[0]
        if name not in ORIGINS:
            continue
        crate, path, line = ORIGINS[name]
        span = meta["span"]["Untagged"]["data"]
        src = translated["files"][span["file_id"]]
        if src["name"]["Local"].endswith(f"/soroban-env-{crate}-30.0.1/src/{path}"):
            require(not meta["is_local"] and src["crate_name"] == f"soroban_env_{crate}"
                    and span["beg"]["line"] == line and name not in found
                    and isinstance(f["body"], dict) and "Structured" in f["body"],
                    f"missing production body {name}")
            found.add(name)
    require(found == set(ORIGINS), "incomplete production extraction")


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            require(row["name"] not in result, "duplicate theorem")
            result[row["name"]] = hashlib.sha256(row["type"].encode()).hexdigest()
    return result


def check(out):
    pins = json.loads((HERE / "pins.json").read_text())
    require(sources() == pins["sources"], "inputs changed")
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2",
               CARGO_TARGET_DIR=str(out / "target"), LEAN_NUM_THREADS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)

    def run(label, args, cwd=out):
        log = out / (label + ".log")
        with log.open("w") as stream:
            subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                           check=True, timeout=1800)
        return log.read_text()

    tool = Path(os.environ["AENEAS_HOME"]).expanduser().resolve()
    for name, flag in (("charon", "version"), ("aeneas", "-version")):
        require(run(name, [tool / name, flag]).strip() == pins[name], f"unexpected {name}")
    manifest = (HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"')
    for key, args in (
        ("dispatch", ["--start-from", TARGET, "--include", TARGET]),
        ("failure", [*(x for n in INCLUDES for x in ("--include", n)),
                     "--opaque", "soroban_env_host::host::error::DebugInfo"]),
    ):
        work = out / key
        work.mkdir()
        if key == "dispatch":
            (work / "host.rs").write_text("extern crate soroban_env_host;\n")
        else:
            manifest = manifest.replace("[lib]", '[lib]\nname = "srbl_failure"')
            shutil.copyfile(HERE / "host.rs", work / "host.rs")
        (work / "Cargo.toml").write_text(manifest)
        shutil.copyfile(HOST / "host.lock", work / "Cargo.lock")
        raw = out / (key + ".llbc")
        run(key, [tool / "charon", "cargo", "--preset=aeneas", *args,
                  "--dest-file", raw, "--", "--locked", "--lib"], work)
        data = json.loads(raw.read_text())
        require(mir_digest(data) == pins[key], f"{key} MIR changed")
        if key == "dispatch":
            (out / "Branches.lean").write_text(projection(data))
        else:
            origins(data)
    run("extract", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false",
                    "failure.llbc"])
    (out / "General.lean").write_text(abstract((out / "Failure.lean").read_text()))

    def generated():
        return {file: digest(out / file) for file in ("Failure.lean", "General.lean", "Branches.lean")}

    require(generated() == pins["generated"], "translation or projection changed")
    run("build", ["lake", "build", "SorobanLean.Host.GuestAbi", "SorobanLean.ProofAudit"], ROOT)
    env["LEAN_PATH"] = str(out)
    logs = []
    for name in ("General", "FailureFacts", "FailureTail", "Branches", "Precedence"):
        src = out if name in ("General", "Branches") else HERE
        logs.append(run(name, ["lake", "env", "lean", "--root=" + str(src),
                              "-o", out / (name + ".olean"), src / (name + ".lean")],
                        ROOT / "aeneas-bridge"))
    require(statements("\n".join(logs)) == pins["statements"], "theorems changed")
    require(generated() == pins["generated"] and sources() == pins["sources"], "inputs changed")
    report = dict(format="srbl-x3-failure-v1", status="conditional", pins=pins,
                  production_import_equivalence="open", target="x.3",
                  assumptions=["Trusted pinned Charon, Aeneas, scalar semantics and LLBC projection.",
                               "Host and DebugInfo types universally parameterized.",
                               "Normal post-augmentation error edges only. No unwind semantics.",
                               "Escalation, diagnostic writes, Trap conversion, caller access and refill are adapters.",
                               "No proof of outer transaction rollback or concrete frame preservation."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
