"""Re-extract the pinned x.3 getter, callback and conversion chain offline."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

if __package__:
    from . import parameters
else:
    import parameters

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST30 = ROOT / "experiments/wasm/host30"
TARGET = "x86_64-unknown-linux-gnu"
INCLUDES = ("soroban_env_host::host::{_}::get_ledger_sequence", "soroban_env_host::ledger_info",
            "soroban_env_common::val", "soroban_env_common::num", "core::convert")
HOST = "soroban-env-host-30.0.1/src/host.rs"
NUM = "soroban-env-common-30.0.1/src/num.rs"
VAL = "soroban-env-common-30.0.1/src/val.rs"
METHODS = {(HOST, 1266): "get_ledger_sequence", (HOST, 1267): "call_once",
           (NUM, 56): "from", (VAL, 556): "from", (NUM, 17): "from_u32",
           (VAL, 760): "from_major_minor_and_tag", (NUM, 12): "from",
           (VAL, 754): "from_body_and_tag", (VAL, 34): "MINOR_BITS", (VAL, 21): "TAG_BITS"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def mir_digest(data):
    translated = data["translated"]
    options = dict(translated["options"])
    del options["dest_dir"], options["dest_file"]
    normalized = dict(data, translated=dict(translated, options=options))
    return hashlib.sha256(json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def calls(node):
    if isinstance(node, dict):
        if "Call" in node:
            func = node["Call"]["call"]["func"]["Regular"]["kind"]
            yield func["Fun"] if "Fun" in func else "trait"
        for child in node.values():
            yield from calls(child)
    elif isinstance(node, list):
        for child in node:
            yield from calls(child)


def graph(data):
    translated = data["translated"]
    require([t["key"] for t in translated["target_information"]] == [TARGET], "target changed")
    files = {f["id"]: f for f in translated["files"] if f}
    pending = dict(METHODS)
    rows = []
    for f in filter(None, translated["fun_decls"]):
        meta = f["item_meta"]
        name = meta["name"][-1].get("Ident", [""])[0]
        span = meta["span"]["Untagged"]["data"]
        source = files[span["file_id"]]
        path = source["name"]["Local"]
        line = span["beg"]["line"]
        dep = next((p for p in (HOST, NUM, VAL) if path.endswith("/" + p)), None)
        if (dep, line) in pending:
            require(not meta["is_local"] and source["crate_name"] == dep.split("-30.")[0].replace("-", "_")
                    and pending.pop((dep, line)) == name and isinstance(f["body"], dict), f"source changed at {path}:{line}")
        if name == "with_ledger_info":
            require(dep == HOST and line == 607 and not meta["is_local"] and f["body"] == "Opaque",
                    "unexpected ledger access boundary")
        elif isinstance(f["body"], dict):
            require("Structured" in f["body"], f"unstructured {name}")
        else:
            continue
        rows.append(dict(id=f["def_id"], name=name, source=dep or path, line=line,
                         status="external" if name == "with_ledger_info" else "extracted",
                         calls=list(calls(f["body"]))))
    require(not pending, "incomplete getter extraction")
    by_name = {r["name"]: r for r in rows}
    require(by_name["getter"]["calls"] == [by_name["get_ledger_sequence"]["id"]] and
            by_name["get_ledger_sequence"]["calls"] == [by_name["with_ledger_info"]["id"]] and
            by_name["call_once"]["calls"] == [by_name["into"]["id"]], "unexpected getter calls")
    return rows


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
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2", LEAN_NUM_THREADS="2",
               CARGO_TARGET_DIR=str(out / "target"))
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)

    def run(label, args, cwd=out):
        log = out / (label + ".log")
        with log.open("w") as stream, log.with_suffix(".stderr").open("w") as err:
            diagnostics = err if label == "metadata" else subprocess.STDOUT
            subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=diagnostics,
                           check=True, timeout=1200)
        return log.read_text()

    tool = Path(os.environ["AENEAS_HOME"]).expanduser().resolve()
    for name, flag in (("charon", "version"), ("aeneas", "-version")):
        require(run(name + "-version", [tool / name, flag]).strip() == pins[name], f"unexpected {name}")
    manifest = (HOST30 / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"')
    (out / "Cargo.toml").write_text(manifest)
    shutil.copyfile(HOST30 / "host.lock", out / "Cargo.lock")
    shutil.copyfile(HERE / "host.rs", out / "host.rs")
    metadata = json.loads(run("metadata", ["cargo", "metadata", "--offline", "--locked",
                                          "--filter-platform", TARGET, "--format-version", "1"]))
    crates = {p["name"] + "-" + p["version"]: Path(p["manifest_path"]).parent
              for p in metadata["packages"]}

    def sources():
        for path, digest in pins["sources"].items():
            require(sha(ROOT / path) == digest, f"source changed: {path}")
        for key, digest in pins["crates"].items():
            package, path = key.split("/", 1)
            require(sha(crates[package] / path) == digest, f"crate changed: {key}")
        require(sha(out / "host.rs") == sha(HERE / "host.rs") and
                sha(out / "Cargo.lock") == sha(HOST30 / "host.lock"), "wrapper changed")

    sources()
    llbc = out / "getter.llbc"
    run("charon", [tool / "charon", "cargo", "--preset=aeneas",
                   *(part for path in INCLUDES for part in ("--include", path)),
                   "--dest-file", llbc, "--", "--locked", "--lib"])
    data = json.loads(llbc.read_text())
    require(graph(data) == pins["graph"], "dependency edges changed")
    require(mir_digest(data) == pins["mir"], "MIR changed")
    run("aeneas", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false", "getter.llbc"])
    raw, generated = out / "Raw.lean", out / "Getter.lean"
    generated.rename(raw)
    require(sha(raw) == pins["raw"], "raw translation changed")
    generated.write_text(parameters.abstract(raw.read_text()))
    require(sha(generated) == pins["generated"], "parameterization changed")
    run("build", ["lake", "build", "SorobanLean.Host.Value", "SorobanLean.ProofAudit"], ROOT)
    env["LEAN_PATH"] = str(out)
    for name, src in (("Getter", out), ("GetterProof", HERE)):
        log = run(name, ["lake", "env", "lean", "--root=" + str(src),
                         "-o", out / (name + ".olean"), src / (name + ".lean")], ROOT / "aeneas-bridge")
        require("declarations audited" in log, "missing axiom audit")
    require(statements(log) == pins["statements"], "theorems changed")
    require(sha(raw) == pins["raw"] and sha(generated) == pins["generated"], "translation changed")
    sources()
    report = dict(format="srbl-x3-body-v1", status="proved_under_extraction_assumptions",
                  pins=pins, production_import_equivalence="open", import_id="x.3",
                  assumptions=["Trusted source-to-MIR extraction, Aeneas and scalar semantics.",
                               "Host, caller, error types and with_ledger_info are parameters.",
                               "Getter correctness specializes the accessor to arbitrary read results.",
                               "Dispatch, actual borrowing, diagnostic effects, metering and rollback remain separate."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
