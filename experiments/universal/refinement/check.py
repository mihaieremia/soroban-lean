"""Generate and independently type-check a conditional callback refinement theorem."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST = ROOT / "experiments" / "wasm" / "host30"
INDEX = ROOT / "cli" / "srbl_core" / "host30.json"
TARGET = "x.3"
GETTERS = {TARGET: ("Sequence", "get_ledger_sequence", "getLedgerSequence")}
SOURCES = (HERE / "Simulation.lean", HERE / "Getter.lean.in", HERE.parent / "BOUNDARY.md",
           ROOT / "SorobanLean/ProofAudit.lean", ROOT / "SorobanLean/Host/LedgerContext.lean",
           ROOT / "SorobanLean/Host/Value.lean", ROOT / "lean-toolchain", INDEX,
           HOST / "Cargo.toml", HOST / "host.lock")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    return {str(path.relative_to(ROOT)): digest(path) for path in SOURCES}


def read_unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate key {key}")
        result[key] = value
    return result


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=read_unique)


def generate(key, interface, index):
    namespace, method, getter = GETTERS[key]
    module, export = key.split(".")
    entries = [f for m in interface["modules"] if m["export"] == module
               for f in m["functions"] if f["export"] == export]
    require(len(entries) == 1, f"missing or duplicate {key}")
    entry, = entries
    require(entry["name"] == method and entry["args"] == [] and entry["return"] == "U32Val"
            and not {"min_supported_protocol", "max_supported_protocol"}.intersection(entry),
            "getter signature or protocol bounds changed")
    require(index[key] == [method, [], "U32Val", f"Host.LedgerContext.{getter}"],
            "unrecognized Lean getter binding")
    text = (HERE / "Getter.lean.in").read_text()
    for name, value in dict(NAMESPACE=namespace, MODULE=module, EXPORT=export,
                            METHOD=method, GETTER=getter).items():
        require(re.fullmatch(r"[a-zA-Z0-9_]+", value), "invalid substitution")
        text = text.replace(f"@{name}@", value)
    require("@" not in text, "missing substitution")
    return text


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            data = json.loads(line.split(" ", 1)[1], object_pairs_hook=read_unique)
            name = data["name"]
            require(name not in result, f"duplicate theorem {name}")
            result[name] = hashlib.sha256(data["type"].encode()).hexdigest()
    return result


def check(out):
    pins = read(HERE / "pins.json")
    require(sources() == pins["sources"], "pinned inputs changed")
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", LEAN_NUM_THREADS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)

    def run(name, args, cwd=ROOT):
        path = out / (name + ".log")
        with path.open("w") as stream, path.with_suffix(".stderr").open("w") as err:
            diagnostics = err if name == "metadata" else subprocess.STDOUT
            process = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=diagnostics,
                                     timeout=300)
        require(process.returncode == 0, f"{name} failed, see {path}")
        return path.read_text()

    shutil.copyfile(HOST / "Cargo.toml", out / "Cargo.toml")
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")
    shutil.copyfile(HOST / "main.rs", out / "main.rs")
    metadata = json.loads(run("metadata", ["cargo", "metadata", "--offline", "--locked",
                                          "--filter-platform", "x86_64-unknown-linux-gnu",
                                          "--format-version", "1"], out))
    crates = {p["name"]: Path(p["manifest_path"]).parent
              for p in metadata["packages"] if p["version"] == "30.0.1"}
    interface = crates["soroban-env-common"] / "env.json"
    dispatch = crates["soroban-env-host"] / "src/vm/dispatch.rs"
    require(digest(interface) == pins["interface"] and digest(dispatch) == pins["dispatch"],
            "production interface or dispatch source changed")
    name = GETTERS[TARGET][0]
    generated = out / (name + ".lean")
    generated.write_text(generate(TARGET, read(interface), read(INDEX)))
    require(digest(generated) == pins["generated"], "generated theorem changed")
    run("build", ["lake", "build", "SorobanLean.ProofAudit", "SorobanLean.Host.Value",
                  "SorobanLean.Host.LedgerContext"])
    env["LEAN_PATH"] = str(out)
    logs = []
    for module, src in (("Simulation", HERE), (name, out)):
        log = run(module, ["lake", "env", "lean", "--root=" + str(src),
                           "-o", out / (module + ".olean"), src / (module + ".lean")])
        require(f"{module}:" in log and "declarations audited" in log, "missing axiom audit")
        logs.append(log)
    require(statements("\n".join(logs)) == pins["statements"], "theorem inventory or types changed")
    require(sources() == pins["sources"] and digest(generated) == pins["generated"] and
            digest(dispatch) == pins["dispatch"] and digest(interface) == pins["interface"],
            "inputs changed during replay")
    report = {"format": "srbl-callback-composition-v1", "status": "conditional_composition",
              "import": TARGET, "production_import_equivalence": "open", "pins": pins,
              "open": ["concrete production state and faithful observations",
                       "registered lookup and equality of extracted callback with phase schedule",
                       "all production phase simulations including diagnostics and failure cleanup",
                       "frame duties and ledger preservation before the getter",
                       "successful and trapping production witnesses", "closed independent replay"]}
    (out / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
