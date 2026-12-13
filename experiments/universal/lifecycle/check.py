"""Fresh offline extraction and replay of the x.3 lifecycle hook constructors and secondary borrow."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

from lower import EXECUTED, lower, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST = ROOT / "experiments/wasm/host30"
SOURCE = "soroban-env-host-30.0.1"
STATE = HERE.parent / "state"
MODULES = ("LedgerBorrow", "LifecycleModel", "ExtractedLifecycle", "LifecycleProof")
INPUTS = (HERE / "host.rs", STATE / "LedgerBorrow.lean", STATE / "lower.py",
          HERE / "LifecycleModel.lean", HERE / "LifecycleProof.lean",
          HERE / "lower.py", HOST / "Cargo.toml", HOST / "host.lock", ROOT / "SorobanLean/ProofAudit.lean",
          HERE.parent / "BOUNDARY.md")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def sources():
    return {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in INPUTS}


def digest(data):
    t = data["translated"]
    options = dict(t["options"])
    del options["dest_dir"], options["dest_file"]
    doc = dict(data, translated=dict(t, options=options))
    return sha(json.dumps(doc, sort_keys=True, separators=(",", ":")).encode())


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            require(row["name"] not in result, "duplicate theorem")
            result[row["name"]] = sha(row["type"].encode())
    return result


def origins(data, visited):
    t = data["translated"]
    target, = t["target_information"]
    require(target["key"] == "x86_64-unknown-linux-gnu" and target["value"]["target_pointer_size"] == 8,
            "wrong host architecture")
    files = {f["id"]: f for f in t["files"] if f}
    found = {}
    for i in sorted(set().union(*visited.values())):
        f = t["fun_decls"][i]
        meta = f["item_meta"]
        span = meta["span"]["Untagged"]
        pos = span["data"]
        file = files[pos["file_id"]]
        path = file["name"]["Local"]
        require(not meta["is_local"], "local implementation")
        if file["crate_name"] == "soroban_env_host":
            require(f"/{SOURCE}/src/" in path, "wrong host version")
        if i in EXECUTED:
            require(isinstance(f["body"], dict) and "Structured" in f["body"], "opaque helper")
        if i == 56:
            gen = span["generated_from_span"]
            require(gen["file_id"] == pos["file_id"] and gen["beg"]["line"] == 199,
                    "unexpected borrow macro")
        last = meta["name"][-1]
        found[str(i)] = dict(method=last.get("Ident", last.get("Builtin"))[0],
                             file=path, line=pos["beg"]["line"], structured=i in EXECUTED)
    return found


def check(out):
    pins = json.loads((HERE / "pins.json").read_text())
    require(sources() == pins["sources"], "inputs changed")
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2",
               CARGO_TARGET_DIR=str(out / "target"), LEAN_NUM_THREADS="2", LEAN_PATH=str(out))
    for k in ("LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
              "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(k, None)

    def run(name, args, cwd=out):
        log = out / (name + ".log")
        with log.open("w") as stream, log.with_suffix(".stderr").open("w") as err:
            diagnostics = err if name == "metadata" else subprocess.STDOUT
            result = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=diagnostics,
                                    timeout=1200)
        require(result.returncode == 0, f"failed {name}, see {log}")
        return log.read_text()

    tool = Path(env["AENEAS_HOME"]).expanduser().resolve() / "charon"
    require(run("charon-version", [tool, "version"]).strip() == pins["charon"], "toolchain changed")
    manifest = (HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"')
    (out / "Cargo.toml").write_text(manifest)
    (out / "Cargo.lock").write_text((HOST / "host.lock").read_text())
    (out / "host.rs").write_bytes((HERE / "host.rs").read_bytes())
    metadata = json.loads(run("metadata", ["cargo", "metadata", "--offline", "--locked",
                                          "--filter-platform", "x86_64-unknown-linux-gnu",
                                          "--format-version", "1"]))
    package, = [Path(p["manifest_path"]).parent for p in metadata["packages"]
                if p["name"] + "-" + p["version"] == SOURCE]
    require({k: sha((package / k).read_bytes()) for k in pins["crate"]} == pins["crate"],
            "host sources changed")
    llbc = out / "live.llbc"
    run("charon", [tool, "cargo", "--preset=aeneas",
                   *(x for name in pins["include"] for x in ("--include", name)),
                   "--dest-file", llbc, "--", "--locked", "--lib"])
    data = json.loads(llbc.read_text())
    require(digest(data) == pins["mir"], "MIR changed")
    generated, visited = lower(data)
    require(origins(data, visited) == pins["origins"] and visited == pins["visits"],
            "unexpected dependencies or execution paths")
    flow = out / "ExtractedLifecycle.lean"
    flow.write_text(generated)
    require(sha(flow.read_bytes()) == pins["generated"], "generated program changed")
    (out / "SorobanLean").mkdir()
    run("base", ["lean", "--root=" + str(ROOT), "-o", out / "SorobanLean/ProofAudit.olean",
                 ROOT / "SorobanLean/ProofAudit.lean"], ROOT)
    logs = []
    for module in MODULES:
        root = {"ExtractedLifecycle": out, "LedgerBorrow": STATE}.get(module, HERE)
        logs.append(run(module, ["lean", "--root=" + str(root), "-o", out / (module + ".olean"),
                                 root / (module + ".lean")], ROOT))
    require(statements("\n".join(logs)) == pins["statements"], "theorems changed")
    require(sources() == pins["sources"] and sha(flow.read_bytes()) == pins["generated"],
            "evidence changed during replay")
    report = dict(format="srbl-x3-lifecycle-v1", status="conditional", pins=pins,
                  production_import_equivalence="open", paths=visited,
                  assumptions=["Trusted Charon LLBC and custom path specialization, x86_64.",
                               "Valid references and primitive Cell, Rc, NonNull and UnsafeCell operations.",
                               "Normal callback return, with positive shared count at guard release.",
                               "Dynamic hook and Host::error effects supplied as parameters.",
                               "No proof of dispatch, caller reachability, metering or transaction rollback."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
