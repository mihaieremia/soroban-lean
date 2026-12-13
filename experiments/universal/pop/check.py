"""Fresh offline frame-pop and journal replay for the pinned production host."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from pop.lower import lower, need
from schedule.check import sha, statements


def environment():
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2", LEAN_NUM_THREADS="2")
    for k in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
              "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(k, None)
    return env


def run(out, label, cmd, env, status=0):
    log = out / (label + ".log")
    with log.open("w") as stream:
        r = subprocess.run(cmd, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT,
                           timeout=1800)
    need(r.returncode == status, f"unexpected status {r.returncode}, see {log}")
    return log.read_text()


def extract(out, env):
    run(out, "journal", [sys.executable, "-B", HERE.parent / "failure/journal.py", "--out",
                         out / "journal"], env)
    host = ROOT / "experiments/wasm/host30"
    manifest = (host / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"')
    (out / "Cargo.toml").write_text(manifest)
    (out / "Cargo.lock").write_bytes((host / "host.lock").read_bytes())
    (out / "host.rs").write_text("extern crate soroban_env_host;\n")
    spec = json.loads((HERE / "extract.json").read_text())
    args = [v for k in ("start_from", "include") for n in spec[k]
            for v in ("--" + k.replace("_", "-"), n)]
    run(out, "charon", [Path(env["AENEAS_HOME"]) / "charon", "cargo", "--preset=aeneas",
                        *args, "--dest-file", out / "heap.llbc", "--", "--locked", "--lib"],
        dict(env, CARGO_TARGET_DIR=str(out / "journal/target")))


def graph(out):
    data = json.loads((out / "heap.llbc").read_text())
    t = data["translated"]
    for k in ("dest_dir", "dest_file"):
        del t["options"][k]
    digest = sha(json.dumps(data, sort_keys=True, separators=(",", ":")).encode())
    code, counts = lower(t)
    return digest, code, counts


def audit(out, env):
    digest, code, counts = graph(out)
    (out / "PopCode.lean").write_text(code)
    for n in ("Frame.lean", "PopProof.lean"):
        (out / n).write_bytes((HERE / n).read_bytes())
    lean = ["lake", "--dir", ROOT / "aeneas-bridge", "env", "lean"]
    env = dict(env, LEAN_PATH=os.pathsep.join(map(str, (out, out / "journal"))))
    for n in ("Frame", "PopCode", "PopProof"):
        log = run(out, n, [*lean, "--root=" + str(out), "-o", out / (n + ".olean"),
                           out / (n + ".lean")], env)
    proof = statements(log)
    need(len(proof) == 15, "missing statement")
    for label, src, dst in (("order", ".storage, .events", ".events, .storage"),
                            ("memory", ".refund, ", ""), ("authorization", ".restore, ", "")):
        bad = out / label
        bad.mkdir()
        changed = code.replace(src, dst)
        need(changed != code, "missing mutation")
        (bad / "PopCode.lean").write_text(changed)
        (bad / "PopProof.lean").write_bytes((out / "PopProof.lean").read_bytes())
        sub = dict(env, LEAN_PATH=str(bad) + os.pathsep + env["LEAN_PATH"])
        run(bad, "compile", [*lean, "--root=" + str(bad), "-o", bad / "PopCode.olean",
                             bad / "PopCode.lean"], sub)
        msg = run(bad, "reject", [*lean, "--root=" + str(bad), bad / "PopProof.lean"], sub, 1)
        need("unsolved goals" in msg and "unknown module" not in msg, "wrong control rejection")
    journal = json.loads((out / "journal/report.json").read_text())
    need(journal["production_import_equivalence"] == "open", "journal status")
    return dict(graph=digest, routes=counts, statements=proof,
                journal=sha(json.dumps(journal["pins"], sort_keys=True).encode()),
                inputs={n: sha((HERE / n).read_bytes()) for n in ("check.py", "extract.json", "lower.py")},
                modules={n: sha((out / n).read_bytes()) for n in
                         ("host.rs", "Cargo.toml", "Cargo.lock", "Frame.lean", "PopCode.lean", "PopProof.lean")})


def check(out):
    pins = json.loads((HERE / "pins.json").read_text())
    out.mkdir(parents=True, exist_ok=False)
    env = environment()
    extract(out, env)
    need(graph(out)[0] == pins["graph"], "production graph drift")
    need(audit(out, env) == pins, "evidence drift")
    report = dict(format="srbl-frame-pop-v1", status="conditional_composition",
                  production_import_equivalence="open", pins=pins,
                  controls=["swapped storage and events", "omitted refund", "omitted auth restore"],
                  assumptions=["Trusted pinned Charon extraction and projection including control-flow guards.",
                               "Stack head is top, valid u64 amounts, abstract storage map and journal.",
                               "Stateful failure callbacks supply exact errors and partial state effects.",
                               "Successful authorization tracker operations affect only the represented trackers.",
                               "Normalization, persistence, reload and beforePop model the production operations."],
                  open=["Frame entry and push, callback execution, native representations, tracker internals,",
                        "diagnostics, borrow correspondence and Wasm trap conversion."])
    (out / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["status"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    check(parser.parse_args().out.resolve())
