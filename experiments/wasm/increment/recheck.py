"""Re-elaborate the restricted Increment export certificate from supplied release bytes."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MAIN = "IncrementExport.increment_export_observation"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def sections(source):
    """Reuse the pinned fee section decoder without loading its separate artifact."""
    start = source.index("def sized ")
    end = source.index("/-- Exact supported layout", start)
    return ("import SorobanLean.ProofAudit\nnamespace FeeExport\nabbrev Bytes := List Nat\n" +
            source[start:end] + "end FeeExport\n#assert_module_standard_axioms\n")


def recheck(binary, output):
    output.mkdir(parents=True)
    started = time.monotonic()
    lock = HERE / "certificate.json"
    pins = json.loads(lock.read_bytes())
    require(digest(binary) == pins["artifact"], "artifact changed")
    with tempfile.TemporaryDirectory(prefix="increment-certificate-") as work:
        stage = Path(work)
        wasm = stage / "increment.wasm"
        shutil.copyfile(binary, wasm)
        require(digest(wasm) == pins["artifact"], "staged artifact changed")
        for name, expected in pins["sources"].items():
            path = stage / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, path)
            require(digest(path) == expected, f"source changed: {name}")
        src = stage / "experiments/wasm/increment"
        (stage / "Sections.lean").write_text(sections((src.parent / "FeeModule.lean").read_text()))
        env = dict(os.environ, LEAN_PATH=str(stage), SRBL_INCREMENT_WASM=str(wasm))
        for key in ("LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_TOOLCHAIN", "ELAN_TOOLCHAIN"):
            env.pop(key, None)
        with (output / "lean.log").open("w") as stream:
            def check(*args):
                subprocess.run(args, cwd=stage, env=env, check=True, stdout=stream, stderr=subprocess.STDOUT,
                               timeout=180)
            for tool in ("lean", "wasm-tools"):
                version = subprocess.check_output([tool, "--version"], cwd=stage, env=env, text=True).strip()
                require(version == pins[tool], f"unexpected {tool} version")
            check("wasm-tools", "validate", wasm)
            for name in ("SorobanLean/ProofAudit", "Sections", "Machine", "Goal"):
                base = src if name in ("Machine", "Goal") else stage
                check("lean", "-s", "65536", "--root", base, "-o", stage / f"{name}.olean", base / f"{name}.lean")
    log = (output / "lean.log").read_text()
    rows = [json.loads(line.split(" ", 1)[1]) for line in log.splitlines()
            if line.startswith("SRBL_THEOREM_TYPE ")]
    statements = {row["name"]: sha256(row["type"].encode()).hexdigest() for row in rows}
    require(len(rows) == len(statements) == 7 and statements == pins["statements"], "statement set changed")
    require("Machine:" in log and "Goal:" in log and "Sections:" in log, "missing module audit")
    return dict(format="srbl-increment-certificate-v1", status="proved_under_assumptions",
                export="increment", scope=pins["scope"], review="required", artifact=pins["artifact"],
                statement=statements[MAIN], statements=statements, inputs_sha256=digest(lock),
                lean_log_sha256=digest(output / "lean.log"), assumptions=pins["assumptions"],
                seconds=round(time.monotonic() - started, 3))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.out.exists():
        parser.error("use a new output directory")
    try:
        data = recheck(args.artifact.resolve(), args.out.resolve())
    except (OSError, KeyError, ValueError, subprocess.SubprocessError) as error:
        data = dict(format="srbl-increment-certificate-v1", status="incomplete", error=str(error))
    print(json.dumps(data))
    (args.out / "report.json").write_text(json.dumps(data, indent=2) + "\n")
    raise SystemExit(0 if data["status"] == "proved_under_assumptions" else 3)
