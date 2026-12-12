"""Recheck the protocol 28 announcement export in a clean, offline Lean workspace."""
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
FORMAT = "srbl-announce-certificate-v1"
HOST = {"v.g": "vec_new_from_linear_memory", "a.0": "require_auth", "x.1": "contract_event"}
RESOURCES = {"memory_pages": 16, "prefix_fuel": 16, "body_fuel": 48,
             "free_vector_slots": 1, "free_event_slots": 1}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def sections(src):
    """Import only existing section and memory definitions, without the fee artifact."""
    module = (src / "FeeModule.lean").read_text()
    memory = (src / "FeeMemory.lean").read_text()
    return ("import SorobanLean.ProofAudit\nnamespace FeeExport\nabbrev Bytes := List Nat\n" +
            module[module.index("def sized "):module.index("/-- Exact supported layout")] +
            "abbrev Word := BitVec 64\n" + memory[memory.index("abbrev Memory"):memory.index("def written")] +
            "end FeeExport\n#assert_module_standard_axioms\n")


def check_inputs(pins):
    require(pins["host"] == HOST, "missing or changed reachable host binding")
    require(pins["resources"] == RESOURCES, "resource domain changed")
    require(pins["assumptions"] and pins["scope"], "missing assumptions or scope")


def statements(log, pins):
    rows = [json.loads(line.split(" ", 1)[1]) for line in log.splitlines()
            if line.startswith("SRBL_THEOREM_TYPE ")]
    result = {row["name"]: sha256(row["type"].encode()).hexdigest() for row in rows}
    require(len(rows) == len(result) == 9 and result == pins["statements"], "statement set changed")
    for module in ("Sections", "Machine", "Goal"):
        require(any(line.startswith(module + ": ") and "declarations audited" in line
                    for line in log.splitlines()), f"missing {module} audit")
    return result


def recheck(binary, output):
    started = time.monotonic()
    lock = HERE / "certificate.json"
    pins = json.loads(lock.read_bytes())
    check_inputs(pins)
    require(digest(binary) == pins["artifact"], "artifact changed")
    with tempfile.TemporaryDirectory(prefix="announce-certificate-") as work:
        stage = Path(work)
        wasm = stage / "announce.wasm"
        shutil.copyfile(binary, wasm)
        require(digest(wasm) == pins["artifact"], "staged artifact changed")
        for name, expected in pins["sources"].items():
            path = stage / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, path)
            require(digest(path) == expected, f"source changed: {name}")
        src = stage / "experiments/wasm/announce"
        (stage / "Sections.lean").write_text(sections(src.parent))
        env = dict(os.environ, LEAN_PATH=str(stage), SRBL_ANNOUNCE_WASM=str(wasm))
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
    checked = statements((output / "lean.log").read_text(), pins)
    return dict(format=FORMAT, status="proved_under_assumptions", export="announce_limit",
                review="required", artifact=pins["artifact"], scope=pins["scope"],
                statement=checked["Announce.announcement"], statements=checked, inputs_sha256=digest(lock),
                lean_log_sha256=digest(output / "lean.log"), assumptions=pins["assumptions"],
                host=pins["host"], resources=pins["resources"], seconds=round(time.monotonic() - started, 3))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.out.exists():
        parser.error("use a new output directory")
    args.out.mkdir(parents=True)
    try:
        data = recheck(args.artifact.resolve(), args.out.resolve())
    except (OSError, KeyError, ValueError, TypeError, subprocess.SubprocessError) as error:
        data = dict(format=FORMAT, status="incomplete", error=str(error))
    print(json.dumps(data))
    (args.out / "report.json").write_text(json.dumps(data, indent=2) + "\n")
    raise SystemExit(0 if data["status"] == "proved_under_assumptions" else 3)
