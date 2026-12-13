"""Generate and kernel-check finite observations from the pinned protocol 30 host."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PINNED = HERE.parent / "wasm" / "host30"
SCALARS = {"len", "get", "front", "back"}
ERRORS = {"Object.IndexBounds": "objectIndexBounds", "Object.InvalidInput": "objectInvalidInput",
          "Value.ArithDomain": "valueArithDomain"}


def corpus():
    yield ("new", [], [])
    arrays = [[], [0], [255], [3, 0, 128, 255]]
    for data in arrays:
        for op in ("len", "front", "back", "pop"):
            yield op, data, []
        for other in arrays:
            yield "append", data, [other]
        values = [0, 255, 256, 2**32 - 1]
        for value in values:
            yield "push", data, [value]
        indices = sorted({0, max(0, len(data) - 1), len(data), len(data) + 1, 2**32 - 1})
        for i in indices:
            for op in ("get", "del"):
                yield op, data, [i]
            for value in values:
                for op in ("put", "insert"):
                    yield op, data, [i, value]
            for stop in indices:
                yield "slice", data, [i, stop]


def encode(data):
    return ",".join(map(str, data)) or "-"


def request(op, data, args):
    i, j = (args + [0, 0])[:2] if op != "append" else (0, 0)
    other = encode(args[0]) if op == "append" else "-"
    return f"{op} {encode(data)} {i} {j} {other}\n"


def expected(op, value):
    if type(value) is str and value in ERRORS:
        return "." + ERRORS[value]
    if op in SCALARS:
        if type(value) is int and 0 <= value < 2**32:
            return f".scalar {value}"
    elif type(value) is list and all(type(b) is int and 0 <= b < 256 for b in value):
        return f".bytes {value}"
    raise ValueError(f"unexpected host output for {op}: {value!r}")


def lean_arg(x):
    return f"⟨#{x}⟩" if isinstance(x, list) else str(x)


def generate(results):
    rows = []
    code = [(HERE / "Observe.lean").read_text(), "namespace HostBytesReference", "open SorobanLean.Host"]
    for index, ((op, data, args), value) in enumerate(zip(corpus(), results, strict=True)):
        name = f"{op}_{index}"
        expr = " ".join(["Bytes." + op, *map(lean_arg, [data, *args])]) if op != "new" else ".ok Bytes.new"
        fn = "scalar" if op in SCALARS else "array"
        code.append(f"theorem {name} : {fn} ({expr}) = {expected(op, value)} := by decide +kernel")
        rows.append(dict(operation="bytes_" + op, args=[data, *args] if op != "new" else [],
                         observation=value, theorem="HostBytesReference." + name))
    code.extend(["end HostBytesReference", "#assert_module_standard_axioms", ""])
    return rows, "\n".join(code)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(out):
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="3",
               GIT_ALLOW_PROTOCOL="file", LEAN_NUM_THREADS="3")
    paths = [HERE / "main.rs", HERE / "Observe.lean", HERE / "check.py", ROOT / "lean-toolchain",
             ROOT / "SorobanLean/Host/Bytes.lean", ROOT / "SorobanLean/ProofAudit.lean",
             PINNED / "Cargo.toml", PINNED / "host.lock"]
    pins = {str(f.relative_to(ROOT)): digest(f) for f in paths}
    manifest = json.loads((PINNED / "pins.json").read_text())["sources"]
    for file in ("Cargo.toml", "host.lock"):
        key = str((PINNED / file).relative_to(ROOT))
        if pins[key] != manifest[key]:
            raise ValueError(f"unexpected host pin: {key}")
    # Reuse the exact dependency graph with a distinct binary for this probe.
    probe = out / "probe"
    probe.mkdir()
    cargo = (PINNED / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"', '[[bin]]\nname = "srbl-bytes-reference"')
    (probe / "Cargo.toml").write_text(cargo)
    shutil.copyfile(PINNED / "host.lock", probe / "Cargo.lock")
    shutil.copyfile(HERE / "main.rs", probe / "main.rs")
    inputs = "".join(request(*case) for case in corpus())
    result = subprocess.run(["cargo", "run", "--offline", "--locked", "--quiet",
                             "--bin", "srbl-bytes-reference"], cwd=probe, env=env,
                            check=True, text=True, input=inputs, stdout=subprocess.PIPE)
    rows, code = generate(map(json.loads, result.stdout.splitlines()))
    (out / "observations.json").write_text(json.dumps(rows, indent=2) + "\n")
    (out / "Check.lean").write_text(code)
    with (out / "lean.log").open("w") as log:
        for command in (["lake", "build", "SorobanLean.Host.Bytes", "SorobanLean.ProofAudit"],
                        ["lake", "env", "lean", "--root", out, out / "Check.lean"]):
            subprocess.run(command, cwd=ROOT, env=env, check=True, stdout=log, stderr=subprocess.STDOUT)
    if any(digest(ROOT / name) != pin for name, pin in pins.items()):
        raise ValueError("inputs changed during replay")
    report = dict(format="srbl-host-bytes-reference-v1", host="30.0.1", protocol=30,
                  scope="finite decoded return values and error pairs", correspondence="open",
                  observations=len(rows), operations=Counter(row["operation"] for row in rows),
                  errors=Counter(row["observation"] for row in rows if isinstance(row["observation"], str)),
                  inputs=pins, artifacts={name: digest(out / name) for name in ("observations.json", "Check.lean")})
    data = json.dumps(report, indent=2, sort_keys=True)
    (out / "report.json").write_text(data + "\n")
    print(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="fresh evidence directory")
    check(parser.parse_args().out.resolve())
