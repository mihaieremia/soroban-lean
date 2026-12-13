"""Finite decoded Vec<u32> agreement with the pinned protocol 30 host."""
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
SEARCH = {"first_index_of": "vecFirstIndexOf", "last_index_of": "vecLastIndexOf",
          "binary_search": "vecBinarySearch"}
ERRORS = {"Object.IndexBounds": "objectIndexBounds", "Object.InvalidInput": "objectInvalidInput"}
MAX = 2**32 - 1


def corpus():
    yield ("new", [], [])
    arrays = [[], [0], [MAX], [0, 3, 3, MAX], [MAX, 1, 0, 1]]
    for data in arrays:
        for op in ("len", "front", "back", "pop_front", "pop_back"):
            yield op, data, []
        for other in arrays:
            yield "append", data, [other]
        for value in (0, 1, 2, 3, MAX):
            for op in ("push_front", "push_back", "first_index_of", "last_index_of"):
                yield op, data, [value]
            if data == sorted(data):
                yield "binary_search", data, [value]
        indices = sorted({0, max(0, len(data) - 1), len(data), len(data) + 1, MAX})
        for i in indices:
            for op in ("get", "del"):
                yield op, data, [i]
            for value in (0, 256, MAX):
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
    if op in SCALARS or op in SEARCH:
        if value is None and op in ("first_index_of", "last_index_of"):
            return ".void"
        width = 64 if op == "binary_search" else 32
        if type(value) is int and 0 <= value < 2**width:
            return f".scalar {value}"
    elif type(value) is list and all(type(v) is int and 0 <= v <= MAX for v in value):
        return f".vector {value}"
    raise ValueError(f"unexpected host output for {op}: {value!r}")


def expression(op, data, args):
    if op == "new":
        return "vector (.ok VectorModel.new)"
    if op in SEARCH:
        fn = "packed" if op == "binary_search" else "index"
        return f"{fn} (CollectionAbi.{SEARCH[op]} ({data}.map word) (word {args[0]}))"
    fn = "scalar" if op in SCALARS else "vector"
    first, *rest = op.split("_")
    name = first + "".join(word.title() for word in rest)
    body = " ".join(["VectorModel." + name, f"({data} : List Nat)", *map(str, args)])
    return f"{fn} ({body})"


def generate(results):
    rows = []
    code = [(HERE / "Observe.lean").read_text(), "namespace HostVecReference", "open SorobanLean.Host"]
    for index, ((op, data, args), value) in enumerate(zip(corpus(), results, strict=True)):
        name = f"{op}_{index}"
        expr = expression(op, data, args)
        code.append(f"theorem {name} : {expr} = {expected(op, value)} := by decide +kernel")
        rows.append(dict(operation="vec_" + op, args=[data, *args] if op != "new" else [],
                         observation=value, theorem="HostVecReference." + name))
    code.extend(["end HostVecReference", "#assert_module_standard_axioms", ""])
    return rows, "\n".join(code)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(out):
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="3",
               GIT_ALLOW_PROTOCOL="file", LEAN_NUM_THREADS="3")
    paths = [HERE / "main.rs", HERE / "Observe.lean", HERE / "check.py", ROOT / "lean-toolchain",
             ROOT / "SorobanLean/ProofAudit.lean",
             PINNED / "Cargo.toml", PINNED / "host.lock"]
    paths.extend(ROOT / "SorobanLean/Host" / (name + ".lean") for name in
                 ("Bytes", "VectorModel", "CollectionAbi", "MapModel", "ValueOrder", "RuntimeVal"))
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
        '[[bin]]\nname = "srbl-host30"', '[[bin]]\nname = "srbl-vec-reference"')
    (probe / "Cargo.toml").write_text(cargo)
    shutil.copyfile(PINNED / "host.lock", probe / "Cargo.lock")
    shutil.copyfile(HERE / "main.rs", probe / "main.rs")
    inputs = "".join(request(*case) for case in corpus())
    result = subprocess.run(["cargo", "run", "--offline", "--locked", "--quiet",
                             "--bin", "srbl-vec-reference"], cwd=probe, env=env,
                            check=True, text=True, input=inputs, stdout=subprocess.PIPE)
    rows, code = generate(map(json.loads, result.stdout.splitlines()))
    (out / "observations.json").write_text(json.dumps(rows, indent=2) + "\n")
    (out / "Check.lean").write_text(code)
    with (out / "lean.log").open("w") as log:
        for command in (["lake", "build", "SorobanLean.Host.CollectionAbi", "SorobanLean.ProofAudit"],
                        ["lake", "env", "lean", "--root", out, out / "Check.lean"]):
            subprocess.run(command, cwd=ROOT, env=env, check=True, stdout=log, stderr=subprocess.STDOUT)
    if any(digest(ROOT / name) != pin for name, pin in pins.items()):
        raise ValueError("inputs changed during replay")
    report = dict(format="srbl-host-vec-reference-v1", host="30.0.1", protocol=30,
                  scope="finite decoded Vec<u32> return values and error pairs", correspondence="open",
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
