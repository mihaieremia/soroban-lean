"""Fresh Rust extraction and replay of the production footprint comparison path."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from project_compare import BODIES, HERE, PAYLOADS, PRIMITIVES, require
from binary_loop import BINARY
from generate import generate
import replay_search
import extract
from inventory import ROOT, digest, read, sha

EXTRA = ("soroban_env_host::host::metered_map", "soroban_env_host::host::declared_size",
         "soroban_env_host::host::metered_vector", "soroban_env_host::host::comparison",
         "soroban_env_common::compare", "stellar_xdr::generated::ledger_key",
         "stellar_xdr::generated::ledger_entry_type")
MODEL = ("VectorModel", "MapModel")
BASE = HERE.parent / "ledger_access"


def sources():
    files = [HERE / name for name in ("project_compare.py", "binary_loop.py", "generate.py",
                                       "replay_compare.py", "CompareProof.lean")]
    files.extend([BASE / "search_pins.json", *[ROOT / f"SorobanLean/Host/{name}.lean" for name in MODEL]])
    return {str(p.relative_to(ROOT)): digest(p) for p in files}


def inspect(doc):
    funcs = doc["translated"]["fun_decls"]
    files = {f["id"]: f for f in doc["translated"]["files"] if f}
    origins = {}
    for idx in sorted(BODIES | set(PAYLOADS) | set(PRIMITIVES) |
                      {200, 285, 342, BINARY, 469, 323, 241, 346, 470, 339, 498, 499, 500}):
        f = funcs[idx]
        meta = f["item_meta"]
        span = meta["span"]["Untagged"]["data"]
        path = files[span["file_id"]]["name"]["Local"]
        name = "::".join(e["Ident"][0] for e in meta["name"] if "Ident" in e)
        require(not meta["is_local"] and idx == f["def_id"], "wrong implementation identity")
        if idx in PRIMITIVES:
            require(name == PRIMITIVES[idx], "unexpected primitive")
        if idx in BODIES or idx in {200, 285, 342, BINARY, 498, 499, 500}:
            require("Structured" in f["body"], f"missing body {name}")
        origins[str(idx)] = dict(name=name, file=path, line=span["beg"]["line"],
                                 structured="Structured" in f["body"])
    for idx, name, line in ((200, "enforce_access", 134), (285, "get", 227), (342, "find", 168),
                            (BINARY, "binary_search_by_pre_rust_182", 404), (467, "call_mut", 176),
                            (377, "compare", 107), (216, "compare", 410), (353, "compare", 395),
                            (409, "compare", 70), (120, "check_supported_ledger_key_type", 225)):
        row = origins[str(idx)]
        require(row["name"].endswith("::" + name) and row["line"] == line and
                f"-{extract.VERSION}/src/" in row["file"], "changed comparison source")
    for caller, callee in ((200, 285), (285, 342), (342, BINARY), (BINARY, 467), (467, 377), (377, 216)):
        require(any(node["call"]["func"]["Regular"]["kind"] == {"Fun": callee}
                    for node in extract.walk(funcs[caller]["body"]) if "call" in node), "missing call edge")
    return origins


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            data = json.loads(line.split(" ", 1)[1])
            require(data["name"] not in result, "duplicate theorem type")
            result[data["name"]] = sha(data["type"].encode())
    require(len(result) == 9, "missing comparator statements")
    return result


def prove(lean, flow):
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(lean))
    env.pop("LEAN_SRC_PATH", None)

    def compile(path, root, success=True):
        target = lean / path.relative_to(root).with_suffix(".olean")
        log = target.with_suffix(".log")
        args = ["lean", "--root=" + str(root)]
        if success:
            args += ["-o", target]
        with log.open("w") as stream:
            proc = subprocess.run([*args, path], cwd=ROOT, env=env, timeout=600,
                                  stdout=stream, stderr=subprocess.STDOUT)
        require(proc.returncode == (0 if success else 1), f"unexpected Lean exit in {log}")
        return log.read_text()

    def generated(program):
        path = lean / "CompareFlow.lean"
        path.write_text(program)
        compile(path, lean)

    for name in MODEL:
        compile(ROOT / f"SorobanLean/Host/{name}.lean", ROOT)
    proof = HERE / "CompareProof.lean"
    for i, (old, new) in enumerate((
        ("[.contract, .key, .durability]", "[.contract, .durability, .key]"),
        ("| .eq => .found (left + (size / 2))", "| .eq => .found (left + (size / 2) + 1)"),
        ("| .error e => (.error e, result.2)", "| .error e => (.error e, s)"),
    )):
        require(old in flow, "missing control token")
        generated(flow.replace(old, new, 1))
        control = lean / f"Wrong{i}.lean"
        control.write_bytes(proof.read_bytes())
        log = compile(control, lean, False)
        require("error" in log and ("rfl" in log or "unsolved goals" in log), "wrong control rejection")
    generated(flow)
    return statements(compile(proof, HERE))


def run(access, metered, out):
    pins = read(HERE / "pins.json")
    require(sources() == pins["sources"], "changed comparator inputs")
    previous = extract.INCLUDES
    try:
        extract.INCLUDES += EXTRA
        doc, roots, graph = extract.fresh(out, read(HERE.parent / "family/pins.json"))
    finally:
        extract.INCLUDES = previous
    require(extract.fingerprint(doc) == pins["mir"] and
            digest(out / "crate/host.rs") == read(BASE / "pins.json")["wrapper"], "changed extraction")
    origins = inspect(doc)
    flow, paths, loop = generate(doc)
    require(sha(flow.encode()) == pins["generated"], "changed comparison projection")
    lean = out / "replay"
    replay_search.run(access, metered, lean)
    require(prove(lean, flow) == pins["statements"], "theorem type change")
    require(sources() == pins["sources"] and digest(lean / "CompareFlow.lean") == pins["generated"]
            and extract.fingerprint(read(out / "storage.llbc")) == pins["mir"], "evidence changed")
    result = dict(format="srbl-ledger-comparator-v1", status="conditional",
                  production_import_equivalence="open", graph=graph, roots=roots, pins=pins,
                  parent=read(lean / "report.json"), origins=origins, paths=paths, loop=loop,
                  payload_boundaries=PAYLOADS, primitives=PRIMITIVES,
                  diagnostics=[s for s in (out / "storage.log").read_text().splitlines()
                               if s.startswith(("warning:", "error:"))],
                  assumptions=["Trusted compiler, Charon and specialized execution of the pinned graph.",
                               "Valid references, RC dereference, captured error slot, slice projection and native primitives.",
                               "Six payload comparison callbacks supply results and effects, including charges.",
                               "Budget implementation and key representation supplied. No unwind or rollback refinement."])
    (out / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("access", "metered", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    print(run(args.access.resolve(), args.metered.resolve(), args.out.resolve()))
