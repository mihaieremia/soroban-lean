"""Run inside the installed srbl environment. Preserve both LLBC files for review."""
from hashlib import sha256
import json
from pathlib import Path
import os
import re
import sys

from run import HERE, LEAN, command, digest, require
from srbl_core.extraction import extract_commands

SLICE = "2f12b81eec6bee7082cd1d0202759ecd745b853fe2e07540f953403d36e78a56"
SCOPE = "stellar_tokens::fungible::extensions::"


def normalize_panics(original, target):
    """Lower only Env::panic_with_error (return type !) to LLBC's Panic terminator."""
    data = json.loads(original.read_text())
    functions = data["translated"]["fun_decls"]
    panic, = [f for f in functions if f and [p["Ident"][0] for p in f["item_meta"]["name"] if "Ident" in p]
              == ["soroban_sdk", "env", "panic_with_error"]]
    output = panic["signature"]["output"]["Deduplicated"]
    require(f'"Value":[{output},"Never"]' in original.read_text(), "expected a nonreturning SDK panic")
    edits = []
    for fn in filter(None, functions):
        todo = [fn["body"]]
        while todo:
            node = todo.pop()
            if isinstance(node, list):
                todo.extend(node)
            if not isinstance(node, dict):
                continue
            kind = node.get("kind")
            if isinstance(kind, dict) and "Call" in kind and "comments_before" in node:
                call = kind["Call"]
                callee = call["call"]["func"].get("Regular", {}).get("kind", {}).get("Fun")
                if callee == panic["def_id"]:
                    edits.append((fn["item_meta"]["name"][-1]["Ident"][0], node["id"]))
                    node["kind"] = {"Panic": {"name": panic["item_meta"]["name"], "on_unwind": call["on_unwind"]}}
            todo.extend(node.values())
    require(sorted(name for name, _ in edits) == ["check_cap"] * 2 + ["increase_total_supply"] * 2,
            "unexpected SDK panic sites")
    target.write_text(json.dumps(data))
    return edits


def extract(out):
    source = out / "source"
    (_, charon), (_, aeneas) = extract_commands({"module": "EndpointScan", "lean_modules": False}, out)
    original = out / "original.llbc"
    charon[-1] = original
    charon.extend(["--start-from", "fungible_capped_example::contract::__ExampleContract__mint__invoke_raw",
                   "--include", SCOPE + "capped::storage", "--include", SCOPE + "total_supply::storage",
                   "--opaque", SCOPE + "capped::storage::query_cap",
                   "--", "--locked", "--package", "fungible-capped-example", "--lib"])
    command(source, out / "charon.log", *charon)
    edits = normalize_panics(original, out / "contract.llbc")
    command(source, out / "aeneas.log", aeneas[0], "-abort-on-error", *aeneas[1:])
    funs = out / "EndpointScan/Funs.lean"
    declarations = re.findall(
        r"^def\s+(?:stellar_tokens\.fungible\.extensions\.(?:total_supply|capped)\.storage\.[\w.]+"
        r"|contract\.ExampleContract\.mint)\s+.*?(?=\n\n)", funs.read_text(), re.M | re.S)
    body = "\n\n".join(declarations)
    require(len(declarations) == 6 and sha256(body.encode()).hexdigest() == SLICE, "extracted bodies changed")
    native = out / "scan/fungible-capped-example/native/EndpointScan/Funs.lean"
    require(native.read_text().count(declarations[-1]) == 1, "native and expanded roots disagree")
    (out / "slice.txt").write_text(body)
    return dict(panic_sites=edits, generated_sha256=digest(funs), declarations_sha256=SLICE)


def prove(out):
    template = (HERE / "Bindings.lean.in").read_text()
    require(template.count("-- SRBL_ROOT") == 2, "missing result or state interpretation")
    root = template.replace("-- SRBL_ROOT", (out / "slice.txt").read_text())
    command(LEAN, out / "imports.log", "lake", "build", "Aeneas", "SorobanLean.ProofAudit")
    for folder in (out, out / "no-write"):
        negative = folder != out
        if negative:
            folder.mkdir()
            root = root.replace("{ s with supply := some v }", "s")
        (folder / "Root.lean").write_text(root)
        proof = folder / "Proof.lean"
        proof.write_bytes((HERE / "Proof.lean").read_bytes())
        lean = ["lake", "env", "lean", "--root", folder]
        command(LEAN, folder / "root.log", *lean, "-o", folder / "Root.olean", folder / "Root.lean")
        command(LEAN, folder / "proof.log", *lean, proof,
                env={**os.environ, "LEAN_PATH": str(folder)}, reject=negative)
    types = {}
    for line in (out / "proof.log").read_text().splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            types[row["name"]] = sha256(row["type"].encode()).hexdigest()
    require(types == json.loads((HERE / "subject.json").read_text())["theorem_type_sha256"], "type mismatch")
    return types


if __name__ == "__main__":
    out = Path(sys.argv[1])
    summary = extract(out)
    summary.update(theorems=prove(out), extracted_source="proved_under_assumptions",
                   adaptation="SDK panic lowering and stateful interpretation", no_write_control="rejected")
    (out / "bridge.json").write_text(json.dumps(summary, indent=2) + "\n")
