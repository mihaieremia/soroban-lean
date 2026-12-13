"""Lean theorem checks and reviewed statement locks."""

import hashlib
import json
from pathlib import Path
import re
import tempfile

from . import lean_env
from .execution import require, run, write_json
from .manifest import load, project_path, proof_names, shape, string, suite_manifest


STATEMENT_FORMAT = "lean-expr-repr-v1"
# Lean qualifies private names with the module name. Keep a single scratch
# module identity across verification, statement review, and proof repair.
PROOF_FILE = "SrblProof.lean"


def proof_declarations(manifest):
    return sorted({name for prop in manifest["properties"] for name in proof_names(prop)})


def theorem_commands(names, emit_types):
    commands = []
    for name in names:
        commands.append(f"#audit_local_soroban_theorem {name}")
        if emit_types:
            commands.append(f"#emit_soroban_theorem_type {name}")
        commands.append(f"#check {name}")
    return "\n".join(commands)


def statement_hashes(log, names):
    found = {}
    for line in log.read_text().splitlines():
        match = re.match(r"^(?:.*: info: )?SRBL_THEOREM_TYPE (\{.*\})$", line)
        if match:
            row = json.loads(match[1])
            shape(row, ("name", "type"), "Lean theorem type")
            require(string(row["name"]) and string(row["type"]), "missing Lean theorem name or type")
            require(row["name"] not in found, f"duplicate Lean theorem type: {row['name']}")
            found[row["name"]] = hashlib.sha256(row["type"].encode()).hexdigest()
    require(found.keys() == set(names), "Lean did not emit exactly the expected theorem types")
    return found


def read_statement_lock(path, names):
    lock = json.loads(path.read_text())
    shape(lock, ("format", "sha256"), "statement lock")
    require(lock["format"] == STATEMENT_FORMAT, "unsupported statement lock format")
    require(isinstance(lock["sha256"], dict) and lock["sha256"].keys() == set(names)
            and all(string(value) and re.fullmatch(r"[a-f0-9]{64}", value) for value in lock["sha256"].values()),
            "statement lock must contain one SHA-256 digest per manifest theorem")
    return lock["sha256"]


def reviewed_statements(root, manifest):
    if "statement_lock" not in manifest:
        return None
    return read_statement_lock(project_path(root, manifest["statement_lock"]), proof_declarations(manifest))


def compare_statements(log, names, expected):
    actual = statement_hashes(log, names)
    changed = [name for name in names if actual[name] != expected[name]]
    require(not changed, f"reviewed theorem type changed: {', '.join(changed)}. See {log}")
    return actual


def suite_theorem_source(manifest, emit_types):
    obligations = sorted({(p["module"], p["theorem"])
                          for prop in manifest["properties"].values() for p in prop["proofs"]})
    modules = sorted({module for module, _ in obligations})
    names = sorted({name for _, name in obligations})
    lines = [*(f"import {mod}" for mod in modules), "import SorobanLean.ProofAudit"]
    for module, name in obligations:
        lines += [
            f"#audit_soroban_theorem {name}",
            "run_cmd do",
            "  let env ← Lean.getEnv",
            f"  let some idx := env.getModuleIdxFor? `{name}",
            f'    | throwError "expected imported declaration {name}"',
            f"  unless env.header.moduleNames[idx.toNat]! == `{module} do",
            f'    throwError "{name} must be declared in {module}"',
        ]
        if emit_types:
            lines += [
                f"  let some (.thmInfo info) := env.find? `{name}",
                f'    | throwError "expected theorem {name}"',
                f'  let payload := Lean.Json.mkObj [("name", Lean.toJson "{name}"),',
                '    ("type", Lean.toJson (reprStr info.type))]',
                '  Lean.logInfo m!"SRBL_THEOREM_TYPE {payload.compress}"',
            ]
        lines.append(f"#check {name}")
    return modules, names, "\n".join(lines) + "\n"


# Lean abstracts numeric bound proofs in a Prop definition but leaves the
# same proof term inline in a theorem type. Restore the exact term before
# hashing. Do not erase proofs or unfold user definitions.
SIGNATURE_VALUE = """
  let statement := info.value.replace fun e => do
    let .const ref [] := e | none
    let .str parent suffix := ref | none
    guard (parent == info.name && suffix.startsWith "_proof_")
    let some (.thmInfo aux) := env.constants.map₂.find? ref | none
    guard (aux.type.isAppOfArity `LE.le 4 &&
      aux.type.getAppArgs[3]!.isAppOfArity `Aeneas.Std.UScalar.cMax 1)
    return aux.value
"""


def signature_hashes(path, names, lean, out, *, context=None):
    """Elaborate trusted propositions independently of any attempted proof."""
    source = path.read_text() + "\n#assert_module_standard_axioms\n"
    for name in names:
        source += f"""
run_cmd do
  let env ← Lean.getEnv
  let some (.defnInfo info) := env.constants.map₂.find? `{name}
    | throwError "expected local definition {name}"
  unless info.type == Lean.mkSort .zero do
    throwError "{name} must be a proposition"
{SIGNATURE_VALUE}  let payload := Lean.Json.mkObj [("name", Lean.toJson "{name}"),
    ("type", Lean.toJson (reprStr statement))]
  Lean.logInfo m!"SRBL_THEOREM_TYPE {{payload.compress}}"
"""
    log = out / "signatures.log"
    with tempfile.TemporaryDirectory(prefix="srbl-signatures-") as scratch:
        check = Path(scratch) / PROOF_FILE
        check.write_text(source)
        run(["lake", "setup-file", check], lean, out / "signature-imports.log", timeout=600)
        lean_env.check(run, lean, ["--root", scratch, check], log, 90, context)
    return statement_hashes(log, names)


def write_statement_candidate(manifest, output, workspace=None, signatures=None):
    require(not (workspace and signatures), "--signatures applies to single-contract proofs")
    if workspace is None:
        root, m = load(manifest)
        lean = project_path(root, m["lean"])
        proof = project_path(root, m["proof"])
        names = proof_declarations(m)
        modules = [m["module"]]
        source = proof.read_text() + "\n\n" + theorem_commands(names, True)
    else:
        root = workspace.resolve()
        m = suite_manifest(manifest, root)
        lean = project_path(root, m["lean"])
        modules, names, source = suite_theorem_source(m, emit_types=True)
    require(names, "no theorems registered in the manifest")
    output.mkdir(parents=True, exist_ok=False)
    run(["lake", "build", *modules], lean, output / "lake-build.log", timeout=600)
    with tempfile.TemporaryDirectory(prefix="srbl-statements-") as scratch:
        check = Path(scratch) / PROOF_FILE
        check.write_text(source + "\n")
        log = output / "statements.log"
        run(["lake", "setup-file", check], lean, output / "lean-imports.log", timeout=600)
        run(["lake", "env", "lean", "--root", scratch, check], lean, log, timeout=90)
    if signatures:
        compare_statements(log, names, signature_hashes(signatures, names, lean, output))
    lock = output / "theorems.lock.json"
    write_json(lock, {"format": STATEMENT_FORMAT, "sha256": statement_hashes(log, names)})
    return {"status": "review_required", "lock": str(lock), "log": str(log)}
