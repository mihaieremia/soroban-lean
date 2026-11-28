#!/usr/bin/env python3
"""Extract selected functions from a Soroban Rust crate to an auditable Lean package."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from lean_reuse import build_package as build_lean_audit
from lean_reuse import validate_reuse_path
from lift_effects import lift_effects
from prove_wasm import linked_wasm_argument
from wasm_lean import DECLARATION, MODULE_NAME, install_wasm_proof


ROOT = Path(__file__).resolve().parents[1]
AENEAS_TAG = "nightly-2026.11.12-0d21a9e"
EXTERNAL_SUFFIX = "_Template.lean"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def executable(path, name):
    value = str(path.resolve()) if path else shutil.which(name)
    if not value or not Path(value).is_file():
        raise ValueError(f"{name} is required, provide --{name} or add it to PATH")
    return value


def run(command, cwd):
    subprocess.run([str(item) for item in command], cwd=cwd, check=True)


def build_release_wasm(manifest, toolchain):
    stellar = shutil.which("stellar")
    if stellar is None:
        raise ValueError("stellar is required on PATH for --build-wasm")
    crate = manifest.parent
    env = os.environ.copy()
    if toolchain:
        env["RUSTUP_TOOLCHAIN"] = toolchain
    stellar_version = subprocess.check_output([stellar, "--version"], cwd=crate, text=True).strip()
    rustc_version = subprocess.check_output(
        ["rustc", "--version", "--verbose"], cwd=crate, env=env, text=True,
    ).strip()
    with tempfile.TemporaryDirectory(prefix="soroban-lean-build-") as directory:
        command = [
            stellar, "contract", "build", "--manifest-path", str(manifest),
            "--locked", "--profile", "release", "--out-dir", directory,
        ]
        subprocess.run(command, cwd=crate, env=env, check=True)
        artifacts = sorted(Path(directory).glob("*.wasm"))
        if len(artifacts) != 1:
            raise ValueError(
                f"expected one contract Wasm from {manifest}, got {len(artifacts)}; "
                "pass the specific contract crate manifest"
            )
        artifact = artifacts[0]
        wasm = artifact.read_bytes()
        if not wasm.startswith(b"\0asm"):
            raise ValueError(f"Stellar CLI produced a file without a Wasm header: {artifact.name}")
    return wasm, {
        "file": "contract.wasm",
        "stellar_command": command,
        "stellar_version": stellar_version,
        "rustc_version": rustc_version,
        "rustup_toolchain": env.get("RUSTUP_TOOLCHAIN"),
        "built_filename": artifact.name,
        "profile": "release",
    }


def wasm_evidence(wasm, inspector):
    if wasm is None:
        return None, None
    wasm_hash = hashlib.sha256(wasm).hexdigest()
    if not inspector:
        return wasm_hash, None

    with tempfile.TemporaryDirectory(prefix="soroban-lean-inspect-") as directory:
        artifact = Path(directory) / "contract.wasm"
        artifact.write_bytes(wasm)
        result = subprocess.run(
            [str(inspector.resolve()), "--inspect", str(artifact)],
            check=False, capture_output=True, text=True,
        )
    if result.returncode != 0:
        raise ValueError(f"Wasm inspection failed: {result.stdout.strip() or result.stderr.strip()}")
    report = json.loads(result.stdout)
    if not isinstance(report, dict) or report.get("status") != "ok":
        raise ValueError(f"invalid Wasm inspection report: {report!r}")

    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    proofs = json.loads((ROOT / "coverage" / "proofs.json").read_text())
    known = {
        tuple(target["import"]): target
        for target in inventory["targets"]
        if "import" in target
    }
    for entry in report["imports"]:
        target = known.get((entry["module"], entry["field"]))
        entry["target"] = target["id"] if target else None
        entry["proof_scope"] = proofs.get(entry["target"], {}).get("scope")
        entry["protocol_eligible"] = bool(target and all(
            (target["min_protocol"] is None or target["min_protocol"] <= version)
            and (target["max_protocol"] is None or version <= target["max_protocol"])
            for version in (report["ledger_protocol"], report["interface_protocol"])
        ))
    report["host_revision"] = inventory["host_revision"]
    return wasm_hash, report


def build_package(args, output):
    aeneas_source = (
        f"path = {json.dumps(str(args.aeneas_library.resolve()))}"
        if args.aeneas_library else
        'git = "https://github.com/AeneasVerif/aeneas"\n'
        f'rev = "{AENEAS_TAG}"\nsubDir = "backends/lean"'
    )
    (output / "lakefile.toml").write_text(
        f'name = "extracted_contract"\n'
        f'defaultTargets = ["{args.name}"]\n\n'
        f'[[lean_lib]]\nname = "{args.name}"\n\n'
        '[[require]]\nname = "soroban_lean"\n'
        f'path = {json.dumps(str(ROOT))}\n\n'
        f'[[require]]\nname = "aeneas"\n{aeneas_source}\n'
    )
    shutil.copyfile(ROOT / "lean-toolchain", output / "lean-toolchain")


def install_external_models(code, models):
    missing = []
    installed = {}
    for template in sorted(code.glob(f"*{EXTERNAL_SUFFIX}")):
        name = template.name.removesuffix(EXTERNAL_SUFFIX) + ".lean"
        supplied = models / name if models else None
        installed_path = code / name
        relative_path = str(installed_path.relative_to(code.parent.parent))
        if supplied and supplied.is_file():
            shutil.copyfile(supplied, installed_path)
        if installed_path.is_file():
            installed[relative_path] = digest(installed_path)
        else:
            missing.append(relative_path)
    return missing, installed


def translated_source_hashes(crate, workspace, translation):
    sources, files = set(), {}
    for function in translation["functions"]:
        span = function.get("source")
        if function.get("is_local") and span and span.get("file"):
            paths = {(base / span["file"]).resolve() for base in (workspace, crate)}
            matches = [path for path in paths if path.is_relative_to(workspace) and path.is_file()]
            if len(matches) == 1:
                filename = matches[0].relative_to(workspace).as_posix()
                sources.add(filename)
                if function.get("rust_name"):
                    files[function["rust_name"]] = filename
    return {name: digest(workspace / name) for name in sorted(sources)}, files


def source_wasm_roots(translation, requested):
    roots = {}
    for entry in translation["functions"]:
        if entry.get("rust_name") not in requested or not entry.get("is_local") or entry.get("is_opaque"):
            continue
        lean_name = entry.get("lean_name")
        if not isinstance(lean_name, str) or not DECLARATION.fullmatch(lean_name):
            raise ValueError(f"invalid translated source root for {entry['rust_name']}")
        roots[entry["rust_name"]] = lean_name
    if not roots:
        raise ValueError("a source-to-Wasm proof requires an exact, local translated Rust root")
    return roots


def qualify_generated_bool(path):
    lines = path.read_text().splitlines(keepends=True)
    substitutions = 0
    for index, line in enumerate(lines):
        if not line.startswith("def "):
            continue
        signature, separator, body = line.partition(":=")
        signature, count = re.subn(r"(: (?:Result )?)Bool(?=[\s),]|$)", r"\1_root_.Bool", signature)
        lines[index] = signature + separator + body
        substitutions += count
    raw_sha256 = digest(path)
    path.write_text("".join(lines))
    return {"raw_functions_sha256": raw_sha256, "qualified_bool_tokens": substitutions}


def scope_generated_discriminants(path, namespace):
    """Replay the original Aeneas attributes with package-specific instance names."""
    original = path.read_text()
    pattern = re.compile(
        r"(?m)^@\[discriminant (?P<scalar>(?:u|i)(?:8|16|32|64|128|size))"
        r"(?: \[(?P<values>[0-9, ]+)\])?(?P<separator>,[ \t\n]+|\][ \t]*\n)"
        r"(?=(?:rust_type\s+\"[^\"\n]+\"\]\n)?inductive (?P<enum>[a-zA-Z_][\w.]*))"
    )
    matches = list(pattern.finditer(original))
    if not matches or len(matches) != original.count("@[discriminant "):
        raise ValueError("unrecognized generated discriminant attribute")
    enums = [match["enum"] for match in matches]
    if len(set(enums)) != len(enums):
        raise ValueError("duplicate generated enum name for discriminant scoping")
    replay = []
    for match in matches:
        instance_scope = f"{namespace}.Discriminants.{match['enum']}"
        original_values = match["values"]
        values = f"(some [{original_values}])" if original_values is not None else "none"
        replay.extend((
            f"namespace {instance_scope}",
            "#eval Aeneas.Discriminant.generateReadDiscriminant "
            f"``{namespace}.{match['enum']} .{match['scalar'].capitalize()} {values}",
            f"end {instance_scope}", "",
        ))
    raw_sha256 = digest(path)
    scoped = pattern.sub(lambda match: "@[" if match["separator"].startswith(",") else "", original)
    if re.search(r"(?m)^module$", scoped):
        header = "public import Aeneas\n"
        if scoped.count(header) != 1:
            raise ValueError("unexpected generated types module imports")
        scoped = scoped.replace(header, header + "public meta import Aeneas.Data.Discriminant\n")
    path.write_text(scoped + "\n" + "\n".join(replay))
    return {"raw_types_sha256": raw_sha256, "scoped_types_sha256": digest(path), "enums": enums}


def qualify_generated_references(path, code_namespace, names):
    text = path.read_text()
    raw_sha256 = digest(path)
    counts = {}
    for name in names:
        # Restrict the rewrite to the expression after a generated monadic binding.
        pattern = re.compile(rf"(?m)(^[ \t]+let [^\n←]*←[ \t]+){re.escape(name)}(?![\w.'])")
        text, counts[name] = pattern.subn(
            lambda match: f"{match[1]}_root_.{code_namespace}.{name}", text,
        )
    path.write_text(text)
    return {"raw_functions_sha256": raw_sha256, "qualified_references": counts}


def annotate_generated_bool_binding(path, function, binding):
    text = path.read_text()
    raw_sha256 = digest(path)
    before, declaration, rest = text.partition(f"\ndef {function}\n")
    body, separator, after = rest.partition("\n\n")
    annotated, count = re.subn(
        rf"(?m)^  let {re.escape(binding)} ←$", f"  let {binding} : _root_.Bool ←", body,
    )
    if not declaration or count != 1:
        raise ValueError(f"expected one untyped binding of {binding} in {function}")
    path.write_text(before + declaration + annotated + separator + after)
    return {
        "raw_functions_sha256": raw_sha256,
        "annotated_functions_sha256": digest(path),
        "function": function,
        "binding": binding,
    }


def specialize_generated_mut_borrows(path, function):
    text = path.read_text()
    input_sha256 = digest(path)
    before, declaration, rest = text.partition(f"\ndef {function}\n")
    body, separator, after = rest.partition("\n\n")
    if not declaration:
        raise ValueError(f"expected a generated definition of {function}")
    sites = (
        ("ok_or_else_back", "core.option.Option.ok_or_else"),
        ("branch_back", "core.result.Result.Insts.CoreOpsTry.branch"),
    )
    for writeback, callee in sites:
        # The mutable form is identified by its forward/backward pair binding.
        pattern = rf"(?m)^(  let \([\w]+, {writeback}\) ←\s+){re.escape(callee)}(?=\s)"
        body, count = re.subn(pattern, rf"\g<1>{callee}_mut", body)
        if count != 1:
            raise ValueError(f"expected one borrow writeback from {callee} in {function}")
    path.write_text(before + declaration + body + separator + after)
    return {
        "input_functions_sha256": input_sha256,
        "specialized_functions_sha256": digest(path),
        "function": function,
        "callees": [callee for _, callee in sites],
    }


def specialize_generated_refcell_borrows(path, helper, caller, *additional_callers):
    text = path.read_text()
    input_sha256 = digest(path)
    sites = (
        (f"\ndef\n  {helper}\n", "  let (r1, _) ←\n    core.result.Result.map_err\n", "map_err", "map_err_refmut"),
        *((f"\ndef {name}\n", "  let (cf, _) ← core.result.Result.Insts.CoreOpsTry.branch r\n",
           "branch", "branch_mut") for name in (caller, *additional_callers)),
    )
    for header, original, operation, adapter in sites:
        before, declaration, rest = text.partition(header)
        body, separator, after = rest.partition("\n\n")
        if not declaration or body.count(original) != 1:
            raise ValueError(f"expected one generated RefCell adapter call in {header.strip()}")
        replacement = original.replace(f".{operation}", f".{adapter}")
        text = before + declaration + body.replace(original, replacement) + separator + after
    path.write_text(text)
    return {
        "input_functions_sha256": input_sha256,
        "specialized_functions_sha256": digest(path),
        "helper": helper,
        "caller": caller,
        **({"additional_callers": list(additional_callers)} if additional_callers else {}),
    }


def extract(args):
    manifest = args.manifest.resolve()
    if not manifest.is_file() or manifest.name != "Cargo.toml":
        raise ValueError("--manifest must point to a Cargo.toml")
    crate = manifest.parent
    source_workspace = args.source_workspace.resolve() if args.source_workspace else crate
    if not crate.is_relative_to(source_workspace) or not (source_workspace / "Cargo.toml").is_file():
        raise ValueError("--source-workspace must contain the crate and a Cargo.toml")
    output = args.output.resolve()
    validate_reuse_path(output, args.reuse_lean_from)
    if output == crate or output in crate.parents:
        raise ValueError("the output must be separate from the Rust crate")
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    charon = executable(args.charon, "charon")
    aeneas = executable(args.aeneas, "aeneas")
    wasm_build = None
    if args.build_wasm:
        wasm, wasm_build = build_release_wasm(manifest, args.wasm_toolchain)
    else:
        wasm = args.wasm.read_bytes() if args.wasm else None
    wasm_hash, inspection = wasm_evidence(wasm, args.wasm_inspector)
    output.mkdir(parents=True, exist_ok=True)
    if wasm_build:
        (output / wasm_build["file"]).write_bytes(wasm)
    code = output / args.name / "Code"
    code.mkdir(parents=True)
    llbc = output / "contract.llbc"
    roots = [token for name in args.root for token in ("--start-from", name)]
    included = [token for name in args.include_rust for token in ("--include", name)]
    opaque = [token for name in args.opaque for token in ("--opaque", name)]
    cargo = ["--", *args.cargo_arg] if args.cargo_arg else []
    run([charon, "cargo", "--preset=aeneas", "--dest-file", llbc, *roots, *included, *opaque, *cargo], crate)
    options = ["-use-lean-modules", "false"] if args.effect_root else []
    run([
        aeneas, "-backend", "lean", "-dest", output,
        "-subdir", f"{args.name}/Code", "-namespace", f"{args.name}.Code",
        "-split-files", "-emit-json", "-abort-on-error", *options, llbc,
    ], crate)
    functions_path = code / "Funs.lean"
    if not functions_path.is_file():
        raise ValueError("Aeneas did not generate the expected Code/Funs.lean")
    discriminants = None
    if args.scope_lean_discriminants:
        discriminants = scope_generated_discriminants(code / "Types.lean", f"{args.name}.Code")
    bool_qualification = qualify_generated_bool(functions_path) if args.qualify_lean_bool else None
    reference_qualification = None
    if args.qualify_lean_reference:
        reference_qualification = qualify_generated_references(
            functions_path, f"{args.name}.Code", args.qualify_lean_reference,
        )
    bool_binding = None
    if args.annotate_lean_bool_binding:
        bool_binding = annotate_generated_bool_binding(functions_path, *args.annotate_lean_bool_binding)
    mutable_borrows = None
    if args.specialize_lean_mut_borrows:
        mutable_borrows = specialize_generated_mut_borrows(functions_path, args.specialize_lean_mut_borrows)
    refcell_borrows = None
    if args.specialize_lean_refcell_borrows:
        refcell_borrows = specialize_generated_refcell_borrows(functions_path, *args.specialize_lean_refcell_borrows)
    translation_path = output / "translation.json"
    translation = json.loads(translation_path.read_text())
    if not isinstance(translation, dict) or not isinstance(translation.get("functions"), list):
        raise ValueError("Aeneas did not emit a function translation manifest")
    source_hashes, source_files = translated_source_hashes(crate, source_workspace, translation)
    effects = None
    generated_theorems = []
    if args.effect_root:
        effects = lift_effects(output, args.name, args.effect_root, args.effect_external)
        effects["sha256"] = digest(output / effects["file"])
        generated_theorems = [function["source_theorem"] for function in effects["functions"]]
    missing, models = install_external_models(code, args.external_models)
    build_package(args, output)
    bridge = output / args.name / "Bridge.lean"
    if args.bridge:
        shutil.copyfile(args.bridge, bridge)
    imports = ["import SorobanLean", f"import {args.name}.Code.Funs"]
    if effects:
        imports.append(f"import {effects['module']}")
    if args.bridge:
        imports.append(f"import {args.name}.Bridge")
    theorems = list(dict.fromkeys([*generated_theorems, *args.theorem]))
    audits = [f"#audit_soroban_theorem {name}" for name in theorems]
    wasm_proof = None
    if args.wasm_proof:
        wasm_proof, proof_imports, proof_audits = install_wasm_proof(
            wasm, output, args.name, args.wasm_proof, args.wasm_theorem,
            linked_wasm=[(module, path.read_bytes()) for module, path in args.linked_wasm],
        )
        imports.extend(proof_imports)
        audits.extend(proof_audits)
    wasm_bridge_proof = None
    if args.wasm_bridge:
        roots = source_wasm_roots(translation, args.root)
        bridge_module = f"{args.name}.WasmBridge"
        bridge_file = output / args.name / "WasmBridge.lean"
        shutil.copyfile(args.wasm_bridge, bridge_file)
        imports.append(f"import {bridge_module}")
        artifacts = [
            entry["definition"] for entry in [wasm_proof["artifact"], *wasm_proof.get("linked_artifacts", [])]
        ]
        source_names = ", ".join(dict.fromkeys(roots.values()))
        if args.linked_wasm:
            audit = "#audit_soroban_linked_source_wasm_theorem"
            target = f"[{', '.join(artifacts)}]"
        else:
            audit = "#audit_soroban_source_wasm_theorem"
            target = artifacts[0]
        audits.extend(f"{audit} {name} for {target} from [{source_names}]" for name in args.wasm_bridge_theorem)
        wasm_bridge_proof = {
            "scope": "rust-source-and-lean-wasm-model",
            "file": bridge_file.relative_to(output).as_posix(),
            "sha256": digest(bridge_file),
            "source_roots": roots,
            "artifact": artifacts[0],
            "requested_theorems": args.wasm_bridge_theorem,
            "checked_theorems": [],
        }
        if args.linked_wasm:
            wasm_bridge_proof["artifacts"] = artifacts
        if args.source_workspace:
            for root in roots:
                if root not in source_files:
                    raise ValueError(f"could not locate the source file for translated Rust root: {root}")
            wasm_bridge_proof["source_files"] = {root: source_files[root] for root in roots}
    (output / f"{args.name}.lean").write_text("\n".join([*imports, "", *audits, ""]))

    report = {
        "manifest": str(manifest),
        "manifest_sha256": digest(manifest),
        "rust_roots": args.root,
        "opaque_items": args.opaque,
        "cargo_arguments": args.cargo_arg,
        "cargo_lock_sha256": digest(source_workspace / "Cargo.lock")
        if (source_workspace / "Cargo.lock").is_file() else None,
        "translated_local_sources_sha256": source_hashes,
        "llbc_sha256": digest(llbc),
        "translation_sha256": digest(translation_path),
        "generated_functions_sha256": digest(functions_path),
        "aeneas_sha256": digest(Path(aeneas)),
        "charon_sha256": digest(Path(charon)),
        "wasm_sha256": wasm_hash,
        "wasm_build": wasm_build,
        "wasm_inspection": inspection,
        "wasm_proof": wasm_proof,
        "wasm_bridge_proof": wasm_bridge_proof,
        "bridge_sha256": digest(bridge) if args.bridge else None,
        "scope": "rust-source-model",
        "effect_lift": effects,
        "lean_build_checked": False,
        "missing_external_models": missing,
        "external_models_sha256": models,
        "requested_theorems": args.theorem,
        "checked_theorems": [],
    }
    if args.include_rust:
        report["included_rust_items"] = args.include_rust
    if bool_qualification is not None:
        report["lean_bool_qualification"] = bool_qualification
    if discriminants is not None:
        report["lean_discriminants"] = discriminants
    if reference_qualification is not None:
        report["lean_reference_qualification"] = reference_qualification
    if bool_binding is not None:
        report["lean_bool_binding_annotation"] = bool_binding
    if mutable_borrows is not None:
        report["lean_mut_borrow_specialization"] = mutable_borrows
    if refcell_borrows is not None:
        report["lean_refcell_borrow_specialization"] = refcell_borrows
    report_path = output / "extraction.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    if args.check:
        if missing:
            raise ValueError(f"provide Lean models for: {', '.join(missing)}")
        lean_reuse = build_lean_audit(output, args.name, args.reuse_lean_from)
        if lean_reuse is not None:
            report["lean_reuse"] = lean_reuse
        report["lean_build_checked"] = True
        report["checked_theorems"] = theorems
        if wasm_proof:
            wasm_proof["checked_theorems"] = args.wasm_theorem
        if wasm_bridge_proof:
            wasm_bridge_proof["checked_theorems"] = args.wasm_bridge_theorem
        report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--source-workspace", type=Path, help="workspace root for source and lockfile hashes")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--name", required=True)
    parser.add_argument("--root", action="append", default=[], help="Charon item filter")
    parser.add_argument("--include-rust", action="append", default=[],
                        help="Charon filter for Rust dependencies to translate when reached")
    parser.add_argument("--opaque", action="append", default=[], help="delegate a Rust item to a Lean model")
    parser.add_argument("--cargo-arg", action="append", default=[], help="argument to pass to Cargo")
    parser.add_argument("--aeneas-home", type=Path, help=f"unpacked {AENEAS_TAG} release")
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path, help="local backends/lean checkout")
    parser.add_argument("--external-models", type=Path)
    parser.add_argument("--qualify-lean-bool", action="store_true",
                        help="qualify Bool types on generated def lines")
    parser.add_argument("--scope-lean-discriminants", action="store_true",
                        help="scope Aeneas's generated enum instances for composition with other crates")
    parser.add_argument("--qualify-lean-reference", action="append", default=[],
                        help="qualify a generated function name immediately after a monadic binding")
    parser.add_argument("--annotate-lean-bool-binding", nargs=2, metavar=("FUNCTION", "BINDING"),
                        help="annotate one generated monadic binding as Bool")
    parser.add_argument("--specialize-lean-mut-borrows", metavar="FUNCTION",
                        help="select mutable Option and Result models for writebacks in one generated function")
    parser.add_argument("--specialize-lean-refcell-borrows", nargs="+", metavar="FUNCTION",
                        help="select callback-returning Result models for a RefCell helper and its callers")
    parser.add_argument("--effect-root", action="append", default=[],
                        help="lift an extracted Lean root over an explicit effect monad")
    parser.add_argument("--effect-external", action="append", default=[],
                        help="replace an opaque Lean call with a parameter of the effect lift")
    parser.add_argument("--bridge", type=Path, help="Lean file importing generated and host modules")
    parser.add_argument("--theorem", action="append", default=[], help="fully qualified theorem")
    wasm_input = parser.add_mutually_exclusive_group()
    wasm_input.add_argument("--wasm", type=Path, help="record an independently built Wasm hash")
    wasm_input.add_argument("--build-wasm", action="store_true",
                            help="build and retain a locked Stellar CLI release Wasm")
    parser.add_argument("--wasm-toolchain", help="Rustup toolchain for the release Wasm build")
    parser.add_argument("--linked-wasm", type=linked_wasm_argument, action="append", default=[],
                        metavar="MODULE=PATH", help="additional artifact, repeatable in proof order")
    parser.add_argument("--wasm-inspector", type=Path, help="use the built soroban-vm to inspect Wasm")
    parser.add_argument("--wasm-proof", type=Path, help="Lean file certifying the embedded Wasm bytes")
    parser.add_argument("--wasm-theorem", action="append", default=[],
                        help="fully qualified artifact theorem")
    parser.add_argument("--wasm-bridge", type=Path, help="Lean file relating extracted Rust and exact Wasm")
    parser.add_argument("--wasm-bridge-theorem", action="append", default=[],
                        help="fully qualified artifact theorem mentioning an extracted source root")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--reuse-lean-from", type=Path, help="trusted local audit package with compiled Lean modules")
    args = parser.parse_args()
    if not MODULE_NAME.fullmatch(args.name):
        parser.error("--name must be a single capitalized Lean module name")
    if not all(DECLARATION.fullmatch(name) for name in args.theorem):
        parser.error("--theorem requires fully qualified Lean identifiers")
    if not all(DECLARATION.fullmatch(name) for name in args.wasm_theorem):
        parser.error("--wasm-theorem requires fully qualified Lean identifiers")
    if not all(DECLARATION.fullmatch(name) for name in args.wasm_bridge_theorem):
        parser.error("--wasm-bridge-theorem requires fully qualified Lean identifiers")
    if not all(DECLARATION.fullmatch(name) for name in args.qualify_lean_reference):
        parser.error("--qualify-lean-reference requires a qualified Lean identifier under Code")
    if args.annotate_lean_bool_binding:
        function, binding = args.annotate_lean_bool_binding
        if not DECLARATION.fullmatch(function) or not re.fullmatch(r"[a-zA-Z_]\w*", binding):
            parser.error("--annotate-lean-bool-binding requires a function under Code and a local name")
    if args.specialize_lean_mut_borrows and not DECLARATION.fullmatch(args.specialize_lean_mut_borrows):
        parser.error("--specialize-lean-mut-borrows requires a qualified function under Code")
    if args.specialize_lean_refcell_borrows and (
        len(args.specialize_lean_refcell_borrows) < 2
        or not all(DECLARATION.fullmatch(name) for name in args.specialize_lean_refcell_borrows)
    ):
        parser.error("--specialize-lean-refcell-borrows requires a helper and at least one caller identifier")
    if args.reuse_lean_from and not args.check:
        parser.error("--reuse-lean-from requires --check")
    if args.theorem and not (args.check and args.bridge):
        parser.error("--theorem requires --check and a --bridge file")
    if args.effect_external and not args.effect_root:
        parser.error("--effect-external requires an --effect-root")
    if args.effect_root and not args.effect_external:
        parser.error("--effect-root requires an --effect-external")
    if args.aeneas_home:
        if args.charon or args.aeneas or args.aeneas_library:
            parser.error("--aeneas-home supplies --charon, --aeneas, and --aeneas-library")
        args.charon = args.aeneas_home / "charon"
        args.aeneas = args.aeneas_home / "aeneas"
        args.aeneas_library = args.aeneas_home / "backends" / "lean"
    if args.wasm_toolchain and not args.build_wasm:
        parser.error("--wasm-toolchain requires --build-wasm")
    reserved_modules = {"code"}
    if args.bridge:
        reserved_modules.add("bridge")
    if args.wasm_bridge:
        reserved_modules.add("wasmbridge")
    if any(module.casefold() in reserved_modules for module, _ in args.linked_wasm):
        parser.error("--linked-wasm module names must differ from generated extraction and proof modules")
    has_wasm = args.wasm or args.build_wasm
    if args.wasm_inspector and not has_wasm:
        parser.error("--wasm-inspector requires --wasm or --build-wasm")
    if (args.wasm_proof or args.wasm_theorem or args.linked_wasm) and not (
        args.wasm_proof and args.wasm_theorem and has_wasm and args.check
    ):
        parser.error("artifact proofs require --wasm or --build-wasm, plus --wasm-proof, --wasm-theorem, and --check")
    if (args.wasm_bridge or args.wasm_bridge_theorem) and not (
        args.wasm_bridge and args.wasm_bridge_theorem and args.wasm_proof
    ):
        parser.error("source-to-Wasm proofs require --wasm-bridge, --wasm-bridge-theorem, and an artifact proof")
    try:
        extract(args)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
