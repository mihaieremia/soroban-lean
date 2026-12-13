"""Offline, fresh source-to-export proof for the supported U32 fragment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
KINDS = "no host calls, canonical U32 pairs, successful instantiation and sufficient resources"
IDENT = r"[A-Za-z_][A-Za-z0-9_]*"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory(project):
    files = [project / "Cargo.toml", project / "Cargo.lock", *sorted((project / "src").rglob("*"))]
    return {str(p.relative_to(project)): digest(p) for p in files if p.is_file()}


def generate(names, rows):
    """Use all function exports. Missing or ambiguous source mapping is a hard failure."""
    if not names or len(set(names)) != len(names):
        raise ValueError("empty or duplicated function export list")
    proof = (HERE / "Prelude.lean.in").read_text()
    template = (HERE / "Method.lean.in").read_text()
    claims = {}
    for i, name in enumerate(names):
        if not re.fullmatch(IDENT, name):
            raise ValueError(f"unsupported export name {name!r}")
        matches = [r for r in rows if r["local"] and r["public"] and r["body_available"]
                   and r["name"] == name]
        if len(matches) != 1 or len(matches[0]["lean_candidates"]) != 1:
            raise ValueError(f"{name}: expected exactly one extracted body")
        row = matches[0]
        method = row["lean_candidates"][0]
        if not re.fullmatch(rf"(?:{IDENT}\.)+{name}", method):
            raise ValueError(f"{name}: method name mismatch")
        proof += template.replace("@METHOD@", method).replace("@IDX@", str(i)).replace("@NAME@", name)
        proof += f"\n\n#audit_local_soroban_theorem check{i}\n\n"
        claims[name] = dict(method=method, file=row["file"], line=row["line"], theorem=f"check{i}")
    return proof + "#assert_module_standard_axioms\n", claims


def check(project, out, controls):
    env = dict(os.environ, CARGO_NET_OFFLINE="true", MATHLIB_NO_CACHE_ON_UPDATE="1",
               CARGO_BUILD_JOBS="3", LEAN_NUM_THREADS="2")
    for key in ("CARGO_TARGET_DIR", "PYTHONPATH", "LEAN_PATH"):
        env.pop(key, None)

    def run(*cmd, cwd=ROOT, reject=False):
        result = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=600)
        with (out / "replay.log").open("a") as log:
            print(*cmd, file=log)
            print(result.stdout, file=log)
        if (result.returncode != 0) != reject:
            raise ValueError(f"unexpected exit {result.returncode} from {cmd[0]}, see replay.log")
        return result.stdout.strip()

    work = out / "project"
    work.mkdir()
    source = project or ROOT / "tests/fixtures/quota"
    shutil.copyfile(source / "Cargo.toml", work / "Cargo.toml")
    shutil.copytree(source / "src", work / "src")
    if (source / "tests").is_dir():
        shutil.copytree(source / "tests", work / "tests")
    if project:
        shutil.copyfile(source / "Cargo.lock", work / "Cargo.lock")
    else:
        lock = (HERE.parent / "fee.lock").read_text().replace("fee-split-contract", "quota-policy")
        (work / "Cargo.lock").write_text(lock)
        shutil.copyfile(HERE / "Fixture.rs", work / "src/lib.rs")
    before = inventory(work)
    run("stellar", "contract", "build", "--manifest-path", "Cargo.toml", "--locked",
        "--optimize=false", "--out-dir", "wasm", cwd=work)
    wasm, = (work / "wasm").glob("*.wasm")
    run("wasm-tools", "validate", wasm)
    pin = digest(wasm)
    names = json.loads(run("node", "-e", """
      const m = new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));
      console.log(JSON.stringify(WebAssembly.Module.exports(m)
        .filter(e => e.kind === 'function').map(e => e.name)));
    """, wasm))
    cli = [sys.executable, ROOT / "cli/srbl.py"]
    run(*cli, "init", "--soroban-lean", ROOT, "--json", cwd=work)
    run(*cli, "extract", "--out", "extracted", "--json", cwd=work)
    extracted = work / "extracted"
    rows = json.loads((extracted / "rust-inventory.json").read_text())
    proof, claims = generate(names, rows)
    (out / "Proof.lean").write_text(proof)
    run("lake", "build", "SorobanLean.Wasm.CheckedArithmetic")
    deps = run("lake", "env", "printenv", "LEAN_PATH", cwd=ROOT / "examples/fee-split/lean").splitlines()[-1]
    env["LEAN_PATH"] = os.pathsep.join(map(str, (extracted, out, ROOT / ".lake/build/lib/lean", deps)))
    env["SRBL_WASM"] = str(wasm)
    run("lean", "-R", HERE, "-o", out / "Translation.olean", HERE / "Translation.lean")
    directory = extracted / "ContractAeneas"
    (directory / "TypesExternal.lean").write_text(
        "import Aeneas\nabbrev soroban_sdk_aeneas_shim.Env := Unit\n")
    for module in ("TypesExternal", "Types", "Funs"):
        run("lean", "-R", extracted, "-o", directory / f"{module}.olean", directory / f"{module}.lean")
    result = run("lean", "-R", out, out / "Proof.lean")
    if "declarations audited" not in result:
        raise ValueError("missing Lean audit")
    observations = {}
    if controls:
        observations = json.loads(run("node", HERE / "controls.js", wasm))
        # Change only the mask operation from AND to OR. The module remains valid.
        code = bytes.fromhex("20 00 20 01 83 42 84 80 80 80 70 83")
        if wasm.read_bytes().count(code) != 1:
            raise ValueError("control does not match fixture")
        changed = out / "changed.wasm"
        changed.write_bytes(wasm.read_bytes().replace(code, code[:4] + b"\x84" + code[5:]))
        run("wasm-tools", "validate", changed)
        env["SRBL_WASM"] = str(changed)
        failure = run("lean", "-R", out, out / "Proof.lean", reject=True)
        if "unsolved goals" not in failure or f"{claims['mask']['theorem']} uses [sorryAx]" not in failure:
            raise ValueError("control failed for an unexpected reason")
        # Both opcodes are admitted, and have identical zero-divisor behavior.
        # The quotient proof must reject the wrong successful return value.
        code = bytes.fromhex("a7 20 01 a7 6e ad 42 20 86")
        if wasm.read_bytes().count(code) != 1:
            raise ValueError("division control does not match fixture")
        changed = out / "changed-quotient.wasm"
        changed.write_bytes(wasm.read_bytes().replace(code, code[:4] + b"\x70" + code[5:]))
        run("wasm-tools", "validate", changed)
        env["SRBL_WASM"] = str(changed)
        failure = run("lean", "-R", out, out / "Proof.lean", reject=True)
        if "unsupported layout" in failure or f"{claims['quotient']['theorem']} uses [sorryAx]" not in failure:
            raise ValueError("division control failed for an unexpected reason")
        # Both shift directions are supported. Swapping the instructions
        # preserves their trap condition but changes their computed results.
        left = bytes.fromhex("20 01 42 20 88 a7 74 ad 42 20 86")
        right = bytes.fromhex("20 01 42 20 88 a7 76 ad 42 20 86")
        original = wasm.read_bytes()
        if original.count(left) != 1 or original.count(right) != 1:
            raise ValueError("shift control does not match fixture")
        swapped = bytearray(original)
        for previous, replacement in ((left, right), (right, left)):
            pos = original.index(previous)
            swapped[pos:pos + len(previous)] = replacement
        changed = out / "changed-shifts.wasm"
        changed.write_bytes(swapped)
        run("wasm-tools", "validate", changed)
        env["SRBL_WASM"] = str(changed)
        failure = run("lean", "-R", out, out / "Proof.lean", reject=True)
        if "unsupported layout" in failure or any(
                f"{claims[name]['theorem']} uses [sorryAx]" not in failure
                for name in ("shift_left", "shift_right")):
            raise ValueError("shift control failed for an unexpected reason")
        # A returning panic handler leaves the final unreachable intact. This
        # deliberately falls outside the accepted call graph and must fail closed.
        handler = bytes.fromhex("03 00 00 0b 47 01 01 7f 23")
        if wasm.read_bytes().count(handler) != 1:
            raise ValueError("unwind control does not match fixture")
        changed = out / "changed-unwind.wasm"
        changed.write_bytes(wasm.read_bytes().replace(handler, handler[:2] + b"\x01" + handler[3:]))
        run("wasm-tools", "validate", changed)
        env["SRBL_WASM"] = str(changed)
        failure = run("lean", "-R", out, out / "Proof.lean", reject=True)
        if "unsupported layout or missing function" not in failure or any(
                f"{claims[name]['theorem']} uses [sorryAx]" not in failure
                for name in ("credit", "debit", "scale", "quotient", "remainder", "shift_left", "shift_right")):
            raise ValueError("unwind control failed for an unexpected reason")
    if digest(wasm) != pin or before != inventory(work):
        raise ValueError("artifact or source changed")
    return dict(status="proved_under_assumptions", scope=KINDS, sources=before, wasm_sha256=pin,
                exports=claims, controls=controls, runtime_observations=observations,
                extracted_sha256=digest(directory / "Funs.lean"),
                proof_sha256=digest(out / "Proof.lean"), interpreter_sha256=digest(HERE / "Translation.lean"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--project", type=Path, help="trusted standalone locked contract")
    parser.add_argument("--controls", action="store_true", help="default fixture only")
    args = parser.parse_args()
    if args.project and args.controls:
        parser.error("controls apply to the bundled fixture")
    out = args.out.resolve()
    out.mkdir(parents=True)
    try:
        report = check(args.project, out, args.controls)
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as err:
        report = dict(status="incomplete", error=str(err))
    text = json.dumps(report, indent=2)
    (out / "report.json").write_text(text + "\n")
    print(text)
    sys.exit(0 if report["status"] == "proved_under_assumptions" else 1)
