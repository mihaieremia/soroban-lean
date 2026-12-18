"""Freeze generated Lean propositions, elaborate proofs, and replay in a clean module.

Statements come from trusted local generators. Provider proof text enters only
after freeform_proof.screen, and Lean plus the axiom audits decide it.
A passed receipt certifies the supplied statements under their explicit premises.
Caller-side source and review bindings determine the scope of any ensuing claim.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

from . import lean_env
from .evidence import fingerprint
from .execution import CheckError, digest, require, run, write_json
from .lean import PROOF_FILE, SIGNATURE_VALUE, statement_hashes, theorem_commands
from .manifest import IDENT, shape, string

FORMAT = "srbl-reviewed-replay-v1"
_STAGES = ("freeze", "proof", "replay")
_MARK = "SRBL_REVIEWED_MODULE_AUDITED"
# Defense in depth for trusted generated templates. Lean's local theorem and
# whole-module audits, not textual keyword checks, enforce the axiom boundary.
_FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|run_cmd|run_tac|"
    r"elab|macro|initialize|implemented_by|extern|partial|set_option\s+debug)\b"
    r"|#(?:eval|print|audit|assert|emit|check)|SRBL_(?:THEOREM_TYPE|REVIEWED_MODULE_AUDITED)"
)


def _render(inputs):
    shape(inputs, ("prelude", "statements", "proofs"), "reviewed proof inputs")
    prelude, statements, proofs = (inputs[k] for k in ("prelude", "statements", "proofs"))
    require(isinstance(prelude, str) and isinstance(statements, dict) and statements
            and isinstance(proofs, dict) and statements.keys() == proofs.keys(),
            "expected one proof per statement")
    names = sorted(statements)
    for name in names:
        require(string(name) and IDENT.fullmatch(name) and string(statements[name])
                and string(proofs[name]) and re.match(r"^by\s", proofs[name]),
                "expected a theorem name, proposition and tactic proof")
        require(not re.search(r"(?m)^\s*(?:import|theorem|lemma|def|instance|set_option|namespace|end)\b",
                              proofs[name]), "proof must contain only tactics")
    require(not any(_FORBIDDEN.search(s) for s in (prelude, *statements.values(), *proofs.values())),
            "unsupported generated Lean declaration or proof")
    prefix = "import SorobanLean.ProofAudit\n" + prelude.rstrip() + "\n\nset_option autoImplicit false\n"
    signatures = proof = prefix
    for name in names:
        prop = statements[name]
        signatures += f"\ndef {name} : Prop :=\n  ({prop})\n"
        proof += f"\ntheorem {name} : ({prop}) := {proofs[name]}\n"
    for name in names:
        signatures += f"""
run_cmd do
  let env ← Lean.getEnv
  let some (.defnInfo info) := env.constants.map₂.find? `{name}
    | throwError "expected local statement {name}"
  unless info.type == Lean.mkSort .zero do
    throwError "statement must be a closed proposition"
{SIGNATURE_VALUE}  let payload := Lean.Json.mkObj [("name", Lean.toJson "{name}"),
    ("type", Lean.toJson (reprStr statement))]
  Lean.logInfo m!"SRBL_THEOREM_TYPE {{payload.compress}}"
"""
    suffix = f'\n#assert_module_standard_axioms\nrun_cmd Lean.logInfo "{_MARK}"\n'
    return signatures + suffix, proof + "\n" + theorem_commands(names, True) + suffix


def _project(library, prelude):
    if re.search(r"(?m)^\s*import\s+(?:Aeneas|SorobanLeanAeneas)\b", prelude):
        bridge = library / "aeneas-bridge"
        fee_split = library / "examples/fee-split/lean"
        if (bridge / "lakefile.lean").is_file() or (bridge / ".lake/packages/aeneas/backends/lean/.lake/build/lib/lean/Aeneas.olean").is_file() or not fee_split.is_dir():
            return bridge
        return fee_split
    if re.search(r"(?m)^\s*import\s+Mathlib\b", prelude):
        return library / "examples/fee-split/lean"
    return library


def dependencies(library, prelude):
    """Recompute the primed library pins associated with a generated prelude."""
    library = Path(library).resolve()
    return _pins(library, _project(library, prelude))


def _pins(library, cwd):
    files = [library / "lean-toolchain", library / "SorobanLean/ProofAudit.lean",
             library / ".lake/build/lib/lean/SorobanLean/ProofAudit.olean"]
    if cwd != library:
        files += [cwd / "lean-toolchain", cwd / "lake-manifest.json",
                  cwd / ".lake/packages/aeneas/backends/lean/.lake/build/lib/lean/Aeneas.olean"]
    require(all(p.is_file() for p in files), f"missing primed Lean dependencies in {library}")
    return {str(p.relative_to(library)): digest(p) for p in files}


def _audit(log, names):
    text = log.read_text()
    require(text.count(_MARK) == 1 and "declarations audited; axioms used:" in text
            and not re.search(r"\berror:|declaration uses 'sorry'", text),
            f"missing or failed module audit in {log}")
    return statement_hashes(log, names)


def _receipt(out, inputs, pins):
    sig, proof = _render(inputs)
    names = sorted(inputs["statements"])
    artifacts = {"inputs.json": digest(out / "inputs.json")}
    types = None
    for stage in _STAGES:
        folder = out / stage
        path, log = folder / PROOF_FILE, folder / "lean.log"
        require(not folder.is_symlink() and path.is_file() and log.is_file()
                and not path.is_symlink() and not log.is_symlink(), "invalid proof artifact")
        require(path.read_bytes() == (sig if stage == "freeze" else proof).encode(),
                f"changed {stage} source")
        current = _audit(log, names)
        require(types is None or types == current, f"changed elaborated statement during {stage}")
        types = current
        artifacts.update({str(f.relative_to(out)): digest(f) for f in (path, log)})
    result = dict(format=FORMAT, directory=str(out), status="passed", replay="passed",
                  inputs_sha256=fingerprint(inputs), dependencies=pins,
                  statement_text_sha256={k: sha256(v.encode()).hexdigest()
                                         for k, v in inputs["statements"].items()},
                  statement_sha256=types, proof_sha256=artifacts[f"proof/{PROOF_FILE}"],
                  artifacts=artifacts)
    return dict(result, sha256=fingerprint(result))


def validate(receipt, *, expected_inputs_sha256=None):
    """Check receipt integrity. Use check again for independent Lean verification."""
    try:
        out = Path(receipt["directory"]).resolve(strict=True)
        for file in ("receipt.json", "inputs.json"):
            require(not (out / file).is_symlink(), "linked replay evidence")
        require(json.loads((out / "receipt.json").read_bytes()) == receipt, "changed replay receipt")
        inputs = json.loads((out / "inputs.json").read_bytes())
        if expected_inputs_sha256 is not None:
            require(fingerprint(inputs) == expected_inputs_sha256, "different frozen proof inputs")
        require(_receipt(out, inputs, receipt["dependencies"]) == receipt, "changed replay evidence")
    except (OSError, KeyError, TypeError, ValueError, RuntimeError) as error:
        raise CheckError("invalid replay evidence") from error


def freeze(library, out, *, prelude, statements):
    """Elaborate the statements alone in a fresh Lean process; return their type hashes."""
    placeholder = {name: "by\n  exact (by assumption)" for name in statements}
    signatures, _ = _render(dict(prelude=prelude, statements=statements, proofs=placeholder))
    library, out = Path(library).resolve(), Path(out).resolve()
    cwd = _project(library, prelude)
    env = dict(os.environ, GIT_ALLOW_PROTOCOL="file", CARGO_NET_OFFLINE="true",
               MATHLIB_NO_CACHE_ON_UPDATE="1")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    _pins(library, cwd)
    require(not out.exists(), "use a fresh statement directory")
    out.mkdir(parents=True)
    command, env = lean_env.resolve(cwd, env)
    source, log = out / PROOF_FILE, out / "lean.log"
    source.write_text(signatures)
    try:
        run([*command, "--root", out, source], cwd, log, env=env, timeout=180)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise CheckError(f"unable to elaborate the frozen statement. See {log}") from error
    return _audit(log, sorted(statements))


def check(library, out, *, prelude, statements, proofs):
    """Independently elaborate statements and run two fresh Lean processes."""
    inputs = dict(prelude=prelude, statements=statements, proofs=proofs)
    signatures, proof = _render(inputs)
    library, out = Path(library).resolve(), Path(out).resolve()
    cwd = _project(library, prelude)
    env = dict(os.environ, GIT_ALLOW_PROTOCOL="file", CARGO_NET_OFFLINE="true",
               MATHLIB_NO_CACHE_ON_UPDATE="1")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    pins = _pins(library, cwd)
    require(not out.exists(), "use a fresh reviewed proof directory")
    out.mkdir(parents=True)
    write_json(out / "inputs.json", inputs)
    command, env = lean_env.resolve(cwd, env)
    frozen = None
    for stage in _STAGES:
        scratch = out / stage
        scratch.mkdir()
        source, log = scratch / PROOF_FILE, scratch / "lean.log"
        source.write_text(signatures if stage == "freeze" else proof)
        try:
            run([*command, "--root", scratch, source], cwd, log, env=env, timeout=180)
        except (OSError, subprocess.TimeoutExpired) as error:
            raise CheckError(f"unable to run Lean during {stage}. See {log}") from error
        hashes = _audit(log, sorted(statements))
        require(frozen is None or frozen == hashes, f"changed frozen proposition during {stage}")
        frozen = hashes
        require(pins == _pins(library, cwd), "changed Lean dependencies")
    result = _receipt(out, inputs, pins)
    write_json(out / "receipt.json", result)
    validate(result, expected_inputs_sha256=fingerprint(inputs))
    return result
