"""Fresh offline Lean builds for trusted, automatically generated codec models.

The public entry points regenerate proof text from types, never from a saved
proof or registry receipt. Model replay does not establish SDK correspondence.
"""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager, nullcontext
from contextvars import ContextVar
import os
from pathlib import Path
import re
import shutil
import tempfile

from .evidence import fingerprint
from .execution import digest, require, run, write_json
from .lean import statement_hashes
from .manifest import IDENT
from .theorem_registry import theorem_uses

FORMAT = "srbl-codec-replay-v1"
# Lean's elaborated types can contain hygienic names qualified by the module.
MODULE = "CodecProof"

_SESSION = ContextVar("srbl_codec_trees", default=None)


@contextmanager
def session():
    """Amortize clean dependency builds over sequential packages in one strict run.

    The initial and replay jobs never share a generated object. No build products
    cross the lifetime of this context. Every generated proof is always rechecked.
    """
    with tempfile.TemporaryDirectory(prefix="srbl-codecs-") as work:
        trees = {key: (Path(work).resolve() / key, {}) for key in ("initial", "replay")}
        token = _SESSION.set(trees)
        try:
            yield
        finally:
            _SESSION.reset(token)


def _plan(schema):
    from . import codec_generator
    return codec_generator.plan(schema)


def _environment(library):
    # Select an installed toolchain without letting the shim download one.
    pin = (library / "lean-toolchain").read_text().strip()
    require(re.fullmatch(r"leanprover/lean4:v[0-9.]+(?:-rc[0-9]+)?", pin),
            "expected a pinned Lean release")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN_TOOLCHAIN"))}
    if shutil.which("elan"):
        installed = run(["elan", "toolchain", "list"], library, timeout=15)
        require(pin in {row.split()[0] for row in installed.splitlines() if row.strip()},
                f"offline codec check requires installed {pin}")
        env["ELAN_TOOLCHAIN"] = pin
    env.update(LEAN_NUM_THREADS="2", GIT_ALLOW_PROTOCOL="file", CARGO_NET_OFFLINE="true")
    return env


def _check_audits(source, names):
    require(names and all(isinstance(n, str) and IDENT.fullmatch(n) for n in names)
            and len(names) == len(set(names)), "expected distinct generated codec theorem names")
    commands = [s.strip() for s in source.splitlines()]
    for command in ("#audit_local_soroban_theorem", "#emit_soroban_theorem_type"):
        actual = [line for line in commands if line.startswith(command)]
        require(sorted(actual) == sorted(f"{command} {n}" for n in names), "incomplete codec theorem audit")
    require(source.rstrip().endswith("#assert_module_standard_axioms"), "missing codec module audit")


def _build(library, stage, plan, tree=None):
    """Use Lean's own import resolver and a private, initially empty object path."""
    stage.mkdir()
    source = stage / f"{MODULE}.lean"
    source.write_text(plan["source"])
    pins = {"lean-toolchain": digest(library / "lean-toolchain")}
    env = _environment(library)
    log = source.with_suffix(".log")
    with (nullcontext(tree[0]) if tree else tempfile.TemporaryDirectory(prefix="srbl-codec-")) as work:
        root = Path(work).resolve()
        cache = tree[1] if tree else {}
        (root / "SorobanLean").mkdir(parents=True, exist_ok=True)
        env.update(LEAN_PATH=str(root), LEAN_SRC_PATH=str(root))
        shutil.copyfile(library / "lean-toolchain", root / "lean-toolchain")
        shutil.copyfile(source, root / source.name)

        def query(*args):
            scratch = stage / "query.log"
            run(["lean", *args], root, scratch, env=env, timeout=60)
            output = scratch.read_text().strip()
            scratch.unlink()  # Successful path queries contain temporary build paths.
            return output

        version = query("--version")
        release = (root / "lean-toolchain").read_text().strip().split(":v")[1]
        require(version.startswith(f"Lean (version {release},"), "Lean toolchain mismatch")
        standard = (Path(query("--print-prefix")) / "lib/lean").resolve()
        pending = set()

        def imports(relative):
            require(relative not in pending, f"cyclic module import {relative}")
            pending.add(relative)
            for entry in query("--deps", relative).splitlines():
                obj = Path(entry).resolve()
                if obj.is_relative_to(standard):
                    continue
                require(obj.is_relative_to(root / "SorobanLean") and obj.suffix == ".olean",
                        f"unexpected codec dependency {entry}")
                dep = obj.relative_to(root).with_suffix(".lean")
                if dep.as_posix() in pins:
                    continue
                original = library / dep
                require(original.is_file() and original.resolve() == original, f"expected local Lean source {dep}")
                if dep in cache:
                    src_hash, obj_hash, compiler = cache[dep]
                    require(version == compiler and digest(original) == digest(root / dep) == src_hash
                            and digest(obj) == obj_hash, f"changed codec dependency in live session: {dep}")
                    imports(dep)
                else:
                    obj.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(original, root / dep)
                    imports(dep)
                    build_log = stage / "build" / dep.with_suffix(".log")
                    build_log.parent.mkdir(parents=True, exist_ok=True)
                    run(["lean", "-o", obj, dep], root, build_log, env=env, timeout=300)
                    src_hash = digest(root / dep)
                    cache[dep] = (src_hash, digest(obj), version)
                pins[dep.as_posix()] = src_hash
            pending.remove(relative)

        imports(Path(source.name))
        require("SorobanLean/ProofAudit.lean" in pins, "missing Lean proof audit dependency")
        run(["lean", source.name], root, log, env=env, timeout=180)
        require(digest(source) == digest(root / source.name), "codec proof changed during build")
    text = log.read_text()
    require(re.search(rf"^{MODULE}: [1-9][0-9]* declarations audited; axioms used:", text, re.M),
            "missing completed module audit")
    statements = statement_hashes(log, plan["theorems"])
    evidence = dict(statements=statements, dependencies=pins,
                    theorem_dependencies_sha256=fingerprint(theorem_uses(text, statements)),
                    proof=digest(source), lean_toolchain=version)
    write_json(stage / "checked.json", evidence)
    return evidence


def _replay(schema: dict, library: Path, out: Path, *, expected=None, generator=None, scope="codec_model"):
    """Run a trusted local generator twice and compare independent audited builds."""
    library = library.resolve()
    out.mkdir(parents=True, exist_ok=False)
    generate = generator or _plan
    subject = fingerprint(schema)
    plan = generate(schema)
    result = dict(format=FORMAT, status="open", scope=scope, schema_sha256=subject,
                  statements={}, dependencies={}, assumptions=plan["assumptions"],
                  codecs=plan["codecs"], abi_codecs=plan.get("abi_codecs", {}),
                  diagnostics=plan["diagnostics"], sdk_correspondence="open", host_correspondence="open")
    if not plan["theorems"]:
        require(expected is None or expected == {}, "missing expected codec theorems")
        if not result["diagnostics"]:
            result["diagnostics"] = ["no codec theorem was generated from this schema"]
        return result
    _check_audits(plan["source"], plan["theorems"])
    repeated = generate(schema)
    require(repeated == plan and fingerprint(schema) == result["schema_sha256"], "codec generation changed")
    trees = _SESSION.get() or {}
    with ThreadPoolExecutor(max_workers=2) as pool:
        first = pool.submit(_build, library, out / "initial", plan, trees.get("initial"))
        second = pool.submit(_build, library, out / "replay", repeated, trees.get("replay"))
        initial, checked = first.result(), second.result()
    if expected is not None:
        require(isinstance(expected, dict), "expected codec statement lock mapping")
        observed = initial["statements"]
        missing = sorted(expected.keys() - observed.keys())
        extra = sorted(observed.keys() - expected.keys())
        changed_types = sorted(n for n in observed.keys() & expected.keys() if observed[n] != expected[n])
        require(not (missing or extra or changed_types),
                f"codec theorem type lock mismatch: missing {missing}, added {extra}, changed {changed_types}")
    changed = sorted(k for k in initial.keys() | checked.keys() if initial.get(k) != checked.get(k))
    require(not changed, f"codec evidence changed during replay: {', '.join(changed)}")
    require(fingerprint(schema) == result["schema_sha256"], "schema changed during codec replay")
    drift = [p for p, h in checked["dependencies"].items() if digest(library / p) != h]
    require(not drift, f"codec library inputs changed during replay: {', '.join(drift)}")
    result.update(**checked, status="partial" if result["diagnostics"] else "replayed",
                  source=f"initial/{MODULE}.lean", log=f"initial/{MODULE}.log",
                  replay_source=f"replay/{MODULE}.lean", replay_log=f"replay/{MODULE}.log")
    return result


def replay(schema: dict, library: Path, out: Path, *, expected=None):
    """Check only the supplied schema. Use replay_wasm to bind a compiled contract."""
    result = _replay(schema, library, out, expected=expected)
    write_json(out / "report.json", result)
    return result


def replay_wasm(wasm: Path, library: Path, out: Path, *, crate=None, expanded=None, expected=None):
    """Re-extract from the current compiled contract and bind the result to its bytes."""
    from . import type_compiler
    before = digest(wasm)
    schema = type_compiler.extract(wasm, crate=crate, expanded=expanded)
    require(before == schema["wasm_sha256"] == digest(wasm), "changed codec input Wasm")
    result = _replay(schema, library, out, expected=expected)
    require(before == digest(wasm) and schema == type_compiler.extract(wasm, crate=crate, expanded=expanded),
            "changed contract types during codec replay")
    result["wasm_sha256"] = before
    write_json(out / "report.json", result)
    return result
