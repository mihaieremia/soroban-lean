"""Rebuild automatic source proofs in fresh Lake projects using primed dependencies."""
import json
import os
from pathlib import Path
import shutil

from .demo import offline
from .execution import digest, require, run, write_json
from .lean import PROOF_FILE, compare_statements, theorem_commands


def module_sources(lean: Path) -> list[Path]:
    """Keep distinct module paths, even when sibling directories use the same filename."""
    root = lean / "EndpointScan"
    require(root.is_dir() and not root.is_symlink(), "missing or linked EndpointScan directory")
    files = []
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), "linked entry in generated EndpointScan sources")
        if path.suffix == ".lean" and path.is_file():
            files.append(path)
    return files


def module_pins(lean: Path) -> dict[str, str]:
    root = lean / "EndpointScan"
    return {path.relative_to(root).as_posix(): digest(path) for path in module_sources(lean)}


def prepare(lean: Path, library: Path) -> None:
    """Set up the generated EndpointScan modules without inheriting build outputs."""
    offline()
    home = library.resolve()
    seed = home / "examples/fee-split/lean"
    manifest = json.loads((seed / "lake-manifest.json").read_bytes())
    bridge = home / "aeneas-bridge"
    required = [p["name"] for p in manifest["packages"] if p["type"] == "git"]
    cache = next((base / ".lake/packages" for base in (seed, bridge)
                  if all((base / ".lake/packages" / pkg).is_dir() for pkg in required)), None)
    require(cache, f"Missing pinned dependencies. Prime {seed} with lake exe cache get")
    files = ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "EndpointScan.lean", ".lake")
    require(not any((lean / file).exists() or (lean / file).is_symlink() for file in files),
            "Use a fresh Lean project for automatic source proofs")
    manifest["name"] = "EndpointScanAudit"
    for package in manifest["packages"]:
        if package["type"] == "path":
            package["dir"] = os.path.relpath(seed / package["dir"], lean)
    (lean / ".lake").mkdir()
    (lean / ".lake/packages").symlink_to(cache.resolve(), target_is_directory=True)
    (lean / "lakefile.toml").write_text(
        'name = "EndpointScanAudit"\ndefaultTargets = ["EndpointScan"]\n'
        '[[require]]\nname = "soroban_lean_aeneas"\n'
        f'path = {json.dumps(os.path.relpath(bridge, lean), ensure_ascii=False)}\n'
        '[[lean_lib]]\nname = "EndpointScan"\n')
    write_json(lean / "lake-manifest.json", manifest)
    shutil.copyfile(seed / "lean-toolchain", lean / "lean-toolchain")
    (lean / "EndpointScan.lean").write_text("import EndpointScan.Funs\n")


def replay(lean: Path, library: Path, out: Path, name: str, expected: dict) -> None:
    """Check a generated proof against the independently elaborated proposition."""
    require(set(expected) == {name}, "Expected exactly one theorem type for replay")
    audit = theorem_commands([name], True) + "\n#assert_module_standard_axioms"
    require((lean / PROOF_FILE).read_text().rstrip().endswith("\n" + audit),
            "Expected the generated theorem and module audit for replay")
    out.mkdir(parents=True)
    prepare(out, library)
    (out / "EndpointScan").mkdir()
    proof = digest(lean / PROOF_FILE)
    pins = module_pins(lean)
    require("Funs.lean" in pins, "missing EndpointScan.Funs source")
    shutil.copyfile(lean / PROOF_FILE, out / PROOF_FILE)
    for relative in pins:
        path = Path("EndpointScan") / relative
        (out / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(lean / path, out / path)
    run(["lake", "build", "EndpointScan"], out, out / "build.log", timeout=600)
    log = out / "proof.log"
    run(["lake", "env", "lean", PROOF_FILE], out, log, timeout=120)
    require(proof == digest(lean / PROOF_FILE) == digest(out / PROOF_FILE) and
            pins == module_pins(lean) == module_pins(out),
            "Lean sources changed during replay")
    compare_statements(log, [name], expected)
