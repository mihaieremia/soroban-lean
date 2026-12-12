"""Offline demos from the installed wheel and a primed Lean checkout."""
import json
import os
from pathlib import Path
import shlex
import tempfile
from zipfile import ZipFile

from .execution import doctor, require, write_json
from .suite import run_suite
from .verify import verify

DEMOS = {
    "fee": ("exact-fee.json", "Exact capped fee and conservation for all u32 inputs",
            "Extracted arithmetic with an unused environment and separate sampled Wasm tests."),
    "storage": ("srbl.json", "Typed persistent limit, initialization and preservation",
                "Adapted source with modeled host calls and sampled Wasm tests."),
    "counters": ("suite.json", "Two counters commit or roll back together",
                 "Handwritten model and two sampled binaries."),
}


def new_run(out):
    if out:
        path = out.resolve()
        path.mkdir(parents=True)
        return path
    parent = Path.cwd() / ".srbl/runs"
    parent.mkdir(parents=True, exist_ok=True)
    return Path(tempfile.mkdtemp(prefix="run-", dir=parent))


def offline():
    os.environ.update(CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")


def prepare(name, library, out):
    home = (library or Path(os.environ.get("SRBL_HOME", "."))).resolve()
    require((home / "SorobanLean/ProofAudit.lean").is_file(),
            f"Set SRBL_HOME to a primed checkout. Run srbl demo {name} --soroban-lean /path/to/soroban-lean")
    tools = doctor(home)
    recovery = {"cargo": "rustup toolchain install 1.100.1 --target wasm32v1-none",
                "lake": "elan toolchain install leanprover/lean4:v4.36.0-rc2"}
    for tool, probe in tools.items():
        fix = recovery.get(tool, f"python3 {shlex.quote(str(home / 'cli/install_ci_tools.py'))} .srbl/tools")
        require(probe["ok"], f"{tool} missing or incompatible. Run {fix} and configure PATH and AENEAS_HOME")
    require("4.36.0-rc2" in tools["lake"]["version"] and "30.0.1" in tools["stellar"]["version"]
            and any(v in tools["cargo"]["version"] for v in ("1.100.0", "1.100.1")),
            "Use the tool versions in cli/compatibility.json and run srbl doctor --json")
    project = out / name
    with ZipFile(Path(__file__).with_name("examples.zip")) as archive:
        for path in archive.namelist():
            if path.startswith(name + "/"):
                archive.extract(path, out)
    lean = project / "lean"
    for path in [lean / "lakefile.toml", lean / "lake-manifest.json", project / "aeneas/Cargo.toml"]:
        if path.is_file():
            path.write_text(path.read_text().replace("../../..", json.dumps(str(home))[1:-1]))
    if name != "counters":
        cache = next((p / ".lake/packages" for p in (home / "examples/fee-split/lean", home / "aeneas-bridge")
                      if (p / ".lake/packages/aeneas").is_dir()), None)
        require(cache, f"Prime dependencies first. Run (cd {shlex.quote(str(home / 'examples/fee-split/lean'))} && lake exe cache get)")
        (lean / ".lake").mkdir()
        (lean / ".lake/packages").symlink_to(cache.resolve())
    return project, home


def demo(args):
    if not args.name:
        return {"format": "srbl-demos-v1", "choices": {k: v[1] for k, v in DEMOS.items()}}, 0
    offline()
    out = new_run(args.out)
    project, home = prepare(args.name, args.soroban_lean, out)
    file, title, scope = DEMOS[args.name]
    manifest = project / file
    suite = args.name == "counters"
    folder = out / "verification"
    if suite:
        summary = run_suite(manifest, project, folder)
        report = json.loads(Path(summary["report"]).read_bytes())
    else:
        report = verify(manifest, folder, True)
    passed = report["status"] in ("passed", "checks_passed")
    result = dict(format="srbl-demo-v1", status=report["status"], property=title, scope=scope,
                  review="required", assumptions=report["assumptions"], run=str(out),
                  report="verification/report.json", repeat=shlex.join(["srbl", "demo", args.name,
                  "--soroban-lean", str(home)]), diagnostics=[] if passed else [report["error"]])
    write_json(out / "demo.json", result)
    return result, 0 if passed else 2
