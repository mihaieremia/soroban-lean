"""Finite witness checks against compiled Soroban contracts, outside proof scoring."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
sys.path.insert(0, str(HERE.parents[2] / "cli"))
from benchmarks.qualification import prepare
from srbl_core.formula import expression


def observations(project):
    """Check one valid-domain arithmetic sample for each independently stated rule."""
    module, = project["packages"]
    client = module.replace("-", "_")
    lines = ["#[test]", f"fn {client}_checks() {{", "let env = Env::default();",
             f"let id = {client}::Client::new(&env, &env.register({client}::WASM, ()));"]
    for case in project["cases"]:
        rule = case["rule"]
        x, y = case["sample"]
        text = rule.get("formula", rule["operation"] + "(x,y)")
        expected = expression(re.findall("[a-z]+|[0-9]+", text)).evaluate(x, y)
        op = "eq" if case["expected"] == "Proven" else "ne"
        lines.append(f'assert_{op}!(id.{case["endpoint"]}(&{x}, &{y}), {expected}, "{case["id"]}");')
    return "\n".join(lines + ["}"])


def observe(out):
    data = prepare.prepare(out / "inputs")
    # Keep compiled artifacts and expected observations out of the solver workspaces.
    harness = out / "observations"
    (harness / "src").mkdir(parents=True)
    (harness / "src/lib.rs").touch()
    (harness / "tests").mkdir()
    wasm = harness / "wasm"
    wasm.mkdir()
    shutil.copyfile(prepare.CARGO, harness / "Cargo.toml")
    shutil.copyfile(prepare.LOCK, harness / "Cargo.lock")
    env = dict(os.environ, CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file")
    env.setdefault("CARGO_TARGET_DIR", str(out / "target"))
    env.setdefault("CARGO_BUILD_JOBS", "2")
    env.setdefault("CARGO_PROFILE_TEST_DEBUG", "0")
    checks = [(HERE / "platform.rs").read_text()]
    binaries = {}
    for item in data["projects"]:
        directory = out / "inputs" / item["id"] / "contract"
        subprocess.run(["stellar", "contract", "build", "--locked", "--optimize=false", "--out-dir", wasm],
                       cwd=directory, env=env, check=True, timeout=900)
        for package in item["packages"]:
            mod = package.replace("-", "_")
            binary = wasm / f"{mod}.wasm"
            pin = binaries[package] = prepare.digest(binary)
            checks.append(f'mod {mod} {{ soroban_sdk::contractimport!(file = "wasm/{binary.name}", '
                          f'sha256 = "{pin}"); }}')
        if item["scope"] == "matched":
            checks.append(observations(item))
    (harness / "tests/observations.rs").write_text("\n".join(checks) + "\n")
    subprocess.run(["cargo", "test", "--offline", "--locked", "--test", "observations"],
                   cwd=harness, env=env, check=True, timeout=1200)
    prepare.write_json(out / "observed.json", {
        "scope": "finite Wasm examples only",
        "manifest_sha256": prepare.digest(HERE / "manifest.json"),
        "platform_checks_sha256": prepare.digest(HERE / "platform.rs"),
        "observation_source_sha256": prepare.digest(harness / "tests/observations.rs"),
        "wasm": binaries,
    })


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    dest = parser.parse_args().out.resolve()
    dest.mkdir(parents=True)
    observe(dest)
