"""Re-extract the locked host cost evaluator and check its Lean refinement."""
import argparse
import json
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "cli"))
from srbl_core.demo import new_run, offline
from srbl_core.execution import binaries, digest, doctor, require, run, write_json
from srbl_core.lean import statement_hashes
from srbl_core.source_replay import prepare

MODEL = "70c47d818a27c286180e758280590839971b0cb071f227d33f96f2e935bcc3c7"
STATEMENT = "361a7122358829d3e2e28c0bc405e3627cbcc90a362e64e65d22f13dfba97311"
TEMPLATES = {
    "TypesExternal_Template.lean": "41ebbe019cadf550020e131bd253d1be62614814202dafc3200d1e26feb3ff24",
    "FunsExternal_Template.lean": "6923dd34e534d883e26719cadedc34ddefaee6c4187f98f411209a339a9d8066",
}


def check_model(path):
    require(digest(path) == MODEL, "Unexpected host cost evaluator")


def check_translation(modules):
    require({p.name for p in modules.iterdir()} == {"Types.lean", "Funs.lean", *TEMPLATES},
            "Unexpected translation files")
    for name, pin in TEMPLATES.items():
        require(digest(modules / name) == pin, "Unexpected external declarations")
    require("def model.MeteredCostComponent.Insts.Srbl_host30ModelHostCostModel.evaluate"
            in (modules / "Funs.lean").read_text(), "Missing translated evaluator")


def check(out):
    offline()
    tools = doctor(ROOT, only={"charon", "aeneas", "lake"})
    require(all(t["ok"] for t in tools.values()), f"Check tool versions {tools}")
    project = HERE.parent / "wasm/host30"
    for src, name in [(project / "Cargo.toml", "Cargo.toml"), (project / "host.lock", "Cargo.lock"),
                      (HERE / "main.rs", "main.rs")]:
        shutil.copyfile(src, out / name)
    packages = json.loads(run(["cargo", "metadata", "--offline", "--locked", "--format-version", "1"],
                              out))["packages"]
    host, = [Path(p["manifest_path"]).parent for p in packages
             if p["name"] == "soroban-env-host" and p["version"] == "30.0.1"]
    shutil.copyfile(host / "src/budget/model.rs", out / "model.rs")
    check_model(out / "model.rs")
    sources = [out / name for name in ("Cargo.toml", "Cargo.lock", "main.rs", "model.rs")]
    sources.append(ROOT / "SorobanLean/Host/Budget.lean")
    pins = {p: digest(p) for p in sources}
    charon, aeneas = binaries()
    run([charon, "cargo", "--preset=aeneas", "--dest-file", "contract.llbc",
         "--start-from", "srbl_host30::charge", "--opaque",
         "soroban_env_host::host::error::HostError", "--", "--locked"],
        out, out / "charon.log", timeout=900)
    run([aeneas, "-abort-on-error", "-backend", "lean", "-use-lean-modules", "false",
         "-dest", "lean", "-subdir", "EndpointScan", "-split-files", "contract.llbc"],
        out, out / "aeneas.log", timeout=120)
    lean = out / "lean"
    modules = lean / "EndpointScan"
    check_translation(modules)
    for name in TEMPLATES:
        (modules / name).rename(out / name)
        replacement = name.replace("_Template", "")
        shutil.copyfile(HERE / replacement, modules / replacement)
    shutil.copyfile(HERE / "Cost.lean", lean / "Cost.lean")
    prepare(lean, ROOT)
    pins.update({p: digest(p) for p in lean.rglob("*.lean") if ".lake" not in p.parts})
    run(["lake", "build", "EndpointScan"], lean, out / "build.log", timeout=600)
    log = out / "proof.log"
    run(["lake", "env", "lean", "Cost.lean"], lean, log, timeout=120)
    theorem = statement_hashes(log, ["HostCostProof.charge_refines"])
    require(theorem == {"HostCostProof.charge_refines": STATEMENT}, "Unexpected theorem statement")
    require(all(digest(p) == pin for p, pin in pins.items()), "Inputs changed during verification")
    write_json(out / "report.json", {
        "host": "30.0.1", "scope": "MeteredCostComponent.evaluate",
        "tools": tools, "theorem_types": theorem, "templates": TEMPLATES,
        "inputs": {p.name: pin for p, pin in pins.items()},
        "external": {"HostError": "unused Unit", "u64.saturating_mul": "clipped Nat product"},
    })


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    check(new_run(parser.parse_args().out))
