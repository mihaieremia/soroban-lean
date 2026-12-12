"""Rebuild two consumer workspaces from Rust sources, then check a second revision."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]


def exercise(name, directory):
    started = time.monotonic()
    fixture = ROOT / "examples" / name
    pure = name == "fee-split"
    config = json.loads((fixture / ("exact-fee.json" if pure else "srbl.json")).read_text())
    project = directory / name
    module = config["module"]

    def run(*cmd):
        return subprocess.check_output(cmd, cwd=project, text=True)

    def cli(*args):
        try:
            return json.loads(run(os.environ.get("SRBL_BIN", "srbl"), *args, "--json"))
        except subprocess.CalledProcessError as error:
            raise RuntimeError(error.stdout) from error

    def commit(message):
        run("git", "add", ".")
        run("git", "-c", "user.name=Consumer test", "-c", "user.email=fixture@example.invalid",
            "commit", "-qm", message)

    for path in ["contract/Cargo.toml", "contract/src/lib.rs", "contract/tests/wasm_endpoint.rs"]:
        (project / path).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(fixture / path, project / path)
    run("git", "init", "-q")
    (project / ".gitignore").write_text("target/\n.lake/\n.srbl/\ntest_snapshots/\n")
    run("cargo", "generate-lockfile", "--manifest-path", "contract/Cargo.toml")
    cli("init", "--soroban-lean", ROOT, "--contract", "contract/Cargo.toml", "--module", module)
    manifest = project / "srbl.json"
    # The reviewed fixtures supply project decisions, never previously generated definitions.
    spec = json.loads(manifest.read_text())
    spec.update(properties=config["properties"], assumptions=config["assumptions"])
    audit = (fixture / "aeneas/Cargo.toml").read_text()
    (project / "aeneas/Cargo.toml").write_text(audit.replace("../../../aeneas-bridge", str(ROOT / "aeneas-bridge")))
    manifest.write_text(json.dumps(spec, indent=2))
    scan = cli("scan", "--workspace", "contract", "--out", ".srbl/scan")
    extract = cli("extract", "--out", ".srbl/extracted")
    plan = cli("plan", "--scan", scan["report"], "--rust-inventory", extract["rust_inventory"],
               "--module", module, "--out", ".srbl/plan",
               *(["--requirements", fixture / "additional/requirements.json"] if pure else []))
    lean = project / "lean"
    (lean / module).mkdir()
    for file in ("Types.lean", "Funs.lean"):
        shutil.copyfile(Path(extract["directory"]) / file, lean / module / file)
    for binding in (fixture / "lean" / module).glob("*External.lean"):
        shutil.copyfile(binding, lean / module / binding.name)
    (lean / ".lake").mkdir(exist_ok=True)
    (lean / ".lake/packages").symlink_to((ROOT / "aeneas-bridge/.lake/packages").resolve(strict=True))
    proof = (fixture / config["proof"]).read_text()
    if pure:
        template = proof.replace("\n  omega\n", "\n  srbl_hole\n", 1)
        (project / ".srbl/template.lean").write_text(template)
        (project / ".srbl/tactic.json").write_text('["omega"]')
        signatures = ".srbl/plan/Signatures.lean.in"
        trial = cli("prove", "--template", ".srbl/template.lean", "--candidate", ".srbl/tactic.json",
                    "--property", "exact-fee", "--signatures", signatures, "--out", ".srbl/trial")
        proof = Path(trial["candidate"]).read_text()
    (project / spec["proof"]).write_text(proof)
    candidate = cli("statements", "--out", ".srbl/types", *(["--signatures", signatures] if pure else []))
    approved = fixture / config["statement_lock"]
    if json.loads(Path(candidate["lock"]).read_text()) != json.loads(approved.read_text()):
        raise RuntimeError("The original reviewed types changed")
    spec["statement_lock"] = "theorems.lock.json"
    shutil.copyfile(approved, project / spec["statement_lock"])
    manifest.write_text(json.dumps(spec, indent=2))
    commit("Onboard contract properties")
    timings = {}
    for revision in ["first", "second"]:
        if revision == "second":
            # Extend the native regression without moving extracted entry points.
            source = project / "contract/src/lib.rs"
            line = ("        assert_eq!(client.split(&5, &5), (0, 5));" if pure else
                    "        client.set_limit(&0);\n        assert_eq!(client.get_limit(), Some(0));")
            marker = "        let client = " if pure else "        assert_eq!(client.get_limit(), None);"
            body = source.read_text()
            end = body.index("\n", body.index(marker))
            source.write_text(body[:end] + "\n" + line + body[end:])
            commit("Exercise an additional boundary case")
        result = cli("verify", "--require-coverage", "--out", ".srbl/" + revision)
        report = json.loads(Path(result["report"]).read_text())
        if report["source"]["dirty"] or result["status"] != "passed":
            raise RuntimeError(f"unverified or dirty {name} revision")
        timings[revision] = round(time.monotonic() - started, 2)
        started = time.monotonic()
    return {"seconds": timings, "planned": plan["drafts"], "checked": len(spec["properties"])}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--example", choices=("fee-split", "storage-contract"))
    args = parser.parse_args()
    args.out.mkdir(parents=True)
    os.environ["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    for example in ([args.example] if args.example else ["fee-split", "storage-contract"]):
        print(example, exercise(example, args.out.resolve()), flush=True)
