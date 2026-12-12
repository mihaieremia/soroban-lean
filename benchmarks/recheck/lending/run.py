"""Run a separate one-step trial against a clean local mirror of public rs-lending-xlm."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PILOT = ROOT / "cli/pilots/net-settlement.json"
REV = "2ac534afd2d852579aaf209ed58c79ec1683f6c6"


def one_step(out):
    spec = json.loads(PILOT.read_text())
    spec["regressions"] = {"one_step": {
        "package": "test-harness", "target": "strategy",
        "case": "happy::test_same_token_net_settle_reduces_both_position_sides"}}
    spec["properties"] = {"pool_settlement": {
        "statement": "A successful modeled pool net settlement reduces both scaled positions for a positive "
                     "settled amount and reduces market totals by the corresponding position deltas.",
        "endpoints": ["pool.net_settle"],
        "proofs": [{"module": "PoolAeneas.Proofs.Legs2", "theorem": "PoolAeneas.Proofs.net_settle_apply_spec"}],
        "regressions": ["one_step"]}}
    spec["assumptions"] = [
        "Assume a synced market, PoolInv, asset decimals at most 18, representable scaling and successful apply.",
        "The generated code uses SDK stand-ins and postprocessing. Extraction fidelity remains assumed.",
        "One native-controller regression uses the pool and NFT Wasm. Controller Wasm is built separately.",
        "Success leaves the original two-settlement pilot, composed source and deployment correspondence open."]
    spec["statement_lock"] = "one-step.lock.json"
    spec["extraction"]["roots"].pop("controller.repay_debt_with_collateral")
    driver = spec["extraction"]["driver"]
    shutil.copyfile(PILOT.parent / driver, out / driver)
    shutil.copyfile(HERE / spec["statement_lock"], out / spec["statement_lock"])
    path = out / "one-step.json"
    path.write_text(json.dumps(spec, indent=2) + "\n")
    return path


def checkout(repo, dest, revision):
    subprocess.run(["git", "init", "-q", dest], check=True)
    subprocess.run(["git", "fetch", "-q", "--depth=1", "--no-tags", repo, revision], cwd=dest, check=True)
    subprocess.run(["git", "checkout", "-q", "--detach", revision], cwd=dest, check=True)


def prepare(mirror, out):
    source = out / "source"
    checkout(mirror, source, REV)
    lean = source / "verification/aeneas/lean"
    cache = ROOT / "examples/fee-split/lean/.lake/packages"
    for package in json.loads((lean / "lake-manifest.json").read_text())["packages"]:
        if package["type"] != "git":
            continue
        name = package["name"]
        dest = lean / ".lake/packages" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        if name == "soroban_lean_aeneas":
            checkout(ROOT, dest, package["rev"])
            subprocess.run(["git", "remote", "add", "origin", package["url"]], cwd=dest, check=True)
        else:
            dest.symlink_to((cache / name).resolve(strict=True))
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=dest, text=True).strip()
        if rev != package["rev"]:
            raise ValueError(f"wrong cached dependency: {name}")
    subprocess.run(["lake", "build", "SorobanLean.ProofAudit"], cwd=lean, check=True)
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mirror", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True)
    os.environ.update(CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    source = prepare(args.mirror.resolve(), out)
    subprocess.run([os.environ["SRBL_BIN"], "suite", "--workspace", source, "--manifest", one_step(out),
                    "--out", out / "suite", "--json"], check=True)


if __name__ == "__main__":
    main()
