"""Generate the shared ticket fixture using the SDK lock in this checkout."""
from argparse import ArgumentParser
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent


def specs(cases):
    rules = [dict(id=c["id"], entrypoints=[c["package"] + "::" + c["endpoint"]],
                  locked=True, description=c["description"], **c["rule"]) for c in cases]
    props = [dict(id=c["lusterna_id"], title=c["id"], natspec=c["description"], locked=True,
                  kind={"Rule": {"fns": ["Ticket::" + c["endpoint"]]}}) for c in cases]
    return {"spec.json": dict(format="srbl-spec-v1", infer=False, properties=rules),
            "lusterna.json": dict(entrypoints=["crate::Ticket::" + c["endpoint"] for c in cases],
                                  infer=False, properties=props)}


def prepare(out):
    manifest = json.loads((HERE / "manifest.json").read_text())
    for name, spec in specs(manifest["cases"]).items():
        if json.loads((HERE / name).read_text()) != spec:
            raise ValueError(f"{name} disagrees with manifest.json")
    lock = (HERE.parents[2] / "experiments/wasm/fee.lock").read_bytes()
    marker = b'name = "fee-split-contract"'
    if lock.count(marker) != 1:
        raise ValueError("unexpected template lock")
    out.mkdir(parents=True)
    for name in ("manifest.json", "contract/src/lib.rs", "contract/Cargo.toml", "spec.json", "lusterna.json"):
        (out / name).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(HERE / name, out / name)
    (out / "contract/Cargo.lock").write_bytes(lock.replace(marker, b'name = "ticket-contract"'))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="Fresh output directory")
    prepare(parser.parse_args().out)
