"""Materialize one shared source fixture and two matched, locked specifications."""
from argparse import ArgumentParser
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
LOCK = HERE.parents[2] / "experiments/wasm/fee.lock"


def specs(cases):
    rules, properties, roots = [], [], []
    for case in cases:
        name = case["endpoint"]
        path = f"Market::{name}"
        roots.append("crate::" + path)
        rules.append(dict(id=case["id"], entrypoints=[case["package"] + "::" + name],
                          description=case["description"], locked=True, **case.get("rule", {})))
        properties.append(dict(id=case["lusterna_id"], title=case["id"], kind={"Rule": {"fns": [path]}},
                               natspec=case["description"], locked=True))
    return {"spec.json": dict(format="srbl-spec-v1", infer=False, properties=rules),
            "lusterna.json": dict(entrypoints=roots, properties=properties, infer=False)}


def prepare(out):
    manifest = json.loads((HERE / "manifest.json").read_text())
    for name, spec in specs(manifest["cases"]).items():
        if json.loads((HERE / name).read_text()) != spec:
            raise ValueError(f"{name} disagrees with manifest.json")
    lock = LOCK.read_bytes()
    marker = b'name = "fee-split-contract"'
    if lock.count(marker) != 1:
        raise ValueError("unexpected template lock")
    out.mkdir(parents=True)
    for name in ("manifest.json", manifest["source"], "contract/Cargo.toml",
                 manifest["spec"], manifest["lusterna_spec"]):
        (out / name).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(HERE / name, out / name)
    (out / "contract/Cargo.lock").write_bytes(lock.replace(marker, b'name = "matched-contract"'))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="Fresh directory under which to create the contract")
    prepare(parser.parse_args().out)
