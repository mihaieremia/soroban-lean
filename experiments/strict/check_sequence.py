"""Fresh offline Wasm, codec and transition replay for the mixed-storage fixture."""
import argparse
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from srbl_core import codec_replay, transition_report, type_compiler
from srbl_core.evidence import fingerprint
from srbl_core.execution import digest, require, run, write_json
from srbl_core.extraction import inventory


def main(out):
    out.mkdir(parents=True, exist_ok=False)
    workspace = out / "contract"
    (workspace / "src").mkdir(parents=True)
    for src, dst in (("contract.lock", "Cargo.lock"), ("Contract.toml", "Cargo.toml"),
                     ("SequenceRegistry.rs", "src/lib.rs")):
        shutil.copyfile(HERE / src, workspace / dst)
    inputs = dict(sources={f: digest(workspace / f) for f in ("Cargo.toml", "src/lib.rs")},
                  lock=digest(workspace / "Cargo.lock"))
    base = out / "correspondence/0"
    base.mkdir(parents=True)
    package = "strict-registry"
    os.environ.update(CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    run(["stellar", "contract", "build", "--locked", "--package", package, "--optimize=false",
         "--out-dir", base], workspace, out / "build.log", env=os.environ.copy(), timeout=600)
    wasm = base / "strict_registry.wasm"
    functions = sorted(f["name"] for f in inventory(wasm))
    require(functions == ["initialize", "read"], "different fixture ABI")
    index = {}
    for method, (beg, end) in zip(functions, [(24, 32), (34, 37)], strict=True):
        index[package + "::" + method] = dict(source=dict(status="resolved", file="src/lib.rs",
            source_sha256=inputs["sources"]["src/lib.rs"], line=beg, end_line=end))
    report = dict(format="srbl-sequence-check-v1", inputs=inputs, wasm=digest(wasm),
                  repository=dict(inventory=sorted(index), endpoint_index=index))
    project = dict(project=dict(contract="Cargo.toml", features=[], feature_flags=[]))
    schema = type_compiler.extract(wasm, crate=workspace)
    write_json(base / "schema.json", schema)
    with codec_replay.session():
        codecs = codec_replay.replay_wasm(wasm, ROOT, base / "codecs", crate=workspace)
        require(codecs["status"] == "replayed", "codec replay incomplete")
        rows = transition_report.attach(report, out, ROOT, workspace, package, project,
                                        dict(directory="0", codec_status=codecs["status"]))
    report["strict"] = dict(endpoints={k: dict(transition=v) for k, v in rows.items()})
    report["artifacts"] = {str(p.relative_to(out)): digest(p) for p in base.rglob("*") if p.is_file()}
    write_json(out / "report.json", report)
    verify(out, report)


def verify(out, report):
    package = "strict-registry"
    require(report["format"] == "srbl-sequence-check-v1", "unknown sequence receipt")
    rows = report["strict"]["endpoints"]
    require(sorted(rows) == report["repository"]["inventory"] ==
            ["strict-registry::initialize", "strict-registry::read"], "different endpoint inventory")
    for src, dst in (("contract.lock", "Cargo.lock"), ("Contract.toml", "Cargo.toml"),
                     ("SequenceRegistry.rs", "src/lib.rs")):
        pin = report["inputs"]["lock"] if dst == "Cargo.lock" else report["inputs"]["sources"][dst]
        require(digest(HERE / src) == digest(out / "contract" / dst) == pin, "different source fixture")
    for rel, pin in report["artifacts"].items():
        file = (out / rel).resolve()
        require(file.is_relative_to(out) and digest(file) == pin, "changed artifact " + rel)
    base = out / "correspondence/0"
    schema = json.loads((base / "schema.json").read_bytes())
    require(schema["wasm_sha256"] == digest(base / "strict_registry.wasm") == report["wasm"],
            "different Wasm subject")
    codecs = json.loads((base / "codecs/report.json").read_bytes())
    require(codecs["schema_sha256"] == fingerprint(schema) and codecs["status"] == "replayed",
            "different codec subject")
    trace = json.loads((base / "transitions/0/trace.json").read_bytes())
    empty = [["map", "soroban_sdk::address::Address", "strict_registry::Position"], "empty"]
    require([(w["durability"], w["key"][1], w["value"]) for w in trace["writes"]] == [
        ("persistent", "TotalSupply", ["i128", 42]), ("persistent", "Accounts", empty),
        ("persistent", "Accounts", empty), ("temporary", "Accounts", ["i128", 7]),
        ("persistent", "TotalSupply", ["i128", 0])], "different ordered effects")

    def check(src, pin):
        require(digest(ROOT / src) == pin, "changed Lean dependency")
    transition_report.inspect(out, report, package, out / "correspondence/0", check)
    init = rows[package + "::initialize"]["transition"]
    read = rows[package + "::read"]["transition"]
    require(init["status"] == read["status"] == "checked_under_model", "transition replay incomplete")
    require(init["writes"] == 5 and read["chains"] == ["strict_registry::Registry::initialize"],
            "missing writes or chain")
    for row, expected in ((init, ["final_values", "rollback"]),
                          (read, ["read_failure", "read_absent", "read_present", "read_after_set",
                                  "read_missing_key", "read_selected", "read_invalid",
                                  "Chain0.after_commit", "Chain0.after_failure"])):
        require(set(row["statements"]) == {"RecordProof.Ledger." + n for n in expected},
                "unexpected theorem inventory")
    proof = (base / "transitions/0/proof/initial/CodecProof.lean").read_text()
    claim = proof.split("theorem final_values", 1)[1].split(":= by", 1)[0]
    for i in range(5):
        require((f"(cell{i} ctx).read t = .ok (some value{i})" in claim) == (i in (2, 3, 4)),
                "wrong final storage slot")
    print("Five writes and eleven model statements checked. Production correspondence remains open.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--inspect", action="store_true", help="check the saved evidence without rebuilding")
    args = parser.parse_args()
    folder = args.out.resolve()
    if args.inspect:
        verify(folder, json.loads((folder / "report.json").read_bytes()))
    else:
        main(folder)
