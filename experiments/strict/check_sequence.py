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

from srbl_core import codec_replay, source_resolution, transition_report, type_compiler
from srbl_core.evidence import fingerprint
from srbl_core.execution import digest, require, run, write_json
from srbl_core.extraction import inventory


def endpoints(replace, accounting):
    if accounting:
        return ["initialize", "read", "replace"]
    return ["read", "replace"] if replace else ["initialize", "read"]


def discover(workspace, wasm, package, replace=False, accounting=False):
    functions = inventory(wasm)
    require(sorted(f["name"] for f in functions) == endpoints(replace, accounting), "different fixture ABI")
    project = dict(project=dict(contract="Cargo.toml", source="src/lib.rs", features=[], feature_flags=[]),
                   endpoints=[dict(name=f["name"], abi=f) for f in functions])
    resolved = source_resolution.resolve(dict(workspace=str(workspace), packages={package: project}))
    require(all(v["status"] == "resolved" for v in resolved.values()), "unresolved source endpoint")
    return project, {key: dict(source=source_resolution.receipt(row)) for key, row in resolved.items()}


def fixture(replace, update, helpers, accounting):
    if accounting:
        return "AccountingRegistry.rs"
    if helpers:
        return "UpdateHelpers.rs"
    if update:
        return "UpdateRegistry.rs"
    return "ReplaceRegistry.rs" if replace else "SequenceRegistry.rs"


def main(out, replace=False, update=False, helpers=False, accounting=False):
    helpers = helpers or accounting
    update = update or helpers
    replace = replace or update
    out.mkdir(parents=True, exist_ok=False)
    workspace = out / "contract"
    (workspace / "src").mkdir(parents=True)
    for src, dst in (("contract.lock", "Cargo.lock"), ("Contract.toml", "Cargo.toml"),
                     (fixture(replace, update, helpers, accounting), "src/lib.rs")):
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
    project, index = discover(workspace, wasm, package, replace, accounting)
    version = "srbl-replace-check-v1" if replace else "srbl-sequence-check-v2"
    version = "srbl-update-check-v1" if update else version
    version = "srbl-update-helpers-v1" if helpers else version
    report = dict(format="srbl-accounting-check-v1" if accounting else version, inputs=inputs, wasm=digest(wasm),
                  repository=dict(inventory=sorted(index), endpoint_index=index))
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


def check_paths(trace):
    local = [c for c in trace["calls"] if "definition" in c]
    require([c["callee"] for c in local] == ["strict_registry::state::" + name
            for name in ("load", "apply", "put", "put", "save")], "different writer helper chain")
    load, apply, put, again, save = [c["declaration"] for c in local]
    root = trace["declaration"]
    require(put == again and local[2]["statement"] != local[3]["statement"], "lost repeated call")
    sets = [c for c in trace["calls"] if c["callee"] == "soroban_sdk::map::Map::set"]
    require([c["arguments"] for c in sets] == [[0, 1], [2, 3]] and
            all(c["callers"] == [root, apply, put] for c in sets), "different mutation provenance")
    get, = [c for c in trace["calls"] if c["callee"].endswith("Persistent::get")]
    require(get["callers"] == [root, load] and trace["writes"][0]["callers"] == [root, save],
            "different storage provenance")


def verify(out, report):
    package = "strict-registry"
    accounting = report["format"] == "srbl-accounting-check-v1"
    helpers = accounting or report["format"] == "srbl-update-helpers-v1"
    update = helpers or report["format"] == "srbl-update-check-v1"
    replace = update or report["format"] == "srbl-replace-check-v1"
    require(replace or report["format"] in ("srbl-sequence-check-v1", "srbl-sequence-check-v2"), "unknown sequence receipt")
    rows = report["strict"]["endpoints"]
    require(sorted(rows) == report["repository"]["inventory"] ==
            [package + "::" + name for name in endpoints(replace, accounting)], "different endpoint inventory")
    for src, dst in (("contract.lock", "Cargo.lock"), ("Contract.toml", "Cargo.toml"),
                     (fixture(replace, update, helpers, accounting), "src/lib.rs")):
        pin = report["inputs"]["lock"] if dst == "Cargo.lock" else report["inputs"]["sources"][dst]
        require(digest(HERE / src) == digest(out / "contract" / dst) == pin, "different source fixture")
    for rel, pin in report["artifacts"].items():
        file = (out / rel).resolve()
        require(file.is_relative_to(out) and digest(file) == pin, "changed artifact " + rel)
    base = out / "correspondence/0"
    _, index = discover(out / "contract", base / "strict_registry.wasm", package, replace, accounting)
    recorded = report["repository"]["endpoint_index"]
    if report["format"] == "srbl-sequence-check-v1":
        fields = ("file", "source_sha256", "line", "end_line", "status")
        require(index.keys() == recorded.keys() and all(
            {k: entry["source"][k] for k in fields} == recorded[key]["source"]
            for key, entry in index.items()), "changed historical source span")
    else:
        require(index == recorded, "changed endpoint discovery")
    for key, row in rows.items():
        if report["format"] == "srbl-sequence-check-v1":
            continue
        flow = row["transition"]["dispatch"]
        require(flow["method"] == key.split("::")[-1] and flow["status"] == "structural"
                and flow["compiled_execution"] == flow["conversion_semantics"] == "open",
                "different dispatcher disposition")
    schema = json.loads((base / "schema.json").read_bytes())
    require(schema["wasm_sha256"] == digest(base / "strict_registry.wasm") == report["wasm"],
            "different Wasm subject")
    codecs = json.loads((base / "codecs/report.json").read_bytes())
    require(codecs["schema_sha256"] == fingerprint(schema) and codecs["status"] == "replayed",
            "different codec subject")
    def check(src, pin):
        require(digest(ROOT / src) == pin, "changed Lean dependency")
    transition_report.inspect(out, report, package, out / "correspondence/0", check)
    if replace:
        writer = rows["strict-registry::replace"]["transition"]
        reader = rows["strict-registry::read"]["transition"]
        require(writer["status"] == reader["status"] == "checked_under_model" and
                writer["correspondence"] == reader["correspondence"] == "open", "incorrect builder scope")
        init = ["strict_registry::Registry::initialize"] if accounting else []
        require(reader["chains"] == init + ["strict_registry::Registry::replace"], "missing map writer")
        chain = "RecordProof.Ledger.Chain" + str(len(init)) + "."
        trace = json.loads((base / "transitions" / writer["directory"] / "trace.json").read_bytes())
        if helpers:
            check_paths(trace)
        write, = trace["writes"]
        require(write["key"] == ["strict_registry::DataKey", "Accounts"] and
                write["durability"] == "persistent" and write["value"] == [
                    ["map", "soroban_sdk::address::Address", "strict_registry::Position"], [[0, 1], [2, 3]]],
                "different map assignment order")
        expected = ["populated", "failed_save", "abi_commit", "abi_post", "abi_build_failure",
                    "abi_save_failure", "abi_export", "abi_export_full", "sum_balance", "sum_rewards", "sum_updated_at",
                    *[f"reject_input_{i}" for i in range(4)]]
        if accounting:
            initializer = rows["strict-registry::initialize"]["transition"]
            require(initializer["status"] == "checked_under_model" and initializer["writes"] == 2
                    and initializer["correspondence"] == "open" and writer["chains"] == init,
                    "missing initializer evidence")
            slot_trace = json.loads((base / "transitions" / initializer["directory"] / "trace.json").read_bytes())
            book, supply = slot_trace["writes"]
            require(book["key"] == write["key"] and book["value"] == [write["value"][0], "empty"]
                    and supply["key"] == ["strict_registry::DataKey", "TotalSupply"]
                    and supply["value"] == ["i128", 0]
                    and book["durability"] == supply["durability"] == "persistent",
                    "different initial map or supply cell")
            expected.extend("Initializer0." + law for law in (
                "cell1_initial", "cell1_frame", "reconcile_TotalSupply_balance",
                "reconcile_TotalSupply_rewards", "reconcile_TotalSupply_updated_at"))
        if update:
            require({"RecordProof.Ledger.WriterHistory.step_sound", "RecordProof.Ledger.WriterHistory.history_sound"}
                    <= reader["statements"].keys(), "missing adaptive history proofs")
            require(trace["loaded"] == write["key"], "different map source")
            expected.extend(["missing_map", "load_failure", "untouched", "raw_post"])
            require({chain + "raw_post", chain + "after_raw_write"}
                    <= reader["statements"].keys(), "missing raw readback")
        else:
            require("loaded" not in trace, "unexpected initial map")
        require(set(writer["statements"]) == {"RecordProof.Ledger." + n for n in expected}
                and chain + "after_guest_write" in reader["statements"]
                and chain + "return_populated" in reader["statements"],
                "missing map readback")
        print("Two ordered map assignments and chained guest return checked under the model.")
        return
    trace = json.loads((base / "transitions/0/trace.json").read_bytes())
    empty = [["map", "soroban_sdk::address::Address", "strict_registry::Position"], "empty"]
    require([(w["durability"], w["key"][1], w["value"]) for w in trace["writes"]] == [
        ("persistent", "TotalSupply", ["i128", 42]), ("persistent", "Accounts", empty),
        ("persistent", "Accounts", empty), ("temporary", "Accounts", ["i128", 7]),
        ("persistent", "TotalSupply", ["i128", 0])], "different ordered effects")

    init = rows[package + "::initialize"]["transition"]
    read = rows[package + "::read"]["transition"]
    require(init["status"] == read["status"] == "checked_under_model", "transition replay incomplete")
    require(init["writes"] == 5 and read["chains"] == ["strict_registry::Registry::initialize"],
            "missing writes or chain")
    for row, expected in ((init, ["final_values", "rollback"]),
                          (read, ["read_failure", "read_absent", "read_present", "read_after_set",
                                  "read_missing_key", "read_selected", "read_invalid",
                                  "abi_return", "abi_after_set", "abi_invalid",
                                  "abi_readback", "read_after_edits", "abi_repeated_key",
                                  "Chain0.after_commit", "Chain0.after_failure", "Chain0.return_commit", "Chain0.return_failure"])):
        require(set(row["statements"]) == {"RecordProof.Ledger." + n for n in expected},
                "unexpected theorem inventory")
    proof = (base / "transitions/0/proof/initial/CodecProof.lean").read_text()
    claim = proof.split("theorem final_values", 1)[1].split(":= by", 1)[0]
    for i in range(5):
        require((f"(cell{i} ctx).read t = .ok (some value{i})" in claim) == (i in (2, 3, 4)),
                "wrong final storage slot")
    print("Five writes and nineteen model statements checked. Production correspondence remains open.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--inspect", action="store_true", help="check the saved evidence without rebuilding")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--accounting", action="store_true", help="compare sums to initialized i128 storage")
    mode.add_argument("--helpers", action="store_true", help="update through nested mutable helpers")
    mode.add_argument("--update", action="store_true", help="load and update a persistent map")
    mode.add_argument("--replace", action="store_true", help="build the populated map fixture")
    args = parser.parse_args()
    folder = args.out.resolve()
    if args.inspect:
        verify(folder, json.loads((folder / "report.json").read_bytes()))
    else:
        main(folder, args.replace, args.update, args.helpers, args.accounting)
