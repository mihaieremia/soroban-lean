"""Re-extract the registry conversion methods, prove and replay with fixed inputs."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from bind import parameterize
from lower import expand, require

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "sdk-val-extraction"))
from check import ROOT, BRIDGE, digest, mir_digest, statements

sys.path.insert(0, str(ROOT / "cli"))
from srbl_core.codec_generator import plan
from srbl_core.storage_transition import extract_initializer

ENDPOINT = "strict_registry::Registry::initialize"

FIXTURE = HERE.parent / "strict"
SOURCES = [HERE / p for p in ("Proof.lean", "StateProof.lean", "bind.py", "lower.py", "replay.py", "schema.json")]
SOURCES += [ROOT / "cli/srbl_core/storage_transition.py"]
SOURCES += [FIXTURE / p for p in ("Contract.toml", "contract.lock", "Fixture.rs")]
SOURCES += [HERE.parent / "sdk-val-extraction/check.py", ROOT / "SorobanLean/ProofAudit.lean",
            ROOT / "lean-toolchain", BRIDGE / "lake-manifest.json"]
MODULES = ("TypesExternal", "Types", "Bound")
FILES = (*MODULES, "Funs", "TypesExternal_Template", "FunsExternal_Template")


SOURCES += [ROOT / "cli/srbl_core/codec_generator.py"]


INCLUDE = (
    "core::option::{core::ops::try_trait::Try}::branch",
    "core::option::{core::ops::try_trait::FromResidual}::from_residual",
    "soroban_env_common::convert::{soroban_env_common::convert::TryIntoVal}::try_into_val",
    "soroban_sdk::into_val_for_contract_fn",
    "soroban_sdk::try_from_val_for_contract_fn",
    "soroban_sdk::env::{soroban_sdk::env::IntoVal}::into_val",
    "soroban_sdk::env::{soroban_sdk::env::FromVal}::from_val",
    "soroban_env_common::option",
    "soroban_sdk::storage",
    "soroban_sdk::map",
    "soroban_sdk::unwrap::{soroban_sdk::unwrap::UnwrapInfallible}::unwrap_infallible",
)

ADAPTERS = {
    47: ("soroban-sdk-30.0.0/src/into_val_for_contract_fn.rs", 24, "into_val_for_contract_fn"),
    49: ("soroban-sdk-30.0.0/src/try_from_val_for_contract_fn.rs", 39, "try_from_val_for_contract_fn"),
    268: ("soroban-env-common-30.0.1/src/convert.rs", 55, "try_into_val"),
    282: ("soroban-sdk-30.0.0/src/map.rs", 330, "new"),
    284: ("soroban-sdk-30.0.0/src/storage.rs", 88, "persistent"),
    285: ("soroban-sdk-30.0.0/src/storage.rs", 352, "set"),
    286: ("soroban-sdk-30.0.0/src/storage.rs", 343, "get"),
    287: ("rustc/library/core/src/option.rs", 2875, "branch"),
    288: ("soroban-sdk-30.0.0/src/map.rs", 360, "get"),
    289: ("rustc/library/core/src/option.rs", 2889, "from_residual"),
    299: ("soroban-sdk-30.0.0/src/env.rs", 109, "into_val"),
    300: ("soroban-sdk-30.0.0/src/env.rs", 100, "from_val"),
    304: ("soroban-env-common-30.0.1/src/option.rs", 24, "try_from_val"),
    446: ("soroban-sdk-30.0.0/src/unwrap.rs", 69, "unwrap_infallible"),
    447: ("soroban-sdk-30.0.0/src/map.rs", 286, "unchecked_new"),
    448: ("soroban-sdk-30.0.0/src/storage.rs", 62, "clone"),
    450: ("soroban-sdk-30.0.0/src/storage.rs", 196, "set"),
    451: ("soroban-sdk-30.0.0/src/map.rs", 215, "try_from_val"),
    455: ("soroban-sdk-30.0.0/src/storage.rs", 178, "get"),
    456: ("soroban-sdk-30.0.0/src/map.rs", 201, "try_from_val"),
    458: ("soroban-sdk-30.0.0/src/map.rs", 371, "try_get"),
    464: ("soroban-env-common-30.0.1/src/option.rs", 9, "try_from_val"),
    505: ("soroban-sdk-30.0.0/src/map.rs", 306, "to_val"),
    506: ("soroban-sdk-30.0.0/src/storage.rs", 320, "has_internal"),
    507: ("soroban-sdk-30.0.0/src/storage.rs", 326, "get_internal"),
    509: ("soroban-sdk-30.0.0/src/map.rs", 296, "env"),
    527: ("soroban-sdk-30.0.0/src/map.rs", 184, "try_from_val"),
    528: ("soroban-sdk-30.0.0/src/map.rs", 377, "call_once"),
}


def adapters(doc):
    data = doc["translated"]
    require(data["options"]["include"] == list(INCLUDE), "different extraction scope")
    extracted = {fn["def_id"] for fn in data["fun_decls"] if fn and not fn["item_meta"]["is_local"]
                 and isinstance(fn["body"], dict)}
    require(extracted == ADAPTERS.keys(), "missing or changed adapter inventory")
    result = []
    for fid, (path, line, name) in ADAPTERS.items():
        fn = data["fun_decls"][fid]
        meta = fn["item_meta"]
        span = meta["span"]["Untagged"]["data"]
        require(fn["def_id"] == fid and not meta["is_local"] and isinstance(fn["body"], dict)
                and "Structured" in fn["body"] and meta["name"][-1]["Ident"][0] == name
                and data["files"][span["file_id"]]["name"]["Local"].endswith("/" + path)
                and span["beg"]["line"] == line, "missing or changed adapter " + name)
        result.append(dict(source=path, line=line, method=name, declaration=fid))
    return result


def sources():
    return {str(p.relative_to(ROOT)): digest(p) for p in SOURCES}


def hashes(directory):
    return {n: digest(directory / (n + ".lean")) for n in FILES}


def check(directory, cache, pins):
    require(sources() == pins["sources"], "inputs changed")
    require(all(digest(ROOT / path) == pin for path, pin in (pins["dependencies"] | pins["state_dependencies"]).items()),
            "Lean model dependencies changed")
    tools = Path(os.environ["AENEAS_HOME"]).resolve()
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_TARGET_DIR=str(cache),
               GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1", LEAN_NUM_THREADS="2",
               CARGO_BUILD_JOBS="2", LEAN_PATH=os.pathsep.join([str(directory), str(ROOT / ".lake/build/lib/lean")]))
    directory.mkdir()
    crate = directory / "contract"
    (crate / "src").mkdir(parents=True)
    shutil.copyfile(FIXTURE / "contract.lock", crate / "Cargo.lock")
    shutil.copyfile(FIXTURE / "Fixture.rs", crate / "src/lib.rs")
    manifest = (FIXTURE / "Contract.toml").read_text()
    require(manifest.count('"cdylib", ') == 1, "unexpected manifest")
    (crate / "Cargo.toml").write_text(manifest.replace('"cdylib", ', ""))

    def run(label, cmd, cwd=crate, negative=None):
        result = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=600)
        log = directory / (label + ".log")
        log.write_bytes(result.stdout)
        text = result.stdout.decode()
        if negative:
            require(result.returncode == 1 and ((label == "wrong-ledger" and "Tactic `rewrite` failed" in text)
                                             or "error: unsolved goals" in text or "Tactic `rfl` failed" in text
                                             or "error: Type mismatch" in text) and
                    all(f"RecordProof.{n} uses [sorryAx]" in text for n in negative),
                    "unexpected control result " + str(log))
        else:
            require(result.returncode == 0, "failed: " + str(log))
        return text.strip()

    for name, flag in (("charon", "version"), ("aeneas", "-version")):
        require(run(name, [tools / name, flag]) == pins[name], "tool changed")
    env["STELLAR_CLI_VERSION"] = run("stellar", ["stellar", "--version"]).split()[1]
    require(env["STELLAR_CLI_VERSION"] == pins["stellar"], "different Stellar CLI")
    raw = directory / "contract.llbc"
    run("extract", [tools / "charon", "cargo", "--preset=aeneas", "--duplicate-defaulted-methods",
                    "--no-dedup-serialized-ast", "--dest-file", raw,
                    *(arg for item in INCLUDE for arg in ("--include", item)), "--", "--locked",
                    "--target", "wasm32v1-none", "--lib"])
    doc = json.loads(raw.read_bytes())
    require(mir_digest(doc) == pins["mir"], "different original MIR")
    extracted = adapters(doc)
    projection = extract_initializer(doc, ENDPOINT)
    generated = directory / "GeneratedLedger.lean"
    generated.write_text(projection.pop("source"))
    trace_file = directory / "transition.json"
    trace_file.write_text(json.dumps(projection, sort_keys=True, indent=2) + "\n")
    require(digest(generated) == pins["generated_ledger"] and digest(trace_file) == pins["transition"],
            "changed storage projection")
    lowered, trace = expand(doc)
    require(mir_digest(lowered) == pins["lowered"], "different lowered MIR")
    (directory / "checked.llbc").write_text(json.dumps(lowered))
    run("translate", [tools / "aeneas", "-backend", "lean", "-abort-on-error", "-use-lean-modules",
                      "false", "-dest", ".", "-subdir", "Checked", "-split-files", "checked.llbc"], directory)
    checked = directory / "Checked"
    names = parameterize(checked)
    require(hashes(checked) == pins["lean"], "different translation")
    (directory / "callbacks.json").write_text(json.dumps(names, indent=2) + "\n")
    proof = directory / "Proof.lean"
    shutil.copyfile(HERE / "Proof.lean", proof)
    schema = json.loads((HERE / "schema.json").read_bytes())
    model = plan(schema)
    require(not model["diagnostics"], "schema changed")
    codec = directory / "CodecProof.lean"
    codec.write_text(model["source"])
    require(digest(codec) == pins["codec"], "different generated codec")
    modules = [line.split()[1] for line in model["source"].splitlines() if line.startswith("import ")]
    run("audit", ["lake", "build", *modules, "SorobanLean.SDK.OrderedWrites", "SorobanLean.SDK.CollectionCodecs"], ROOT)
    lean = ["lake", "env", "lean", "--root=" + str(directory)]
    model_types = statements(run("codec", [*lean, "-o", codec.with_suffix(".olean"), codec], BRIDGE))
    require(model_types == pins["codec_statements"] and set(model_types) == set(model["theorems"]),
            "codec theorem changed")
    for module in MODULES:
        path = checked / (module + ".lean")
        require(not re.search(r"\b(axiom|sorry|admit)\b", path.read_text()), "unchecked module")
        run(module, [*lean, "-o", path.with_suffix(".olean"), path], BRIDGE)
    actual = statements(run("proof", [*lean, "-o", proof.with_suffix(".olean"), proof], BRIDGE))
    require(actual == pins["statements"] and len(actual) == 48, "theorem inventory changed")
    run("generated-ledger", [*lean, "-o", generated.with_suffix(".olean"), generated], BRIDGE)
    state = directory / "StateProof.lean"
    shutil.copyfile(HERE / state.name, state)
    state_types = statements(run("state", [*lean, state], BRIDGE))
    require(state_types == pins["state_statements"] and len(state_types) == 2, "ledger claims changed")
    # Change only the promoted literal in a separate compiler tree, then
    # regenerate. Keep both the extracted Aeneas code and the claims fixed.
    changed_doc = json.loads(raw.read_bytes())
    literal = changed_doc["translated"]["fun_decls"][453]["body"]["Structured"]["body"]["statements"][2]
    number = literal["kind"]["Assign"][1]["Use"][0]["Const"]["Untagged"][0]["Integer"]["Signed"]
    require(number == ["I128", "0"], "changed literal mutation site")
    number[1] = "1"
    bad_source = extract_initializer(changed_doc, ENDPOINT)["source"]
    old = "def value1 : BitVec 128 := 0"
    require(generated.read_text().count(old) == 1 and
            bad_source == generated.read_text().replace(old, old[:-1] + "1"), "wrong mutation scope")
    bad_module = directory / "ChangedLedger.lean"
    bad_module.write_text(bad_source)
    run("changed-ledger", [*lean, "-o", bad_module.with_suffix(".olean"), bad_module], BRIDGE)
    wrong = directory / "WrongLedger.lean"
    wrong.write_text(state.read_text().replace("import GeneratedLedger", "import ChangedLedger"))
    run("wrong-ledger", [*lean, wrong], BRIDGE, negative=["Ledger.initialize_refines"])
    require(digest(generated) == pins["generated_ledger"] and digest(trace_file) == pins["transition"] and
            digest(state) == digest(HERE / state.name), "ledger proof changed during replay")
    controls = {}
    for module, label, old, new, rejected in (
            ("WrongSupply", "wrong-supply", "DataKey.TotalSupply 0#i128", "DataKey.TotalSupply 1#i128",
             ["initialize_writes"]),
            ("WrongDurability", "wrong-durability",
             "self.storage key soroban_env_common.storage_type.StorageType.Persistent",
             "self.storage key soroban_env_common.storage_type.StorageType.Temporary",
             ["load_absent", "load_present"]),
            ("WrongOption", "wrong-option", "match v with\n  | none =>\n    let v1 ← Calls.voidConstant",
             "match (none : Option T) with\n  | none =>\n    let v1 ← Calls.voidConstant", ["publish_some"]),
            ("WrongOrder", "wrong-order", "[ val1, val2, val3, val4 ]", "[ val3, val2, val1, val4 ]",
             ["encode_fields", "encode_map_failure"]),
            ("WrongKey", "wrong-key", "p DataKey.Accounts", "p DataKey.TotalSupply",
             ["read_present", "read_missing", "read_storage_failure"])):
        text = (checked / "Bound.lean").read_text()
        require(text.count(old) == 1, "changed mutation site")
        changed = checked / (module + ".lean")
        changed.write_text(text.replace(old, new))
        run(module, [*lean, "-o", changed.with_suffix(".olean"), changed], BRIDGE)
        bad = directory / (module + "Proof.lean")
        bad.write_text(proof.read_text().replace("import Checked.Bound", "import Checked." + module))
        run(label, [*lean, bad], BRIDGE, negative=rejected)
        controls[label] = dict(status="rejected", changed=digest(changed), rejected=rejected)
    require(sources() == pins["sources"] and hashes(checked) == pins["lean"] and
            digest(proof) == digest(HERE / "Proof.lean"), "inputs changed during proof")
    require(all(digest(ROOT / path) == pin for path, pin in (pins["dependencies"] | pins["state_dependencies"]).items()),
            "Lean model dependencies changed during replay")
    return dict(format="srbl-record-extraction-v1", status="conditional", target="wasm32v1-none",
                sdk="30.0.0", pins=pins, callbacks=digest(directory / "callbacks.json"),
                extracted_adapters=extracted, descriptor_expansions=trace, negative_control="rejected", controls=controls,
                extracted_methods={"Position": ["decode", "encode", "borrow"],
                                   "DataKey": ["decode", "encode", "borrow"]},
                assumptions=["Successful SDK setup and admitted guest words for the modeled ledger writes.",
                             "Per-write callback agreement with decoded storage and a supplied host error mapping.",
                             "Pinned compiler, Charon and Aeneas, rlib-only build of the fixture.",
                             "Descriptor initializers expanded locally, assuming read-only contents and no escaping references.",
                             "32 external types have distinct one-word carriers; 279 callback signatures are parameters.",
                             "FnOnce receiver parentheses and explicit DataKey error type in generated Lean."],
                transition=dict(status="projection", endpoint=ENDPOINT, writes=len(projection["writes"]),
                                trace=digest(trace_file), generated=digest(generated)),
                ledger_control=dict(status="rejected", changed=digest(bad_module), rejected=["Ledger.initialize_refines"]),
                ledger_projection="conditional", initialize_dispatch="conditional", storage_dispatch="conditional",
                read_dispatch="conditional", sdk_correspondence="open", production_import_equivalence="open",
                compiled_wasm="open",
                endpoint_correspondence="open")


def main(out, cache):
    out.mkdir(parents=True, exist_ok=False)
    pin = HERE / "pins.json"
    pins = json.loads(pin.read_bytes())
    first, second = [check(out / stage, cache or out / "cargo-cache", pins) for stage in ("initial", "replay")]
    require(first == second and json.loads(pin.read_bytes()) == pins, "evidence drift")
    (out / "report.json").write_text(json.dumps(dict(first, replay="passed"), indent=2, sort_keys=True) + "\n")
    print(f"Replayed {len(pins['statements'])} SDK claims and {len(pins['state_statements'])} ledger claims. "
          "Both are conditional. Production correspondence remains open.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cargo-target", type=Path)
    args = parser.parse_args()
    main(args.out.resolve(), args.cargo_target.resolve() if args.cargo_target else None)
