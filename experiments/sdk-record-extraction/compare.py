"""Cross-check a replayed registry experiment and strict CLI subject. No proof promotion."""
import argparse
import json
from pathlib import Path

from replay import ENDPOINT, extract_initializer, HERE, FIXTURE, ROOT, digest, hashes, mir_digest, require, sources, statements
from srbl_core.correspondence import inspect
from srbl_core.evidence import fingerprint


def load(path):
    return json.loads(path.read_bytes())


def compare(run, experiment):
    report = load(run / "hybrid.json")
    checked = inspect(run, report)
    require(not checked["changed"], "changed strict evidence")
    row = report["strict"]["packages"]["strict-registry"]
    require(row["directory"] == "0" and row["sdk"] == ["30.0.0"], "different package")
    base = run / "correspondence/0"
    schema = load(base / "schema.json")
    require(schema == load(HERE / "schema.json") and fingerprint(schema) == row["schema"],
            "different ABI subject")
    require(schema["sources"] == {"src/lib.rs": digest(FIXTURE / "Fixture.rs")} and
            schema["expanded_sha256"] == digest(base / "macro/expanded.rs") and
            schema["wasm_sha256"] == row["wasm"], "different source, expansion or Wasm")
    evidence = load(experiment / "report.json")
    pins = load(HERE / "pins.json")
    require(evidence["pins"] == pins and sources() == pins["sources"], "different extraction revision")
    require(evidence["status"] == "conditional" and evidence["replay"] == "passed" and
            all(evidence[k] == "conditional" for k in ("ledger_projection", "initialize_dispatch", "read_dispatch", "storage_dispatch")) and
            all(evidence[k] == "open" for k in ("endpoint_correspondence", "compiled_wasm",
                                               "production_import_equivalence", "sdk_correspondence")),
            "invalid extraction level")
    require(row["registry_status"] == "indexed" and row["codec_status"] == "replayed" and
            row["registry"].keys() == row["statements"].keys() and
            row["statements"] == pins["codec_statements"], "different registry statements")
    model = load(base / "codecs/report.json")
    require(model["proof"] == pins["codec"] and model["dependencies"] == pins["dependencies"],
            "different model dependencies")
    require(all(digest(ROOT / path) == pin for path, pin in pins["state_dependencies"].items()),
            "changed ledger dependencies")
    controls = {
        "wrong-supply": ("WrongSupply", ["initialize_writes"]),
        "wrong-durability": ("WrongDurability", ["load_absent", "load_present"]),
        "wrong-option": ("WrongOption", ["publish_some"]),
        "wrong-order": ("WrongOrder", ["encode_fields", "encode_map_failure"]),
        "wrong-key": ("WrongKey", ["read_present", "read_missing", "read_storage_failure"]),
    }
    require(controls.keys() == evidence["controls"].keys(), "missing or unexpected control")
    for stage in ("initial", "replay"):
        work = experiment / stage
        require(mir_digest(load(work / "contract.llbc")) == pins["mir"] and
                mir_digest(load(work / "checked.llbc")) == pins["lowered"] and
                hashes(work / "Checked") == pins["lean"], "different translation")
        require(digest(work / "contract/src/lib.rs") == schema["sources"]["src/lib.rs"] and
                digest(work / "CodecProof.lean") == pins["codec"] and
                digest(work / "Proof.lean") == digest(HERE / "Proof.lean"), "changed source")
        require(statements((work / "codec.log").read_text()) == row["statements"] and
                statements((work / "proof.log").read_text()) == pins["statements"], "different proof inventory")
        require(digest(work / "callbacks.json") == evidence["callbacks"], "different callback inventory")
        state = work / "StateProof.lean"
        require(digest(state) == digest(HERE / state.name) and
                statements((work / "state.log").read_text()) == pins["state_statements"],
                "different ledger proof")
        wrong = work / "WrongLedger.lean"
        generated = work / "GeneratedLedger.lean"
        trace = work / "transition.json"
        projection = extract_initializer(load(work / "contract.llbc"), ENDPOINT)
        require(generated.read_text() == projection.pop("source") and digest(generated) == pins["generated_ledger"]
                and digest(trace) == pins["transition"] and load(trace) == json.loads(json.dumps(projection))
                and evidence["transition"] == dict(status="projection", endpoint=ENDPOINT, writes=2,
                                                   trace=digest(trace), generated=digest(generated)),
                "changed storage projection")
        old = "def value1 : BitVec 128 := 0"
        changed_ledger = work / "ChangedLedger.lean"
        require(generated.read_text().count(old) == 1 and
                changed_ledger.read_text() == generated.read_text().replace(old, old[:-1] + "1") and
                wrong.read_text() == state.read_text().replace("import GeneratedLedger", "import ChangedLedger") and
                evidence["ledger_control"] == dict(status="rejected", changed=digest(changed_ledger),
                                                   rejected=["Ledger.initialize_refines"]) and
                "RecordProof.Ledger.initialize_refines uses [sorryAx]" in (work / "wrong-ledger.log").read_text(),
                "changed ledger control")
        for label, (module, laws) in controls.items():
            changed = work / "Checked" / (module + ".lean")
            proof = (work / "Proof.lean").read_text().replace("import Checked.Bound", "import Checked." + module)
            log = (work / (label + ".log")).read_text()
            require(evidence["controls"][label] == dict(status="rejected", changed=digest(changed), rejected=laws)
                    and (work / (module + "Proof.lean")).read_text() == proof
                    and all(f"RecordProof.{law} uses [sorryAx]" in log for law in laws),
                    f"changed control {label}")
    endpoints = report["strict"]["endpoints"]
    require(set(endpoints) == {"strict-registry::read", "strict-registry::initialize"}, "different endpoints")
    endpoint = endpoints["strict-registry::read"]
    return dict(subject="strict-registry::read", strict_status=checked["status"],
                endpoints={name: dict(open=item["open"], experiment_status="conditional")
                           for name, item in endpoints.items()},
                open=endpoint["open"], schema=row["schema"], model_statements=len(row["statements"]),
                transition=evidence["transition"], ledger_projection="conditional", ledger_statements=len(pins["state_statements"]),
                experiment_statements=len(pins["statements"]), experiment_status="conditional",
                production_import_equivalence="open", endpoint_correspondence="open")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("experiment", type=Path)
    args = parser.parse_args()
    print(json.dumps(compare(args.run.resolve(), args.experiment.resolve()), sort_keys=True))
