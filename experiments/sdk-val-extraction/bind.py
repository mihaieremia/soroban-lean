"""Recheck extracted native dictionaries against generated ABI codec definitions."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

import check
from check import ROOT, HERE, BRIDGE, digest, require, sha

sys.path.insert(0, str(ROOT / "cli"))
from srbl_core.codec_generator import plan
from srbl_core.lean import theorem_commands


def selection(ty):
    """Fixed Lean expressions. No names or terms are taken from input text."""
    models = {"u32": "(fun x => UInt32.ofBitVec x.bv)", "i32": "(fun x => Int32.ofBitVec x.bv)",
              "bool": "id", "()": "id"}
    if isinstance(ty, str) and ty in models:
        key = "unit" if ty == "()" else ty
        return key, f"encode_{key} api env", f"decode_{key} api env", models[ty]
    if isinstance(ty, dict) and ty.get("kind") == "Option":
        arg, = ty["args"]
        if arg == "u32":
            return "option_u32_composed", "encode_option api env", "decode_option api env", \
                f"(Option.map {models[arg]})"
        if arg in ("bool", "i32"):
            tag = "Bool" if arg == "bool" else "I32"
            put = f"Val.Insts.Soroban_env_commonConvertTryFromValE{tag}ConversionErrorClause0_Clause0_Error"
            return (f"option_{arg}", f"optionInto api env ({put} api)",
                    f"optionFrom api env (decoder api (decode_{arg} api))", f"(Option.map {models[arg]})")
    return None


def render(schema, address=False):
    require(schema.get("version") == 1 and isinstance(schema.get("functions"), list)
            and schema["functions"], "expected a nonempty compiler schema")
    generated = plan(schema)
    require(not generated["diagnostics"], "unresolved codec schema: " + str(generated["diagnostics"]))
    slots, reused, proofs = {}, {}, {}
    for fn in schema["functions"]:
        for side, types in (("input", [p["type"] for p in fn["inputs"]]), ("output", fn["outputs"] or ["()"])):
            for i, ty in enumerate(types):
                pos = f'{fn["name"]}::{side}:{i}'
                codec = generated["abi_codecs"][pos]
                row = slots[pos] = dict(type=ty, codec=codec, status="open")
                if address:
                    if ty != "Address":
                        row["reason"] = "outside the guest Address refinement"
                        continue
                    name = "ABIRefinement.address"
                    require(not reused or codec in reused, "different generated address codecs")
                    reused[codec] = name
                    proofs[name] = (f"theorem {name} : AddressProof.Refines {codec} :=\n"
                                    "  AddressProof.sdk_address\n")
                    row.update(status="candidate", theorem=name, dependency="AddressProof.sdk_address")
                    continue
                candidate = selection(ty)
                if candidate is None:
                    row["reason"] = "no extracted native dictionary refinement"
                    continue
                key, enc, dec, model = candidate
                if codec not in reused:
                    name = f"ABIRefinement.binding_{len(reused)}"
                    reused[codec] = (name, key)
                    proofs[name] = (f"theorem {name} {{E Err : Type}} "
                        "(api : soroban_env_common.env.Env E Err) (env : E) :\n"
                        f"    Refines ({enc}) ({dec}) {codec} {model} :=\n  SDKVal.sdk_{key} api env\n")
                name, original = reused[codec]
                require(original == key, "inconsistent codec reuse")
                row.update(status="candidate", theorem=name, dependency=f"SDKVal.sdk_{key}")
    require(slots.keys() == generated["abi_codecs"].keys(), "different ABI inventory")
    # Elaborate the extracted module first to preserve its locked local binder identities.
    header = (["import AddressProof", "import CodecProof"] if address else
              ["import Proof", "import CodecProof", "open SDKVal val_proofs val_proofs.soroban_env_common.val"])
    source = "\n".join([*header,
                       *proofs.values(), theorem_commands(proofs, True), "#assert_module_standard_axioms", ""])
    return source, slots, generated


def specialize(schema, stage, receipt, address=False):
    source, slots, generated = render(schema, address)
    proof = stage / "Bindings.lean"
    proof.write_text(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), str(ROOT / ".lake/build/lib/lean")]),
               GIT_ALLOW_PROTOCOL="file", CARGO_NET_OFFLINE="true", MATHLIB_NO_CACHE_ON_UPDATE="1")
    modules = [line.split()[1] for line in generated["source"].splitlines() if line.startswith("import ")]
    with (stage / "dependencies.log").open("w") as log:
        subprocess.run(["lake", "build", *modules], cwd=ROOT, env=env, stdout=log,
                       stderr=subprocess.STDOUT, check=True, timeout=600)
    locked = receipt["pins"]["statements"]
    original = HERE.parent / "sdk-address-extraction/AddressProof.lean" if address else HERE / "Proof.lean"
    sdk = stage / original.name
    sdk.write_bytes(original.read_bytes())
    require(digest(sdk) == receipt["pins"]["sources"][str(original.relative_to(ROOT))],
            "changed extracted SDK proof")
    audit = stage / "sdk-module.log"
    with audit.open("w") as stream:
        subprocess.run(["lake", "env", "lean", "--root=" + str(stage), "-o", sdk.with_suffix(".olean"), sdk],
                       cwd=BRIDGE, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True, timeout=600)
    require(check.statements(audit.read_text()) == locked, "changed SDK theorem inventory")
    codec = stage / "CodecProof.lean"
    codec.write_text(generated["source"])
    model_log = stage / "codec-module.log"
    with model_log.open("w") as stream:
        subprocess.run(["lake", "env", "lean", "--root=" + str(stage), "-o", codec.with_suffix(".olean"), codec],
                       cwd=BRIDGE, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True, timeout=600)
    model = check.statements(model_log.read_text())
    require(model.keys() == set(generated["theorems"]), "changed codec inventory")
    log = stage / "bindings.log"
    with log.open("w") as stream:
        subprocess.run(["lake", "env", "lean", "--root=" + str(stage), proof],
                       cwd=BRIDGE, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True, timeout=600)
    actual = check.statements(log.read_text())
    names = {row["theorem"] for row in slots.values() if "theorem" in row}
    require(actual.keys() == names, "changed theorem inventory")
    for row in slots.values():
        if "theorem" in row:
            row.update(status="conditional", statement_sha256=actual[row["theorem"]],
                       dependency_sha256=locked[row["dependency"]])
    require(proof.read_text() == source, "generated source changed")
    return dict(slots=slots, statements=actual, source_sha256=digest(proof),
                codec_statements=model, codec_source_sha256=digest(codec),
                imports={m: digest(ROOT / (m.replace(".", "/") + ".lean")) for m in modules},
                assumptions=receipt["assumptions"] + generated["assumptions"] + [
                    "The caller supplies the ABI schema. Its source and Wasm identities are not established here.",
                    f"Dictionaries specialize the {receipt['target']} SDK 30 extraction to the generated ABI codecs.",
                    "An ABI slot does not identify a conversion call site inside an extracted contract."])


def replay(path, out, cache, address=False):
    out.mkdir(parents=True, exist_ok=False)
    raw = path.read_bytes()
    schema = json.loads(raw)
    render(schema, address)
    if address:
        sys.path.insert(0, str(HERE.parent / "sdk-address-extraction"))
        import address_check
    results = []
    for label in ("initial", "replay"):
        stage = out / label
        target = cache or out / "target"
        receipt = address_check.check(stage, target) if address else check.check(stage, target, True)
        result = specialize(schema, stage, receipt, address)
        result["target"] = receipt["target"]
        result["sdk_report_sha256"] = digest(stage / "report.json")
        results.append(result)
    require(results[0] == results[1] and raw == path.read_bytes(), "changed replay or schema")
    report = dict(format="srbl-sdk-abi-refinement-v1", schema_sha256=sha(raw), replay="passed",
                  status="conditional" if any("theorem" in r for r in results[0]["slots"].values()) else "open",
                  source_correspondence="open", compiled_wasm="open", production_host="open", **results[0])
    (out / "bindings.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--address", action="store_true", help="use wasm32v1-none Address proofs")
    parser.add_argument("--schema", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cargo-target", type=Path)
    args = parser.parse_args()
    print(replay(args.schema.resolve(), args.out.resolve(),
                 args.cargo_target.resolve() if args.cargo_target else None, args.address)["status"])
