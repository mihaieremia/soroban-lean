"""Recheck SDK 30 dictionary specializations alongside the strict ABI model."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from .evidence import fingerprint
from .execution import digest, require
from .pipeline import read


def validate(data, schema_path, codecs, pinned, address=False):
    target = "wasm32v1-none" if address else "x86_64-unknown-linux-gnu"
    require(data.get("target", "x86_64-unknown-linux-gnu") == target, "different SDK extraction target")
    require(data["format"] == "srbl-sdk-abi-refinement-v1" and data["replay"] == "passed"
            and data["status"] in ("conditional", "open")
            and all(data[k] == "open" for k in ("source_correspondence", "compiled_wasm", "production_host")),
            "invalid SDK evidence level")
    schema = read(schema_path)
    require(data["schema_sha256"] == digest(schema_path)
            and codecs["schema_sha256"] == fingerprint(schema)
            and data["codec_statements"] == codecs["statements"]
            and data["codec_source_sha256"] == codecs["proof"], "different SDK codec model")
    types = {}
    for fn in schema["functions"]:
        for side, args in (("input", [x["type"] for x in fn["inputs"]]), ("output", fn["outputs"] or ["()"])):
            for i, ty in enumerate(args):
                types[f'{fn["name"]}::{side}:{i}'] = ty
    slots = data["slots"]
    require(slots.keys() == codecs["abi_codecs"].keys() == types.keys(), "SDK slot inventory changed")
    used = {}
    for position, row in slots.items():
        require(row["codec"] == codecs["abi_codecs"][position] and row["type"] == types[position],
                "SDK codec changed")
        if row["status"] == "open":
            require(row.get("reason") and "theorem" not in row, "missing SDK gap")
            continue
        require(row["status"] == "conditional" and row["dependency"] in pinned["statements"]
                and pinned["statements"][row["dependency"]] == row["dependency_sha256"]
                and data["statements"][row["theorem"]] == row["statement_sha256"],
                "changed SDK statement")
        key = types[position]
        if address:
            require(key == "Address" and row["dependency"] == "AddressProof.sdk_address",
                    "wrong guest SDK dictionary")
        elif isinstance(key, dict):
            require(key.get("kind") == "Option" and key.get("args") in (["bool"], ["u32"], ["i32"]),
                    "unsupported SDK option")
            key = "option_u32_composed" if key["args"] == ["u32"] else "option_" + key["args"][0]
        else:
            require(key in ("u32", "i32", "bool", "()"), "unsupported SDK primitive")
            key = "unit" if key == "()" else key
        if not address:
            require(row["dependency"] == "SDKVal.sdk_" + key, "wrong native SDK dictionary")
        identity = (row["codec"], row["dependency"])
        require(used.setdefault(row["theorem"], identity) == identity, "retargeted native theorem")
    require(used.keys() == data["statements"].keys() and bool(used) == (data["status"] == "conditional"),
            "incomplete SDK theorem inventory")


def replay(library, directory, sdk, codecs, address=False):
    require(sdk == ["30.0.0"], "SDK dictionary proofs require a single SDK 30.0.0 dependency")
    require(codecs.get("status") == "replayed" and codecs.get("abi_codecs"), "missing checked ABI codecs")
    require(sys.platform == "linux" and os.uname().machine == "x86_64" and os.getenv("AENEAS_HOME"),
            "SDK dictionary replay requires the pinned Linux x86_64 extraction tools")
    checker = library / "experiments/sdk-val-extraction"
    schema = directory / "schema.json"
    target = directory / ("guest-address" if address else "native")
    if address:
        functions = read(schema)["functions"]
        if not any("Address" in fn["outputs"] or any(p["type"] == "Address" for p in fn["inputs"])
                   for fn in functions):
            return dict(status="not_applicable", slots={}, statements={})
    target.mkdir()
    scripts = {name: digest(checker / name) for name in ("bind.py", "check.py", "pins.json")}
    pins = checker / "pins.json"
    if address:
        other = library / "experiments/sdk-address-extraction"
        pins = other / "pins.json"
        scripts.pop("pins.json")
        scripts.update({f"../sdk-address-extraction/{name}": digest(other / name)
                        for name in ("address_check.py", "pins.json")})
    pinned = read(pins)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    for key in ("PYTHONPATH", "LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    with tempfile.TemporaryDirectory(prefix="srbl-sdk-native-") as tmp:
        work = Path(tmp) / "proof"
        cmd = [sys.executable, "-B", checker / "bind.py", "--schema", schema, "--out", work,
               "--cargo-target", library / ".srbl/strict-build/native-sdk30"]
        if address:
            cmd.append("--address")
        with (target / "check.log").open("w") as log:
            result = subprocess.run(cmd, cwd=library, env=env, stdout=log, stderr=subprocess.STDOUT, timeout=1800)
        require(result.returncode == 0, f"SDK replay failed, see {target.name}/check.log")
        data = read(work / "bindings.json")
        validate(data, schema, codecs, pinned, address)
        for stage in ("initial", "replay"):
            receipt = work / stage / "report.json"
            evidence = read(receipt)
            require(digest(receipt) == data["sdk_report_sha256"] and evidence["pins"] == pinned
                    and evidence["target"] == data["target"] and evidence["sdk"] == sdk[0] and evidence["negative_control"] == "rejected"
                    and evidence["production_import_equivalence"] == "open", "changed extraction evidence")
            for file, pin in (("Bindings.lean", data["source_sha256"]), ("CodecProof.lean", codecs["proof"])):
                require(digest(work / stage / file) == pin, "SDK proof source changed")
        require(all(digest(checker / k) == v for k, v in scripts.items()), "SDK checker changed")
        for file in ("Bindings.lean", "report.json"):
            shutil.copyfile(work / "initial" / file, target / file)
        shutil.copyfile(work / "bindings.json", target / "bindings.json")
    return dict(status=data["status"], target=data["target"], slots=data["slots"], statements=data["statements"],
                assumptions=data["assumptions"], checker=scripts, sha256=digest(target / "bindings.json"))
