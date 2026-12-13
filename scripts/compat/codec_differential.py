"""Offline, finite native SDK, enforcing Wasm and generated Lean codec comparisons."""
import argparse
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "cli"))
from srbl_core.execution import CheckError, digest, require, run, write_json
from srbl_core.lean import statement_hashes

FIXTURE = ROOT / "experiments/codec-qualification"
GUEST = ROOT / "experiments/ledger-reference"
HOST = ROOT / "experiments/wasm/host30"
MAX = 2**32 - 1
CASES = tuple(product((0, 1, 42, MAX), range(8)))
PROBES = ("project", "wrong_type", "absent", "wrong_payload", "unknown_tag")


def wire(value):
    require(re.fullmatch(r"(?:[a-f0-9]{8})+", value), "expected aligned canonical XDR hex")
    return bytes.fromhex(value)


def parse_native(raw):
    lines = raw.splitlines()
    require(len(lines) == len(CASES) + len(PROBES), "unexpected native sample count")
    rows = {}
    for pair, line in zip(CASES, lines):
        fields = line.split()
        require(len(fields) == 4 and fields[:3] == ["envelope", *map(str, pair)], "native input mismatch")
        rows[pair] = wire(fields[-1])
    probes = {}
    for label, line in zip(PROBES, lines[len(CASES):]):
        fields = line.split()
        require(len(fields) == (3 if label == "project" else 2) and fields[0] == label, "missing probe")
        probes[label] = tuple(map(wire, fields[1:]))
    return rows, probes


def compare_host(rows, raw, sha):
    lines = raw.splitlines()
    require(len(lines) == len(CASES) and tuple(rows) == CASES, "incomplete host or native matrix")
    for pair, line in zip(CASES, lines):
        fields = line.split()
        require(len(fields) == 8 and fields[:5] == ["30.0.1", "30", sha, *map(str, pair)],
                "host, protocol, Wasm or invocation mismatch")
        require(wire(fields[5]) == rows[pair], f"host and native XDR differ for {pair}")


def probe_driver(source):
    """Reuse the pinned enforcing host setup and supply XDR from native projection probes."""
    patches = [
        ("let call = HostFunction::InvokeContract", """
    let probe = args.next().map(|path| fs::read(path).unwrap());
    let values = if let Some(ref bytes) = probe {
        vec![ScVal::U32(amount), ScVal::from_xdr(bytes, Limits::none()).unwrap()]
    } else {
        vec![ScVal::U32(amount), ScVal::U32(requested)]
    };
    let call = HostFunction::InvokeContract"""),
        ('function_name: "split"', 'function_name: (if probe.is_some() { "probe" } else { "split" })'),
        ("args: vec![ScVal::U32(amount), ScVal::U32(requested)]", "args: values"),
        ("let encoded = output.encoded_invoke_result.unwrap();", """
    if let Some(bytes) = probe {
        let result = match output.encoded_invoke_result {
            Ok(raw) => raw.iter().map(|b| format!("{b:02x}")).collect::<String>(),
            Err(e) => {
                assert!(e.error.is_type(ScErrorType::Value)
                    && e.error.is_code(ScErrorCode::MissingValue), "{:?}", e.error);
                assert!(output.ledger_changes.is_empty());
                "Value.MissingValue".into()
            }
        };
        println!("{} {} {digest:x} {amount} {requested} {:x} {result}",
                 VERSION.pkg, VERSION.interface.protocol, Sha256::digest(bytes));
        return;
    }
    let encoded = output.encoded_invoke_result.unwrap();"""),
    ]
    for old, new in patches:
        require(source.count(old) == 1, "unexpected host driver shape")
        source = source.replace(old, new)
    return source


def compare_probes(probes, raw, sha):
    lines = raw.splitlines()
    require(len(lines) == len(PROBES), "missing Wasm probes")
    for i, (name, line) in enumerate(zip(PROBES, lines)):
        case = probes[name]
        kind = int(name in ("unknown_tag", "wrong_payload"))
        result = {"project": case[-1].hex(), "unknown_tag": "Value.MissingValue"}.get(name, "00000001")
        require(line.split() == ["30.0.1", "30", sha, str(kind), str(i), sha256(case[0]).hexdigest(), result],
                f"unexpected Wasm observation for {name}")


def expected(amount, requested):
    # Independent typed examples. The generated codec determines field order and wire tags.
    signed = {0: -(2**127), MAX: 2**127 - 1}.get(amount, amount - 1)
    limit = f"some ({amount} : UInt32)" if requested & 2 else "none"
    permit = f"T_Permit.v_Granted ({amount} : UInt32)" if requested & 4 else "T_Permit.v_Off"
    return ("({ f_position := { f_live := " + ("true" if requested & 1 else "false")
            + f", f_amount := ({signed % 2**128} : BitVec 128), f_limit := {limit} }}"
            + f", f_permit := {permit} }} : T_Envelope)")


def checks(rows, probes):
    def array(raw):
        return f"(ByteArray.mk #{list(raw)})"

    lines = ["""
open SrblTypes SorobanLean.Host SorobanLean.SDK.StorageCodecs

def agreesOnWire (codec : ValCodec α) (expected : α) (bytes : ByteArray) : Bool :=
  let encoded := codec.encode expected
  ScValEncode.encode encoded == bytes &&
    match ScValDecode.decode 16 bytes with
    | .error _ => false
    | .ok raw => match codec.decode raw with
      | .error _ => false
      | .ok value => codec.encode value == encoded

def projectsTo (input output : ByteArray) : Bool :=
  match ScValDecode.decode 16 input with
  | .error _ => false
  | .ok raw => match T_Position.codec.decode raw with
    | .error _ => false
    | .ok value => ScValEncode.encode (T_Position.codec.encode value) == output

def rejectsTyped (codec : ValCodec α) (bytes : ByteArray) : Bool :=
  match ScValDecode.decode 16 bytes with
  | .error _ => false
  | .ok raw => match codec.decode raw with
    | .error _ => true
    | .ok _ => false

def permitBoundary (bytes : ByteArray) (unknown : Bool) : Bool :=
  match ScValDecode.decode 16 bytes with
  | .error _ => false
  | .ok raw =>
    match T_Permit.decodeBoundary .native raw,
          T_Permit.decodeBoundary .wasm raw with
    | .error (.hostError 8 2), .error (.hostError 8 3) => unknown
    | .ok none, .ok none => !unknown
    | _, _ => false
"""]
    for pair in CASES:
        lines.append(f"#guard agreesOnWire T_Envelope.codec {expected(*pair)} {array(rows[pair])}")
    before, after = probes["project"]
    lines.append(f"#guard projectsTo {array(before)} {array(after)}")
    for label in PROBES[1:]:
        codec = "T_Permit" if label in {"unknown_tag", "wrong_payload"} else "T_Position"
        lines.append(f"#guard rejectsTyped {codec}.codec {array(probes[label][0])}")
    for label, unknown in (("wrong_payload", "false"), ("unknown_tag", "true")):
        lines.append(f"#guard permitBoundary {array(probes[label][0])} {unknown}")
    return "\n".join(lines) + "\n#assert_module_standard_axioms\n"


def environment():
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="1", CARGO_PROFILE_DEV_DEBUG="0",
               LEAN_NUM_THREADS="1", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    for key in ("CARGO_TARGET_DIR", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "LEAN_PATH"):
        env.pop(key, None)
    return env


def prepare(out):
    out.mkdir(parents=True)
    guest, host = out / "guest", out / "host"
    packages = (GUEST / "guest.lock").read_text()
    for name, version in (("soroban-sdk", "30.0.0"), ("soroban-sdk-macros", "30.0.0"),
                          ("soroban-env-host", "30.0.1")):
        require(re.findall(rf'^name = "{name}"\nversion = "([^"]+)"', packages, re.M) == [version],
                f"unexpected {name} dependency")
    (guest / "src").mkdir(parents=True)
    host.mkdir()
    manifest = (GUEST / "guest.toml").read_text()
    require(manifest.count('["cdylib"]') == 1, "unexpected guest manifest")
    (guest / "Cargo.toml").write_text(manifest.replace('["cdylib"]', '["cdylib","rlib"]'))
    shutil.copyfile(FIXTURE / "Fixture.rs", guest / "src/lib.rs")
    shutil.copyfile(GUEST / "guest.lock", guest / "Cargo.lock")
    pins = json.loads((HOST / "pins.json").read_text())["sources"]
    for name in ("Cargo.toml", "host.lock", "main.rs"):
        src = HOST / name
        require(digest(src) == pins[str(src.relative_to(ROOT))], "host harness drift")
        shutil.copyfile(src, host / ("Cargo.lock" if name == "host.lock" else name))


def observe(out):
    guest, host, env = out / "guest", out / "host", environment()
    cargo = ["cargo", "build", "--locked", "--offline"]
    run(["stellar", "contract", "build", "--locked", "--optimize=false", "--out-dir", "wasm"],
        guest, out / "guest.log", env, 1200)
    wasm = guest / "wasm/inventory.wasm"
    run(["wasm-tools", "validate", wasm], guest, out / "validate.log", env, 60)
    sha = digest(wasm)
    shutil.copyfile(FIXTURE / "main.rs", guest / "src/main.rs")
    run([*cargo, "--bin", "inventory"], guest, out / "native.log", env, 1200)
    run(["target/debug/inventory"], guest, out / "native.txt", env, 60)
    # The SDK maps an unknown symbol to a host panic, unlike an invalid variant payload.
    unknown = subprocess.run(["target/debug/inventory", "unknown-tag"], cwd=guest, env=env,
                             capture_output=True, text=True, timeout=60)
    (out / "unknown-tag.log").write_text(unknown.stderr)
    require(unknown.returncode == 101 and "HostError: Error(Value, InvalidInput)" in unknown.stderr,
            "unexpected unknown-tag result, see unknown-tag.log")
    with (out / "native.txt").open("a") as stream:
        stream.write(unknown.stdout)
    rows, probes = parse_native((out / "native.txt").read_text())
    (host / "main.rs").write_text(probe_driver((host / "main.rs").read_text()))
    run(cargo, host, out / "host.log", env, 1200)
    with (out / "host.txt").open("w") as stream:
        for x, y in CASES:
            subprocess.run(["target/debug/srbl-host30", wasm, str(x), str(y)], cwd=host, env=env,
                           stdout=stream, timeout=60, check=True)
    compare_host(rows, (out / "host.txt").read_text(), sha)
    with (out / "probes.txt").open("w") as stream:
        for i, name in enumerate(PROBES):
            path = out / (name + ".xdr")
            path.write_bytes(probes[name][0])
            kind = int(name in ("unknown_tag", "wrong_payload"))
            subprocess.run(["target/debug/srbl-host30", wasm, str(kind), str(i), path], cwd=host, env=env,
                           stdout=stream, timeout=60, check=True)
    compare_probes(probes, (out / "probes.txt").read_text(), sha)
    return wasm, sha


def qualify(out, wasm, sha, *, clean_replay=False):
    from srbl_core import codec_generator, codec_replay, type_compiler

    env = environment()
    rows, probes = parse_native((out / "native.txt").read_text())
    compare_host(rows, (out / "host.txt").read_text(), sha)
    compare_probes(probes, (out / "probes.txt").read_text(), sha)
    schema = type_compiler.extract(wasm, crate=out / "guest")
    write_json(out / "schema.json", schema)
    require(schema["wasm_sha256"] == sha and not schema["diagnostics"], "incomplete schema, see schema.json")
    for origin in ("rust", "abi"):
        require(sorted(schema["declarations"][origin]) == ["Envelope", "Permit", "Position"],
                f"incomplete {origin} declaration set")
    plan = codec_generator.plan(schema)
    require(set(plan["codecs"]) == {"Envelope", "Permit", "Position"} and plan["theorems"]
            and not plan["diagnostics"], f"incomplete generated codec plan: {plan['diagnostics']}")
    abi = plan["abi_codecs"]
    require(set(abi) == {f"{fn}::{side}" for fn in ("split", "probe")
                         for side in ("input:0", "input:1", "output:0")}
            and abi["split::output:0"] == plan["codecs"]["Envelope"]
            and abi["split::input:0"] == abi["split::input:1"] == abi["probe::input:0"]
            and abi["probe::input:1"] == abi["probe::output:0"], "inconsistent endpoint codec bindings")
    source = "import SorobanLean.Host.ScValDecode\n" + plan["source"]
    modules = sorted(set(re.findall(r"^import (SorobanLean\.[\w.]+)$", source, re.M)))
    run(["lake", "build", *modules], ROOT, out / "lake.log", env, 600)

    def verify(label, examples):
        path = out / f"{label}.lean"
        path.write_text(source + "\n" + examples)
        run(["lake", "env", "lean", "--root", out, path], ROOT, path.with_suffix(".log"), env, 300)

    # Lean uses the module name in hygienic binder identifiers. Preserve
    # replay's exact module identity so type hashes need no normalization.
    verify(codec_replay.MODULE, checks(rows, probes))
    statements = statement_hashes(out / f"{codec_replay.MODULE}.log", plan["theorems"])
    wrong = dict(rows)
    wrong[0, 0] = rows[0, 1]
    bad_probes = dict(probes, wrong_type=(probes["project"][0],))
    switched = checks(rows, probes).replace(".hostError 8 3", ".hostError 8 2")
    for label, examples, marker in [
        ("ChangedValue", checks(wrong, probes), "agreesOnWire"),
        ("AcceptedAsRejected", checks(rows, bad_probes), "rejectsTyped"),
        ("WrongHostChannel", switched, "permitBoundary"),
    ]:
        try:
            verify(label, examples)
        except CheckError:
            log = (out / f"{label}.log").read_text()
            require(log.count("error:") == 1 and
                    re.search(rf"error: Expression\s+{marker}.*?did not evaluate to", log, re.S),
                    "unexpected control failure")
        else:
            raise CheckError(f"negative control passed: {label}")
    replay_status = "not_requested"
    if clean_replay:
        replay = codec_replay.replay_wasm(wasm, ROOT, out / "independent",
                                          crate=out / "guest", expected=statements)
        require(replay["status"] == "replayed" and replay["wasm_sha256"] == sha,
                "independent model replay incomplete")
        replay_status = replay["status"]
    require(digest(wasm) == sha, "Wasm changed")
    files = ("guest/src/lib.rs", "guest/src/main.rs", "guest/Cargo.lock", "guest/Cargo.toml",
             "host/main.rs", "host/Cargo.lock", "host/Cargo.toml", f"{codec_replay.MODULE}.lean", "schema.json",
             "native.txt", "host.txt", "unknown-tag.log", "probes.txt")
    if clean_replay:
        files += ("independent/report.json",)
    result = dict(status="sampled_agreement", sdk_correspondence="open", host_correspondence="open",
                  sdk="30.0.0", host="30.0.1", wasm_sha256=sha, statements=statements,
                  model_replay=replay_status, samples=len(rows), native_decode_probes=len(probes),
                  wasm_decode_probes=len(probes), negative_controls=3, abi_codecs=abi, error_correspondence="open",
                  unknown_tag=dict(native="panic Value.InvalidInput", wasm="Value.MissingValue",
                                   codec="conversion error", adapter="matched distinct host errors",
                                   scope="top-level enum, admitted symbols, sufficient resources, generated case names"),
                  assumptions=plan["assumptions"], sha256={name: digest(out / name) for name in files})
    write_json(out / "report.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="fresh evidence directory")
    parser.add_argument("--clean-replay", action="store_true", help="rebuild model proofs twice from clean sources")
    args = parser.parse_args()
    folder = args.out.resolve()
    prepare(folder)
    print(qualify(folder, *observe(folder), clean_replay=args.clean_replay)["status"])
