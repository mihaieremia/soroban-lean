"""Replay an unchecked map-draft counterexample in a native Soroban test.

The generated test is appended to a scratch copy of the contract source so it
can seed private contract storage without changing the audited workspace.  A
replay is reachability evidence only: failed invocations never refute a draft.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

from . import effect_records
from .evidence import fingerprint
from .execution import CheckError, require, write_json


ASSUMPTION = ("The counterexample was replayed natively with soroban-sdk testutils and all authorizations mocked "
              "(including non-root ones), so it shows reachability, not authorization; "
              "extraction faithfulness remains assumed.")
_INTEGER = re.compile(r"[iu](?:32|64|128)")
_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_MARKER = "SRBL_WITNESS_REPLAY|"


def _sdk_version(workspace, project):
    versions = project.get("sdk") or []
    if len(versions) == 1:
        version = versions[0]
    else:
        lock = tomllib.loads((workspace / "Cargo.lock").read_text())
        versions = sorted({row.get("version") for row in lock.get("package", [])
                           if row.get("name") == "soroban-sdk" and isinstance(row.get("version"), str)})
        require(len(versions) == 1, "witness replay needs one locked soroban-sdk version")
        version, = versions
    match = re.match(r"(\d+)\.", version)
    require(match is not None, f"unrecognized soroban-sdk version {version!r}")
    return version, int(match[1])


def _contract_type(text, endpoint):
    contracts = re.findall(r"#\s*\[\s*contract(?:\([^]]*\))?\s*\]\s*(?:pub\s+)?struct\s+(\w+)", text)
    require(contracts, "witness replay could not find the #[contract] type")
    matches = []
    for name in contracts:
        for impl in re.finditer(r"#\s*\[\s*contractimpl(?:\([^]]*\))?\s*\]\s*impl\s+" +
                                re.escape(name) + r"\s*\{", text):
            stop = text.find("#[contractimpl", impl.end())
            section = text[impl.end():stop if stop >= 0 else len(text)]
            if re.search(r"\bfn\s+" + re.escape(endpoint) + r"\s*\(", section):
                matches.append(name)
    matches = list(dict.fromkeys(matches))
    if not matches and len(contracts) == 1:
        matches = contracts
    require(len(matches) == 1, f"witness replay could not identify the contract type for {endpoint}")
    return matches[0]


def _record_fields(text, name):
    matches = re.findall(r"(?:pub(?:\([^)]*\))?\s+)?struct\s+" + re.escape(name) +
                         r"\s*\{([^{}]*)\}", text, re.S)
    require(len(matches) == 1, f"witness replay could not find record {name}")
    fields = re.findall(r"(?:pub(?:\([^)]*\))?\s+)?([A-Za-z_]\w*)\s*:\s*([^,]+),", matches[0])
    require(fields and len({name for name, _ in fields}) == len(fields),
            f"witness replay could not read members of record {name}")
    return [(name, typ.strip()) for name, typ in fields]


def _split_args(text):
    args, start, depth = [], 0, 0
    for i, char in enumerate(text):
        if char in "([{<":
            depth += 1
        elif char in ")]}>":
            depth -= 1
        elif char == "," and depth == 0:
            args.append(text[start:i].strip())
            start = i + 1
    args.append(text[start:].strip())
    return args


def _token_arguments(abi, method, closure):
    """Address inputs passed as the token address to a pinned token-client helper."""
    address_inputs = {arg["name"] for arg in abi["inputs"] if arg.get("type") == "address"}
    helpers = {row.get("path"): row.get("source", "") for row in closure.get("helpers", [])}
    found = set()
    for effect in effect_records.of(method):
        if not isinstance(effect, effect_records.Opaque) or effect.kind != "external_call":
            continue
        paths = (effect.helpers or "").split()
        for path in paths:
            source = helpers.get(path, "")
            signature = re.search(r"\bfn\s+\w+\s*\(([^)]*)\)", source)
            token = re.search(r"(?:token::)?(?:Client|TokenClient)::new\([^,]+,\s*&?(\w+)\)", source)
            call = re.search(r"\b" + re.escape(path.rsplit("::", 1)[-1]) + r"\s*\((.*)\)", effect.text)
            if not (signature and token and call):
                continue
            params = [part.split(":", 1)[0].strip().removeprefix("mut ")
                      for part in _split_args(signature[1])]
            values = _split_args(call[1])
            if token[1] in params and len(params) == len(values):
                value = values[params.index(token[1])].strip().removeprefix("&")
                if value in address_inputs:
                    found.add(value)
        direct = re.search(r"(?:token::)?(?:Client|TokenClient)::new\([^,]+,\s*&?(\w+)\)", effect.text)
        if direct and direct[1] in address_inputs:
            found.add(direct[1])
    return found


def _initializer(package, target, method, main_field):
    other_required = any(isinstance(effect, effect_records.Get) and effect.field != main_field
                         and effect.address is None and effect.default is None
                         for effect in effect_records.of(method))
    endpoints = [row["abi"] for row in package.get("endpoints", [])
                 if row.get("name") != target and row.get("name") in ("init", "initialize", "__constructor")]
    require(len(endpoints) <= 1, "witness replay found multiple initializer endpoints")
    if other_required:
        require(endpoints, "witness replay cannot seed another required storage read: no initializer in the ABI")
    return endpoints[0] if endpoints else None


def _simple_value(name, typ, address_lines, ordinal):
    require(_IDENT.fullmatch(name) is not None, f"invalid ABI argument name {name!r}")
    if _INTEGER.fullmatch(typ):
        return f"1{typ}", ordinal
    if typ == "bool":
        return "false", ordinal
    if typ == "address":
        var = f"srbl_init_address_{ordinal}"
        address_lines.append(f"        let {var} = Address::generate(&env);")
        return var, ordinal + 1
    raise CheckError(f"witness replay cannot construct initializer argument {name}: {typ}")


def _default_member(name, typ, address_lines, ordinal):
    if _INTEGER.fullmatch(typ):
        return f"0{typ}", ordinal
    if typ == "bool":
        return "false", ordinal
    if typ in ("Address", "address"):
        var = f"srbl_record_address_{ordinal}"
        address_lines.append(f"        let {var} = Address::generate(&env);")
        return var, ordinal + 1
    raise CheckError(f"witness replay cannot construct record member {name}: {typ}")


def _dev_dependency(manifest, version):
    """Enable soroban-sdk testutils for the replay test under the crate's own name.

    Cargo rejects the same crate twice under different names, so the existing
    dev-dependency is reused when it already enables testutils; otherwise one is
    added with the exact locked version. Anything else fails closed.
    """
    import tomllib
    text = manifest.read_text()
    dev = tomllib.loads(text).get("dev-dependencies", {})
    if "soroban-sdk" in dev:
        entry = dev["soroban-sdk"]
        features = entry.get("features", []) if isinstance(entry, dict) else []
        require("testutils" in features,
                "witness replay needs the existing soroban-sdk dev-dependency to enable testutils")
        return
    line = f'soroban-sdk = {{ version = "={version}", features = ["testutils"] }}\n'
    if "dev-dependencies" in tomllib.loads(text):
        lines = text.splitlines(keepends=True)
        index = next(i for i, l in enumerate(lines) if l.strip() == "[dev-dependencies]")
        lines.insert(index + 1, line)
        manifest.write_text("".join(lines))
    else:
        manifest.write_text(text.rstrip() + "\n\n[dev-dependencies]\n" + line)


def generate(scan, package_name, abi, method, fields, field, witness, closure=None):
    """Return deterministic Rust test source and scratch-copy metadata."""
    workspace = Path(scan.get("workspace", "")).resolve(strict=True)
    require(package_name in scan.get("packages", {}), f"unknown replay package {package_name}")
    package = scan["packages"][package_name]
    project = package.get("project") or {}
    source_path = workspace / project.get("source", "")
    manifest_path = workspace / project.get("contract", "Cargo.toml")
    require(source_path.is_file() and source_path.resolve().is_relative_to(workspace),
            "witness replay source is outside the workspace")
    require(manifest_path.is_file() and manifest_path.resolve().is_relative_to(workspace),
            "witness replay manifest is outside the workspace")
    require(abi.get("name") and _IDENT.fullmatch(abi["name"]) is not None,
            "witness replay needs a simple endpoint name")
    require(field in fields and isinstance(witness.get("arguments"), dict)
            and isinstance(witness.get("pre"), dict) and type(witness.get("key")) is int,
            "invalid unchecked counterexample")
    info = fields[field]
    map_type = re.fullmatch(r"Map<Address,([A-Za-z_]\w*|[iu](?:32|64|128))>", info.get("type", ""))
    require(map_type is not None, f"witness replay cannot seed {info.get('type')!r}")
    source_text = source_path.read_text()
    contract = _contract_type(source_text, abi["name"])
    version, major = _sdk_version(workspace, project)
    require(major >= 20, f"unsupported soroban-sdk {version}")

    inputs = abi.get("inputs") or []
    require([(row.get("name"), row.get("type")) for row in inputs] ==
            [(name, typ.lower()) for name, typ in method.get("inputs", {}).items()],
            "witness replay ABI and extracted inputs differ")
    address_names = [row["name"] for row in inputs if row["type"] == "address"]
    integer_names = [row["name"] for row in inputs if _INTEGER.fullmatch(row["type"])]
    require(len(address_names) + len(integer_names) == len(inputs),
            "witness replay supports only Address and integer endpoint arguments")
    for name in address_names + integer_names:
        require(name in witness["arguments"] and type(witness["arguments"][name]) is int,
                f"witness replay lacks argument {name}")

    logical_keys = {witness["key"], *(int(key) for key in witness["pre"])}
    logical_keys.update(witness["arguments"][name] for name in address_names)
    ordered_keys = sorted(logical_keys)
    variables = {key: f"srbl_address_{i}" for i, key in enumerate(ordered_keys)}
    token_names = _token_arguments(abi, method, closure or {})
    token_keys = {witness["arguments"][name] for name in token_names}
    address_lines = []
    token_admins = {}
    for i, key in enumerate(ordered_keys):
        var = variables[key]
        if key in token_keys:
            admin = f"srbl_token_admin_{i}"
            token_admins[key] = admin
            address_lines += [f"        let {admin} = Address::generate(&env);",
                              (f"        let {var} = env.register_stellar_asset_contract_v2({admin}.clone()).address();"
                               if major >= 22 else
                               f"        let {var} = env.register_stellar_asset_contract({admin}.clone());")]
        else:
            address_lines.append(f"        let {var} = Address::generate(&env);")

    initializer = _initializer(package, abi["name"], method, field)
    init_values, ordinal = [], 0
    for arg in (initializer or {}).get("inputs", []):
        value, ordinal = _simple_value(arg.get("name", ""), arg.get("type", ""), address_lines, ordinal)
        init_values.append(value)

    register = (f"        let srbl_contract_id = env.register({contract}, ()) ;"
                if major >= 22 else
                f"        let srbl_contract_id = env.register_contract(None, {contract});")
    normal_initializer = initializer
    if initializer and initializer["name"] == "__constructor":
        require(major >= 22, "native constructors require soroban-sdk 22 or newer")
        refs = ", ".join("&" + value for value in init_values)
        if refs:
            refs += ","
        register = (f"        let srbl_contract_id = env.register({contract}, "
                    f"{contract}Args::__constructor({refs}));")
        normal_initializer = None

    value_type = map_type[1]
    record = None if _INTEGER.fullmatch(value_type) else value_type
    tracked = None
    record_fields = []
    if record:
        tracked = (next((key for key in method.get("record_members", {})
                         if key.startswith(record + ".")), None) or "").split(".")[-1]
        require(tracked, f"witness replay cannot identify the tracked member of {record}")
        record_fields = _record_fields(source_text, record)
        require(tracked in {name for name, _ in record_fields},
                f"witness replay record {record} has no member {tracked}")

    seed_lines = [f"        let mut srbl_map: Map<Address, {value_type}> = Map::new(&env);"]
    for raw_key, raw_value in sorted(witness["pre"].items(), key=lambda item: int(item[0])):
        key = int(raw_key)
        if record:
            require(isinstance(raw_value, (list, tuple)) and len(raw_value) == 2
                    and type(raw_value[0]) is int, "invalid record witness pre-state")
            members = []
            for member, typ in record_fields:
                if member == tracked:
                    require(_INTEGER.fullmatch(typ) is not None,
                            f"tracked record member {record}.{tracked} is not an integer")
                    value = f"{raw_value[0]}{typ}"
                else:
                    value, ordinal = _default_member(member, typ, address_lines, ordinal)
                members.append(f"{member}: {value}")
            value = f"{record} {{ {', '.join(members)} }}"
        else:
            require(type(raw_value) is int, "invalid integer-map witness pre-state")
            value = f"{raw_value}{value_type}"
        seed_lines.append(f"        srbl_map.set({variables[key]}.clone(), {value});")
    durability = info.get("storage")
    require(durability in ("persistent", "instance", "temporary"),
            f"invalid witness replay durability {durability!r}")
    key_expr = info.get("key")
    require(isinstance(key_expr, str) and re.fullmatch(r"[A-Za-z_]\w*(?:::[A-Za-z_]\w*)*", key_expr),
            f"invalid witness replay storage key {key_expr!r}")
    seed_lines += ["        env.as_contract(&srbl_contract_id, || {",
                   f"            env.storage().{durability}().set(&{key_expr}, &srbl_map);",
                   "        });"]

    init_lines = []
    if normal_initializer:
        refs = ", ".join("&" + value for value in init_values)
        init_lines += [f"        match srbl_client.try_{normal_initializer['name']}({refs}) {{",
                       "            Ok(Ok(_)) => {},",
                       (f"            other => {{ std::println!(\"{_MARKER}not_reached|initializer:{{:?}}\", "
                        "other); return; }"),
                       "        }"]

    mint_lines = []
    for i, key in enumerate(sorted(token_admins)):
        var = variables[key]
        client = f"srbl_asset_admin_{i}"
        mint_lines.append(f"        let {client} = soroban_sdk::token::StellarAssetClient::new(&env, &{var});")
        # A Stellar Asset Contract cannot hold a balance of itself; skip token addresses.
        holders = [variables[k] for k in ordered_keys if k not in token_admins]
        for recipient in ["srbl_contract_id", *holders]:
            mint_lines.append(f"        {client}.mint(&{recipient}, &1_000_000_000_000i128);")

    call_args = []
    for arg in inputs:
        name, typ = arg["name"], arg["type"]
        value = (variables[witness["arguments"][name]] if typ == "address"
                 else f"{witness['arguments'][name]}{typ}")
        call_args.append("&" + value)
    output = abi.get("outputs") or []
    require(len(output) <= 1 and (not output or isinstance(output[0], str) and _INTEGER.fullmatch(output[0])),
            "witness replay cannot record this endpoint return type")
    return_expr = "srbl_return" if output else '"()"'
    post_expr = f"srbl_entry.{tracked}" if record else "srbl_entry"
    test = f"""

#[cfg(test)]
mod srbl_witness_replay_native {{
    use super::*;
    use soroban_sdk::{{testutils::Address as _, Address, Env, Map}};
    extern crate std;

    #[test]
    fn srbl_witness_replay() {{
        let env = Env::default();
        env.mock_all_auths_allowing_non_root_auth();
{chr(10).join(address_lines)}
{register}
        let srbl_client = {contract}Client::new(&env, &srbl_contract_id);
{chr(10).join(init_lines)}
{chr(10).join(seed_lines)}
{chr(10).join(mint_lines)}
        match srbl_client.try_{abi['name']}({', '.join(call_args)}) {{
            Ok(Ok(srbl_return)) => {{
                let srbl_post: Option<Map<Address, {value_type}>> = env.as_contract(&srbl_contract_id, || {{
                    env.storage().{durability}().get(&{key_expr})
                }});
                match srbl_post.and_then(|map| map.get({variables[witness['key']]}.clone())) {{
                    Some(srbl_entry) => std::println!("{_MARKER}confirmed|{{}}|{{}}", {post_expr}, {return_expr}),
                    None => std::println!("{_MARKER}not_reached|post-state entry is unreadable"),
                }}
            }}
            Ok(Err(error)) => std::println!("{_MARKER}not_reached|conversion:{{:?}}", error),
            Err(error) => std::println!("{_MARKER}not_reached|invocation:{{:?}}", error),
        }}
    }}
}}
"""
    metadata = dict(source=source_path.relative_to(workspace).as_posix(),
                    manifest=manifest_path.relative_to(workspace).as_posix(),
                    sdk_version=version, tracked_member=tracked, witness_key=witness["key"])
    return test, metadata


def _copy_ignore(cache):
    cache = cache.resolve()

    def ignored(directory, names):
        result = {name for name in names if name in (".git", "target", ".lake", "__pycache__")}
        for name in names:
            path = (Path(directory) / name).resolve()
            if path == cache or cache.is_relative_to(path):
                result.add(name)
        return result
    return ignored


def _result(marker, source_sha, command, input_sha):
    parts = marker.strip().split("|", 2)
    require(len(parts) >= 2 and parts[0] == "SRBL_WITNESS_REPLAY", "native replay emitted no verdict")
    if parts[1] == "confirmed":
        require(len(parts) == 3 and "|" in parts[2], "native replay emitted an incomplete observation")
        post, returned = parts[2].split("|", 1)
        return dict(status="confirmed", reachability="replayed", input_sha256=input_sha,
                    source_sha256=source_sha, command=command,
                    observed=dict(post_state=post, return_value=returned))
    require(parts[1] == "not_reached" and len(parts) == 3, "native replay emitted an invalid verdict")
    return dict(status="not_reached", input_sha256=input_sha, source_sha256=source_sha,
                command=command, reason=parts[2])


def replay(scan, package, abi, method, fields, field, witness, closure, cache):
    """Build and execute one cached native replay, returning a fail-closed verdict."""
    cache = Path(cache)
    workspace = Path(scan.get("workspace", "")).resolve()
    source_pin = None
    lock_pin = None
    project = scan.get("packages", {}).get(package, {}).get("project", {})
    source = workspace / project.get("source", "")
    lock = workspace / "Cargo.lock"
    if source.is_file():
        source_pin = sha256(source.read_bytes()).hexdigest()
    if lock.is_file():
        lock_pin = sha256(lock.read_bytes()).hexdigest()
    replay_input = dict(format="srbl-witness-replay-v1", package=package, abi=abi, method=method,
                        fields=fields, field=field, witness=witness, closure=closure or {},
                        source_sha256=source_pin, lock_sha256=lock_pin)
    input_sha = fingerprint(replay_input)
    directory = cache / input_sha
    result_path = directory / "result.json"
    try:
        if result_path.is_file():
            saved = json.loads(result_path.read_text())
            require(saved.get("input_sha256") == input_sha, "cached witness replay input differs")
            return saved
        directory.mkdir(parents=True, exist_ok=True)
        test, metadata = generate(scan, package, abi, method, fields, field, witness, closure)
        source_sha = sha256(test.encode()).hexdigest()
        (directory / "test.rs").write_text(test)
        # The replay adds a testutils dev-dependency, so the copied lock must grow.
        # Existing pins are kept (no --locked, offline only); both lock digests are recorded.
        command = ["cargo", "test", "--offline", "--package", package, "--lib",
                   "srbl_witness_replay", "--", "--nocapture", "--test-threads=1"]
        with tempfile.TemporaryDirectory(prefix="srbl-witness-replay-") as temp:
            scratch = Path(temp) / "workspace"
            shutil.copytree(workspace, scratch, symlinks=True, ignore=_copy_ignore(cache))
            target_source = scratch / metadata["source"]
            target_source.write_text(target_source.read_text().rstrip() + "\n" + test)
            _dev_dependency(scratch / metadata["manifest"], metadata["sdk_version"])
            env = os.environ.copy()
            env["CARGO_NET_OFFLINE"] = "true"
            env.pop("RUSTC_WRAPPER", None)
            original_lock = workspace / "Cargo.lock"
            lock_before = sha256(original_lock.read_bytes()).hexdigest() if original_lock.is_file() else None
            completed = subprocess.run(command, cwd=scratch, text=True, capture_output=True,
                                       timeout=600, env=env)
            scratch_lock = scratch / "Cargo.lock"
            lock_after = sha256(scratch_lock.read_bytes()).hexdigest() if scratch_lock.is_file() else None
        output = completed.stdout + "\n" + completed.stderr
        markers = [line[line.index(_MARKER):] for line in output.splitlines() if _MARKER in line]
        if completed.returncode:
            detail = output.strip()[-4000:]
            result = dict(status="unavailable", input_sha256=input_sha, source_sha256=source_sha,
                          command=command, reason=f"native cargo replay failed ({completed.returncode}): {detail}")
        elif len(markers) != 1:
            result = dict(status="unavailable", input_sha256=input_sha, source_sha256=source_sha,
                          command=command, reason=f"native replay emitted {len(markers)} verdicts")
        else:
            result = _result(markers[0], source_sha, command, input_sha)
            result.update(lock_sha256=lock_before, replay_lock_sha256=lock_after)
    except (CheckError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        result = dict(status="unavailable", input_sha256=input_sha, source_sha256=None,
                      command=[], reason=str(error))
    write_json(result_path, result)
    return result
