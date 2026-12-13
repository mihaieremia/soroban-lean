"""Re-extract the pinned ledger getter family and enumerate MIR dependencies."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "replay"))
from inventory import (HOST, ROOT, TARGET, VERSION, canonical, digest, read, require,
                       resolve, sha, verify_tree)

# Priority, original method span, extra obligations beyond the shared borrow.
GETTERS = {
    "x.3": (1266, "sequence_number", "U32Val", "sequence"),
    "x.2": (1262, "protocol_version", "U32Val", "protocol helper"),
    "x.8": (1316, "sequence_number,max_entry_ttl", "U32Val", "checked TTL and overflow error"),
    "x.4": (1270, "timestamp", "U64Val", "small or allocated U64 and export"),
    "x.6": (1295, "network_id", "BytesObject", "metered bytes copy, allocation and export"),
}
INCLUDE = ("soroban_env_host::host", "soroban_env_host::ledger_info",
           "soroban_env_host::host_object", "soroban_env_common::val", "soroban_env_common::num",
           "soroban_env_common::convert", "core::convert", "core::result", "core::option",
           "core::cell", "alloc::rc", "core::mem", "core::ptr::non_null", "core::ptr::mut_ptr",
           "soroban_env_host::host::error::TryBorrowOrErr",
           "soroban_env_host::host::error::{_}::try_borrow_or_err", "core::num",
           "soroban_env_common::error", "soroban_env_common::vmcaller_env::{_}::obj_from_u64")


def wrappers(imports):
    index = {i["id"]: i for i in imports}
    require(len(index) == len(imports), "duplicate import")
    code = "use soroban_env_host::{Host, VmCaller, VmCallerEnv, U32Val, U64Val, BytesObject, HostError};\n"
    for key, (_, _, ty, _) in GETTERS.items():
        row = index[key]
        require(row["args"] == [] and row["return"] == ty and row["module"] == "context",
                f"unexpected getter signature {key}")
        code += f"""
pub fn {key.replace('.', '')}(host: &Host, caller: &mut VmCaller<Host>) -> Result<{ty}, HostError> {{
    VmCallerEnv::{row['name']}(host, caller)
}}
"""
    return code


def walk(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from walk(child)
    elif isinstance(value, list):
        for child in value:
            yield from walk(child)


def dependencies(body, globals_by_id):
    # Keep reference multiplicities. A cleanup drop on several branches is
    # not a claim that those branches run simultaneously.
    calls, drops, unresolved = [], [], []
    refs = set()
    for node in walk(body):
        if "Global" in node and "id" in node["Global"]:
            refs.add(node["Global"]["id"])
        if "call" in node:
            kind = node["call"]["func"].get("Regular", {}).get("kind", {})
            target = calls
        elif "Drop" in node:
            kind = (node["Drop"].get("fn_ptr") or {}).get("kind", {})
            target = drops
        else:
            continue
        if list(kind) == ["Fun"]:
            target.append(kind["Fun"])
        else:
            unresolved.append(sha(canonical(node)))
    require(refs <= globals_by_id.keys(), "missing global definition")
    initializers = [target for i in sorted(refs) for target in globals_by_id[i]]
    return dict(calls=calls, drops=drops, unresolved=unresolved,
                globals=sorted(refs), initializers=initializers)


def fingerprint(data):
    translated = data["translated"]
    options = dict(translated["options"])
    del options["dest_dir"], options["dest_file"]
    return sha(canonical(dict(data, translated=dict(translated, options=options))))


def inspect(data, entry, diagnostics):
    key = entry["id"]
    wrapper = key.replace(".", "")
    line, fields, _, extra = GETTERS[key]
    tr = data["translated"]
    opt = tr["options"]
    require(opt["start_from"] == ["crate::" + wrapper] and opt["monomorphize"] and
            [t["key"] for t in tr["target_information"]] == [TARGET], "wrong root or target")
    files = {f["id"]: f for f in tr["files"] if f}

    def source(span):
        file = files[span["file_id"]]
        return dict(crate=file["crate_name"], path=file["name"]["Local"],
                    start=span["beg"], end=span["end"])

    globals_by_id = {g["def_id"]: [y["Fun"] for y in walk(g["value"]) if "Fun" in y]
                     for g in tr["global_decls"] if g}
    nodes = []
    for index, decl in enumerate(tr["fun_decls"]):
        require(decl and decl["def_id"] == index, "missing or misindexed function")
        meta = decl["item_meta"]
        span = meta["span"]["Untagged"]
        name = "::".join(p["Ident"][0] for p in meta["name"] if "Ident" in p)
        body = decl["body"]
        status = "opaque" if body == "Opaque" else next(iter(body)).lower()
        require(status in ("structured", "opaque", "intrinsic"), f"unexpected body {name}")
        row = dict(id=index, name=name, source=source(span["data"]), local=meta["is_local"],
                   status=status, **dependencies(body, globals_by_id))
        if span["generated_from_span"]:
            row["macro"] = source(span["generated_from_span"])
        nodes.append(row)
    for row in nodes:
        require(all(0 <= i < len(nodes) for i in row["calls"] + row["drops"] + row["initializers"]), "dangling edge")
    root, = [n for n in nodes if n["local"]]
    require(root["name"] == "srbl_host30::" + wrapper and root["status"] == "structured"
            and not root["unresolved"], "wrong local wrapper")
    body_id, = root["calls"]
    method = nodes[body_id]
    require(method["name"] == "soroban_env_host::host::" + entry["name"]
            and method["source"]["crate"] == "soroban_env_host"
            and method["source"]["path"].endswith(f"/soroban-env-host-{VERSION}/src/host.rs")
            and method["source"]["start"]["line"] == line
            and method["status"] == "structured" and not method["local"], "wrong production method")
    reached = set()
    todo = [body_id]
    while todo:
        i = todo.pop()
        if i not in reached:
            reached.add(i)
            todo.extend(nodes[i]["calls"] + nodes[i]["drops"] + nodes[i]["initializers"])
    # Require the shared call path, including the generated borrow helper and destructor.
    for expected, line_no in (("soroban_env_host::host::with_ledger_info", 607),
                              ("soroban_env_host::host::try_borrow_ledger", 229),
                              ("core::cell::try_borrow", 1161), ("core::cell::drop", 1587)):
        require(any(nodes[i]["name"] == expected and nodes[i]["status"] == "structured" and
                    nodes[i]["source"]["start"]["line"] == line_no for i in reached),
                "missing ledger dependency " + expected)
    require(any(nodes[i]["drops"] for i in reached), "missing drop calls")
    return dict(id=key, name=entry["name"], fields=fields.split(","), obligation=extra,
                model_reference=entry["model_reference"], root=body_id,
                direct_call_drop_and_initializer_reachable=sorted(reached),
                declarations=dict(Counter(n["status"] for n in nodes)), nodes=nodes,
                diagnostics=diagnostics, mir=fingerprint(data), production_correspondence="open")


def shared_sites(getters):
    """Match source sites only. Different specializations still require independent evidence."""
    sites = {}
    for getter in getters:
        for node in getter["nodes"]:
            if node["local"]:
                continue
            key = canonical([node["name"], node["source"], node.get("macro")])
            site = sites.setdefault(key, dict(name=node["name"], source=node["source"], instances={}))
            site["instances"].setdefault(getter["id"], []).append(node["id"])
    return [sites[k] for k in sorted(sites) if len(sites[k]["instances"]) > 1]


def check(out):
    pins = read(HERE / "pins.json")
    for path, h in pins["sources"].items():
        require(digest(ROOT / path) == h, "source changed: " + path)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2",
               CARGO_TARGET_DIR=str(out / "target"))
    for name in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(name, None)
    charon = Path(env["AENEAS_HOME"]).expanduser().resolve() / "charon"
    version = subprocess.check_output([charon, "version"], env=env, text=True).strip()
    require(version == pins["charon"], "wrong Charon")
    out.mkdir(parents=True)
    crate = out / "crate"
    imports, graph, trees = resolve(crate, env, pins)
    (crate / "Cargo.toml").write_text((HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"'))
    (crate / "host.rs").write_text(wrappers(imports))
    require(digest(crate / "host.rs") == pins["wrapper"], "wrapper changed")
    index = {entry["id"]: entry for entry in imports}
    getters = []
    for key in GETTERS:
        root = key.replace(".", "")
        llbc = out / (root + ".llbc")
        log = out / (root + ".log")
        args = [charon, "cargo", "--monomorphize", "--start-from", "crate::" + root,
                "--opaque", "soroban_env_host::host::error",
                *(arg for item in INCLUDE for arg in ("--include", item)),
                "--dest-file", llbc, "--", "--locked", "--lib"]
        with log.open("w") as stream:
            subprocess.run(args, cwd=crate, env=env, timeout=900, check=True,
                           stdout=stream, stderr=subprocess.STDOUT)
        diagnostics = [s for s in log.read_text().splitlines() if s.startswith(("warning:", "error:"))]
        row = inspect(read(llbc), index[key], diagnostics)
        require(sha(canonical(row)) == pins["getters"][key], f"changed extraction for {key}")
        getters.append(row)
    for name in ("soroban-env-host", "soroban-env-common"):
        verify_tree(*trees[name, VERSION])
    report = dict(format="srbl-ledger-family-v1", status="dependency_inventory_only",
                  first_target="x.3", production_import_equivalence="open",
                  imports=imports, getters=getters, shared_sites=shared_sites(getters),
                  graph=graph, pins=pins)
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return {row["id"]: row["declarations"] for row in getters}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
