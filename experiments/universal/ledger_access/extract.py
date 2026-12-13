"""Re-extract and check the production ledger footprint decision offline."""
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "replay"))
sys.path.insert(0, str(HERE.parent / "family"))
from inventory import HOST, VERSION, read, require, resolve, verify_tree
from check import dependencies, fingerprint, walk

# Production roots with a data-footprint path, not the instance-only calls.
IMPORTS = ("l.0", "l.1", "l.2", "l._", "l.7", "l.f")
INCLUDES = ("soroban_env_host::storage", "soroban_env_host::host::data_helper",
            "soroban_env_host::host::error::{_}::from", "soroban_env_common::error", "soroban_env_common::val",
            "core::result", "core::convert", "core::ops::try_trait",
            "stellar_xdr::generated::sc_error_type::ScErrorType", "stellar_xdr::generated::sc_error_code::ScErrorCode")


def wrappers(entries):
    code = "use soroban_env_host::*;\n"
    for entry in entries:
        args = ", ".join(f'{a["name"]}: {a["type"]}' for a in entry["args"])
        values = ", ".join(a["name"] for a in entry["args"])
        code += f"""pub fn {entry['name']}(host: &Host, caller: &mut VmCaller<Host>, {args}) -> Result<{entry['return']}, HostError> {{
    VmCallerEnv::{entry['name']}(host, caller, {values})
}}
"""
    return code


def extract(out, crate, env, charon, entries):
    (crate / "Cargo.toml").write_text((HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"'))
    (crate / "host.rs").write_text(wrappers(entries))
    includes = [*INCLUDES, *["soroban_env_host::host::{_}::" + item["name"] for item in entries]]
    llbc = out / "storage.llbc"
    args = [charon, "cargo", "--monomorphize",
            *(arg for item in includes for arg in ("--include", item)),
            "--dest-file", llbc, "--", "--locked", "--lib"]
    with (out / "storage.log").open("w") as stream:
        subprocess.run(args, cwd=crate, env=env, timeout=900, check=True,
                       stdout=stream, stderr=subprocess.STDOUT)
    return read(llbc)


def fresh(out, pins):
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="1", CARGO_TARGET_DIR=str(out / "target"))
    for name in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(name, None)
    charon = Path(env["AENEAS_HOME"]).expanduser().resolve() / "charon"
    version = subprocess.check_output([charon, "version"], env=env, text=True).strip()
    require(version == pins["charon"], "wrong Charon")
    crate = out / "crate"
    imports, graph, trees = resolve(crate, env, pins)
    index = {entry["id"]: entry for entry in imports}
    entries = [index[key] for key in IMPORTS]
    doc = extract(out, crate, env, charon, entries)
    for name in ("soroban-env-host", "soroban-env-common"):
        verify_tree(*trees[name, VERSION])
    return doc, entries, graph


def inspect(doc, entries):
    from project import ENTRY, LOOKUP, BODIES
    tr = doc["translated"]
    globals_by_id = {g["def_id"]: [y["Fun"] for y in walk(g["value"]) if "Fun" in y]
                     for g in tr["global_decls"] if g}
    files = {f["id"]: f for f in tr["files"] if f}
    nodes = []
    for i, f in enumerate(tr["fun_decls"]):
        require(f and f["def_id"] == i, "missing or misindexed function")
        meta = f["item_meta"]
        span = meta["span"]["Untagged"]["data"]
        file = files[span["file_id"]]
        name = "::".join(p["Ident"][0] for p in meta["name"] if "Ident" in p)
        body = f["body"]
        status = "opaque" if body == "Opaque" else next(iter(body)).lower()
        nodes.append(dict(id=i, name=name, local=meta["is_local"], file=file["name"]["Local"],
                          line=span["beg"]["line"], status=status, **dependencies(body, globals_by_id)))

    def closure(root):
        seen = set()
        todo = [root]
        while todo:
            i = todo.pop()
            if i not in seen:
                require(0 <= i < len(nodes), "dangling function")
                seen.add(i)
                for key in ("calls", "drops", "initializers"):
                    todo.extend(nodes[i][key])
        return seen

    require(nodes[ENTRY]["name"] == "soroban_env_host::storage::enforce_access" and
            nodes[ENTRY]["file"].endswith(f"/soroban-env-host-{VERSION}/src/storage.rs") and
            nodes[ENTRY]["line"] == 134, "unexpected access method")
    require(nodes[LOOKUP]["name"] == "soroban_env_host::host::metered_map::get" and
            nodes[LOOKUP]["status"] == "opaque", "unexpected lookup boundary")
    require(all(nodes[i]["status"] == "structured" and not nodes[i]["local"] and not nodes[i]["unresolved"]
                for i in BODIES), "missing or unresolved decision body")
    require(closure(ENTRY) == BODIES | {LOOKUP}, "changed decision closure")
    roots = []
    for entry in entries:
        local, = [n for n in nodes if n["local"] and n["name"] == "srbl_host30::" + entry["name"]]
        root, = local["calls"]
        method = nodes[root]
        require(method["name"] == "soroban_env_host::host::" + entry["name"]
                and method["file"].endswith(f"/soroban-env-host-{VERSION}/src/host.rs")
                and not method["local"] and method["status"] == "structured", "wrong ledger root")
        reached = closure(root)
        require(ENTRY in reached, "no footprint path for " + entry["name"])
        roots.append(dict(id=entry["id"], name=entry["name"], root=root, reachable=sorted(reached),
                          unresolved=[i for i in sorted(reached) if nodes[i]["unresolved"]],
                          opaque=[i for i in sorted(reached) if nodes[i]["status"] == "opaque"],
                          production_correspondence="open"))
    return dict(roots=roots, nodes=nodes, decision=ENTRY, lookup=LOOKUP)
