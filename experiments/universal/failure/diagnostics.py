"""Normal diagnostic-error flow projection. Not a complete host implementation."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from check import HERE, ROOT, check, digest, mir_digest, require, statements
from project import name, walk

INCLUDES = ("soroban_env_host::host::error", "soroban_env_host::host::_::with_debug_mode",
            "soroban_env_host::host::_::with_debug_mode_allowing_new_objects",
            "soroban_env_host::budget::_::with_shadow_mode",
            "soroban_env_host::events::diagnostic::_::record_err_diagnostics",
            "soroban_env_host::events::internal::_::record")


def project(data):
    d = data["translated"]

    def body(file, line, method):
        functions = []
        for f in filter(None, d["fun_decls"]):
            meta = f["item_meta"]
            if meta["name"][-1].get("Ident") != [method, 0] or meta["is_local"]:
                continue
            span = meta["span"]["Untagged"]["data"]
            src = d["files"][span["file_id"]]
            if (src["crate_name"] == "soroban_env_host" and span["beg"]["line"] == line
                    and src["name"]["Local"].endswith("/soroban-env-host-30.0.1/src/" + file)):
                functions.append(f["body"]["Structured"]["body"])
        block, = functions
        return block

    def calls(block):
        return [s["kind"]["Call"] for s in block["statements"] if "Call" in s["kind"]]

    def callee(c):
        k = c["call"]["func"]["Regular"]["kind"]
        return name(d["fun_decls"][k["Fun"]]).split("::")[-1] if "Fun" in k else "fn_once"

    def all_calls(block):
        for s in block["statements"]:
            k = s["kind"]
            if "Call" in k:
                yield callee(k["Call"])
            if "Switch" in k:
                for arm in k["Switch"]["branches"]:
                    yield from all_calls(arm)

    def verify(block, expected):
        require(list(all_calls(block)) == expected.split(), "unexpected diagnostic operations")

    def rhs(block, local):
        v, = [s["kind"]["Assign"][1] for s in block["statements"]
              if "Assign" in s["kind"] and s["kind"]["Assign"][0]["kind"] == {"Local": local}]
        return v

    def copied(block, local):
        return rhs(block, local)["Use"][0]["Copy"][0]["kind"]

    def switch(block, test):
        sw, = [s["kind"]["Switch"] for s in block["statements"] if "Switch" in s["kind"]
               and s["kind"]["Switch"]["data"]["scrutinee"].get("Discriminant", {}).get("kind") == test]
        return sw

    variants = {}
    for node in walk(d):
        pair = node.get("Value")
        if (isinstance(pair, list) and len(pair) == 2 and isinstance(pair[1], list)
                and pair[1] and isinstance(pair[1][0], dict) and "Discriminant" in pair[1][0]):
            ty, tag = pair[1][0]["Discriminant"]
            variants[pair[0]] = d["type_decls"][ty["id"]]["kind"]["Enum"][tag]["name"]

    def arms(sw):
        return {variants[k["Deduplicated"] if "Deduplicated" in k else k["Value"][0]]: sw["branches"][i]
                for k, i in sw["data"]["branches"]}

    main = body("host/error.rs", 282, "error")
    verify(main, "from with_debug_mode")
    first, gate = calls(main)
    require(copied(main, first["call"]["args"][0]["Move"]["kind"]["Local"]) == {"Local": 2}
            and first["dest"]["kind"] == rhs(main, 0)["Use"][0]["Move"]["kind"], "wrong initial error")
    closure = rhs(main, gate["call"]["args"][1]["Move"]["kind"]["Local"])["Aggregate"][1]
    require(rhs(main, closure[1]["Move"]["kind"]["Local"])["Ref"]["place"]["kind"] == {"Local": 2}
            and rhs(main, closure[4]["Move"]["kind"]["Local"])["Ref"]["place"]["kind"]
            == first["dest"]["kind"], "wrong captured input or destination")
    update = body("host/error.rs", 284, "call_once")
    verify(update, "deref try_borrow_mut deref_mut record_err_diagnostics maybe_get_debug_info")
    _, borrow, info = calls(update)
    sw = switch(update, borrow["dest"]["kind"])
    verify(arms(sw)["Ok"], "deref_mut record_err_diagnostics")
    verify(sw["branches"][sw["data"]["fallback"]], "")
    writes = [s["kind"]["Assign"] for s in update["statements"]
              if "Assign" in s["kind"] and "Projection" in s["kind"]["Assign"][0]["kind"]]
    (place, written), = writes
    base, op = place["kind"]["Projection"]
    src, field = rhs(update, base["kind"]["Local"])["Use"][0]["Read"]["kind"]["Projection"]
    require(op == "Deref" and src["kind"] == {"Local": 1} and field == {"Field": [None, 4]},
            "wrong host error write")
    adt, fields = rhs(update, written["Use"][0]["Move"]["kind"]["Local"])["Aggregate"]
    code, op = copied(update, fields[0]["Move"]["kind"]["Local"])["Projection"]
    src, field = code["kind"]["Projection"]
    require(name(d["type_decls"][adt["Adt"][0]["id"]]) == "soroban_env_host::host::error::HostError"
            and op == "Deref" and src["kind"] == {"Local": 1} and field == {"Field": [None, 1]}
            and fields[1]["Move"]["kind"] == info["dest"]["kind"], "wrong diagnostic result")

    verify(body("host.rs", 729, "with_debug_mode"), "with_debug_mode_allowing_new_objects")
    verify(body("host.rs", 695, "with_debug_mode_allowing_new_objects"),
           "deref try_borrow_or_err deref deref try_borrow_mut deref_mut budget_ref with_shadow_mode "
           "deref try_borrow_mut deref_mut")
    verify(body("budget.rs", 1426, "with_shadow_mode"), "with_mut_budget is_ok fn_once with_mut_budget")
    verify(body("budget.rs", 1433, "call_once"),
           "deref deref_mut deref check_budget_limit branch from_residual deref check_budget_limit")
    verify(body("budget.rs", 1444, "call_once"), "deref_mut")
    verify(body("events/diagnostic.rs", 62, "record_err_diagnostics"), "with_debug_mode")
    verify(body("events/internal.rs", 175, "record"), "call_mut branch from_residual with_debug_mode")
    verify(body("events/internal.rs", 189, "call_once"), "call_mut")

    build = []
    block = body("events/diagnostic.rs", 69, "call_once")
    stages = {"try_from_str": "symbol", "get_current_contract_id_opt_internal": "contract",
              "charge_bulk_init_cpy": "topics", "metered_slice_to_vec": "bytes", "try_from": "string",
              "metered_collect": "arguments", "metered_new": "allocation"}
    while True:
        seq = calls(block)
        if callee(seq[-1]) == "record":
            require(seq[-1]["dest"]["kind"] == {"Local": 0}, "unexpected record result")
            break
        op, test = seq[-2:]
        require(callee(test) == "branch" and op["dest"]["kind"] == test["call"]["args"][0]["Move"]["kind"],
                "unexpected status source")
        build.append("." + stages[callee(op)])
        branches = arms(switch(block, test["dest"]["kind"]))
        verify(branches["Break"], "from_residual")
        block = branches["Continue"]
    append = body("events/internal.rs", 176, "call_mut")
    verify(append, "charge_bulk_init_cpy branch from_residual push")
    cost, test, push = calls(append)
    require(cost["dest"]["kind"] == test["call"]["args"][0]["Move"]["kind"], "wrong charge test")
    verify(arms(switch(append, test["dest"]["kind"]))["Break"], "from_residual")
    pair = rhs(append, push["call"]["args"][1]["Move"]["kind"]["Local"])["Aggregate"][1]
    status, variant, _ = rhs(append, pair[1]["Move"]["kind"]["Local"])["Aggregate"][0]["Adt"]
    require(d["type_decls"][status["id"]]["kind"]["Enum"][variant]["name"] == "FromSuccessfulCall",
            "wrong initial event status")
    return f"""import Diagnostics
namespace Failure.Diagnostic
def build : List Stage := [{", ".join(build)}]
def push : List Stage := [.charge]
end Failure.Diagnostic
"""


def sources():
    return {f: digest(HERE / f) for f in ("pins.json", "check.py", "diagnostics.py",
                                         "Diagnostics.lean", "DiagnosticFacts.lean", "escalation.rs")}


def check_projection(out):
    dep = out / "prerequisite"
    check(dep)
    proof(out, dep)


def proof(out, dep):
    pins = json.loads((HERE / "diagnostic-pins.json").read_text())
    require(sources() == pins["sources"], "inputs changed")
    result = json.loads((dep / "report.json").read_text())
    require(result["pins"] == json.loads((HERE / "pins.json").read_text()), "wrong prerequisite")
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2",
               CARGO_TARGET_DIR=str(dep / "target"), LEAN_NUM_THREADS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)

    def run(label, args, cwd=out):
        log = out / (label + ".log")
        with log.open("w") as stream:
            subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                           check=True, timeout=1800)
        return log.read_text()

    tool = Path(os.environ["AENEAS_HOME"]).expanduser().resolve() / "charon"
    for filename in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(dep / "failure" / filename, out / filename)
    (out / "host.rs").write_text((HERE / "host.rs").read_text() + (HERE / "escalation.rs").read_text())
    raw = out / "diag.llbc"
    run("extract", [tool, "cargo", "--preset=aeneas",
                    *(x for n in INCLUDES for x in ("--include", n)),
                    "--dest-file", raw, "--", "--locked", "--lib"])
    data = json.loads(raw.read_text())
    require(mir_digest(data) == pins["mir"], "diagnostic MIR changed")
    generated = out / "DiagnosticProjection.lean"
    generated.write_text(project(data))
    require(digest(generated) == pins["generated"], "projection changed")
    env["LEAN_PATH"] = os.pathsep.join(map(str, (out, dep)))
    for name in ("Diagnostics", "DiagnosticProjection", "DiagnosticFacts"):
        src = out if name == "DiagnosticProjection" else HERE
        log = run(name, ["lake", "env", "lean", "--root=" + str(src),
                         "-o", out / (name + ".olean"), src / (name + ".lean")], ROOT / "aeneas-bridge")
    require(statements(log) == pins["statements"], "diagnostic theorem types changed")
    require(digest(generated) == pins["generated"] and sources() == pins["sources"], "inputs changed")
    report = dict(format="srbl-x3-diagnostic-v1", status="conditional", pins=pins,
                  production_import_equivalence="open",
                  assumptions=["Trusted Charon and normal LLBC control and payload projection.",
                               "HostError::from and maybe_get_debug_info use the prerequisite translation.",
                               "Debug and shadow gates, borrow effects and construction stages are adapters.",
                               "Tracks the explicit push only, not secondary events or the exact topic bytes."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["status"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    check_projection(parser.parse_args().out.resolve())
