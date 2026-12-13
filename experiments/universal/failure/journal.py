"""Fresh standalone extraction of InternalEventsBuffer::rollback."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from check import HERE, HOST, ROOT, digest, mir_digest, require, statements
from project import name


def project(data):
    d = data["translated"]
    f, = [f for f in d["fun_decls"] if f and isinstance(f["body"], dict)]
    meta = f["item_meta"]
    span = meta["span"]["Untagged"]["data"]
    src = d["files"][span["file_id"]]
    require(name(f) == 'soroban_env_host::events::internal::rollback' and not meta["is_local"]
            and src["name"]["Local"].endswith("/soroban-env-host-30.0.1/src/events/internal.rs")
            and span["beg"]["line"] == 197, "wrong rollback body")

    def statements(block):
        return [s["kind"] for s in block["statements"]
                if not any(k in s["kind"] for k in ("StorageLive", "StorageDead"))]

    def names(steps):
        return [name(d["fun_decls"][s["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]])
                for s in steps if "Call" in s]

    def variant(adt):
        t, i, _ = adt
        return d["type_decls"][t["id"]]["kind"]["Enum"][i]["name"]

    outer = statements(f["body"]["Structured"]["body"])
    require(names(outer) == ["alloc::vec::deref_mut", "core::slice::iter_mut",
                            "core::iter::traits::iterator::Iterator::skip",
                            "core::iter::traits::collect::into_iter"], "unexpected iteration")
    mark, source = outer[4]["Assign"]
    skip = outer[5]["Call"]["call"]
    require(source["Use"][0]["Copy"][0]["kind"] == {"Local": 2}
            and skip["args"][1]["Move"]["kind"] == mark["kind"], "wrong rollback mark")
    loop = statements(outer[8]["Loop"])
    require(names(loop) == ["core::iter::adapters::skip::next"]
            and loop[-1] == {"Continue": 0}, "unexpected iterator")
    switch = loop[3]["Switch"]
    require(switch["data"]["scrutinee"]["Discriminant"]["kind"] == loop[2]["Call"]["dest"]["kind"]
            and switch["data"]["fallback"] is None, "wrong loop condition")
    arms = {}
    for value, i in switch["data"]["branches"]:
        ty, tag = value["Value"][1][0]["Discriminant"]
        arms[variant((ty, tag, None))] = statements(switch["branches"][i])
    require(arms == {"None": [{"Break": 0}], "Some": []}, "wrong exhaustion behavior")
    entry, read = loop[4]["Assign"]
    elem, member = read["Use"][0]["Move"]["kind"]["Projection"]
    require(elem["kind"] == loop[2]["Call"]["dest"]["kind"] and member == {"Field": [1, 0]},
            "wrong event element")
    flag, rhs = loop[5]["Assign"]
    status = variant(rhs["Aggregate"][0]["Adt"])
    require(status in ("FromSuccessfulCall", "FromFailedCall"), "unknown event status")
    target, value = loop[6]["Assign"]
    ref, field = target["kind"]["Projection"]
    ptr, deref = ref["kind"]["Projection"]
    require(field == {"Field": [None, 1]} and deref == "Deref" and ptr["kind"] == entry["kind"]
            and value["Use"][0]["Move"]["kind"] == flag["kind"], "wrong event write")
    result, output = outer[-2]["Assign"]
    require(result["kind"] == {"Local": 0} and variant(output["Aggregate"][0]["Adt"]) == "Ok"
            and outer[-1] == "Return", "wrong exit")
    flag = "true" if status == "FromSuccessfulCall" else "false"
    return f"""import EventLoop
namespace Failure.Journal
def rollback {{α : Type}} (mark : Nat) (xs : List (α × Bool)) := execute {flag} mark xs
end Failure.Journal
"""


def sources():
    files = [HERE / name for name in ("host.rs", "EventLoop.lean", "Journal.lean", "pins.json")]
    files += [HOST / "host.lock", HOST / "Cargo.toml", ROOT / "SorobanLean/Host/Events.lean"]
    return {str(p.relative_to(ROOT)): digest(p) for p in files}


def check(out):
    pins = json.loads((HERE / "journal-pins.json").read_text())
    tools = json.loads((HERE / "pins.json").read_text())
    require(sources() == pins["sources"], "inputs changed")
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2",
               CARGO_TARGET_DIR=str(out / "target"), LEAN_NUM_THREADS="2")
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
    require(run("charon", [tool, "version"]).strip() == tools["charon"], "Charon changed")
    manifest = (HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\nname = "srbl_failure"\npath = "host.rs"')
    (out / "Cargo.toml").write_text(manifest)
    shutil.copyfile(HERE / "host.rs", out / "host.rs")
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")
    raw = out / "rollback3.llbc"
    run("extract", [tool, "cargo", "--preset=aeneas", "--start-from",
                    "soroban_env_host::events::internal::_::rollback",
                    "--include", "soroban_env_host::events::internal", "--dest-file", raw,
                    "--", "--locked", "--lib"])
    data = json.loads(raw.read_text())
    require(mir_digest(data) == pins["mir"], "rollback MIR changed")
    generated = out / "EventProjection.lean"
    generated.write_text(project(data))
    require(digest(generated) == pins["generated"], "projection changed")
    run("build", ["lake", "build", "SorobanLean.Host.Events", "SorobanLean.ProofAudit"], ROOT)
    env["LEAN_PATH"] = str(out)
    for name in ("EventLoop", "EventProjection", "Journal"):
        src = out if name == "EventProjection" else HERE
        log = run(name, ["lake", "env", "lean", "--root=" + str(src),
                         "-o", out / (name + ".olean"), src / (name + ".lean")], ROOT / "aeneas-bridge")
    require(statements(log) == pins["statements"], "theorems changed")
    require(digest(generated) == pins["generated"] and sources() == pins["sources"], "inputs changed")
    report = dict(format="srbl-event-rollback-v1", status="conditional", pins=pins,
                  production_import_equivalence="open",
                  assumptions=["Trusted Charon and LLBC loop projection for pinned source.",
                               "Assumes ordinary mutable iterator semantics over a skipped suffix.",
                               "Excludes triggering rollback, storage, authorization and memory refunds."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
