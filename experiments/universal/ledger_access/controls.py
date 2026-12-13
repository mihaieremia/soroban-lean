"""Recompute the evidence graph and reject mutations without changing the replay."""
import argparse
from pathlib import Path

from replay_access import (HERE, digest, fingerprint, inspect, lower, read, require,
                           sha, sources, statements)
from extract import IMPORTS, walk
from project import ENTRY, LOOKUP


def rejects(test, expected):
    try:
        test()
    except ValueError as exc:
        require(expected in str(exc), f"unexpected rejection: {exc}")
        return
    raise ValueError(f"control accepted: {expected}")


def requests(doc, graph):
    """Trace statically named access arguments to all copies of their constructors."""
    helpers = {121: ("prepare_read_only_access", 0), 147: ("put_opt_helper", 1)}
    for fn, (method, variant) in helpers.items():
        require(graph["nodes"][fn]["name"] == "soroban_env_host::storage::" + method,
                "changed request source")
        body = doc["translated"]["fun_decls"][fn]["body"]
        writes = {}
        for node in walk(body):
            if "Assign" in node:
                place, value = node["Assign"]
                if "Local" in place["kind"]:
                    writes.setdefault(place["kind"]["Local"], []).append(value)
        args = [node["call"]["args"][2] for node in walk(body)
                if "call" in node and node["call"]["func"]["Regular"]["kind"] == {"Fun": ENTRY}]
        require(args, "missing footprint check")
        for arg in args:
            for copy in writes[arg["Move"]["kind"]["Local"]]:
                src = copy["Use"][0]["Copy"][0]["kind"]["Local"]
                for literal in writes[src]:
                    ty, fields = literal["Aggregate"]
                    require(not fields and ty["Adt"][0]["id"] == 150 and ty["Adt"][1] == variant,
                            "wrong request constructor")
    for root in graph["roots"]:
        reads = root["id"] != "l.2"
        writes = root["id"] in ("l.2", "l._")
        require((121 in root["reachable"]) == reads and (147 in root["reachable"]) == writes,
                "unexpected footprint dependency")


def check(run):
    pins = read(HERE / "pins.json")
    report = read(run / "report.json")
    require(report["pins"] == pins and sources() == pins["sources"], "pin mismatch")
    require(report["production_import_equivalence"] == "open" and report["status"] == "conditional",
            "overstated coverage")
    doc = read(run / "storage.llbc")
    require(fingerprint(doc) == pins["mir"] and digest(run / "crate/host.rs") == pins["wrapper"],
            "changed production input")
    require(statements((run / "AccessProof.log").read_text()) == pins["statements"], "statement mismatch")
    code, paths = lower(doc)
    require(sha(code.encode()) == digest(run / "LedgerAccess.lean") == pins["generated"]
            and report["paths"] == paths, "changed generated code or projection")
    entries = [dict(id=i, name=n) for i, n in zip(IMPORTS, (
        "has_contract_data", "get_contract_data", "del_contract_data", "put_contract_data",
        "extend_contract_data_ttl", "extend_contract_data_ttl_v2"), strict=True)]
    require(inspect(doc, entries) == report["dependencies"], "wrong dependency graph")
    requests(doc, report["dependencies"])
    functions = doc["translated"]["fun_decls"]
    write = next(n["Aggregate"][0]["Adt"] for n in walk(functions[147]["body"])
                 if "Aggregate" in n and n["Aggregate"][0].get("Adt", [{}])[0].get("id") == 150)
    write[1] = 0
    rejects(lambda: requests(doc, report["dependencies"]), "wrong request constructor")
    write[1] = 1
    body = functions[ENTRY]["body"]
    functions[ENTRY]["body"] = "Opaque"
    rejects(lambda: inspect(doc, entries), "missing or unresolved decision body")
    functions[ENTRY]["body"] = body
    lookup, = [e["call"] for e in walk(body)
               if "call" in e and e["call"]["func"]["Regular"]["kind"] == {"Fun": LOOKUP}]
    args = lookup["args"]
    args[1], args[2] = args[2], args[1]
    rejects(lambda: lower(doc), "different lookup operands")
    args[1], args[2] = args[2], args[1]
    # Replace the first denial with a MissingValue error in the actual LLBC.
    codes = [e["Aggregate"][0]["Adt"] for e in walk(body)
             if "Aggregate" in e and e["Aggregate"][0]["Adt"][0]["id"] == 42]
    require(len(codes) == 2 and all(c[1] == 5 for c in codes), "unexpected error sites")
    codes[0][1] = 3
    require(fingerprint(doc) != pins["mir"], "MIR pin failed to detect a changed error")
    rejects(lambda: lower(doc), "wrong Storage/ExceededLimit payload")
    print("Recomputed graph and decision. Rejected wrong request, opaque body, wrong lookup operands and changed denial.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    check(parser.parse_args().run.resolve())
