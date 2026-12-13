"""Recompute the comparator paths and mutate LLBC branches in memory."""
import argparse
from pathlib import Path

from replay_compare import (BASE, HERE, digest, extract, generate, inspect, read,
                            require, sha, sources, statements)
from controls import rejects
from project_compare import CLOSURE
from binary_loop import BINARY, branches


def mutations(doc, pins):
    funcs = doc["translated"]["fun_decls"]
    body = funcs[CLOSURE]["body"]
    funcs[CLOSURE]["body"] = "Opaque"
    rejects(lambda: inspect(doc), "missing body")
    funcs[CLOSURE]["body"] = body
    fields = [node["Field"] for node in extract.walk(funcs[353]["body"]) if "Field" in node]
    require(fields == [[None, i] for i in [0, 1, 2, 0, 1, 2]], "unexpected field projections")
    fields[1][1] = 2
    require(extract.fingerprint(doc) != pins["mir"], "MIR pin missed field change")
    rejects(lambda: generate(doc), "wrong comparison operand")
    fields[1][1] = 1

    get, = [node["call"] for node in extract.walk(funcs[BINARY]["body"])
            if "call" in node and node["call"]["func"]["Regular"]["kind"] == {"Fun": 346}]
    slot = get["args"][1]["Move"]["kind"]
    require(slot["Local"] == 23, "unexpected midpoint local")
    slot["Local"] = 5
    rejects(lambda: branches(doc), "wrong probe index")
    slot["Local"] = 23

    # Both preexisting and newly captured comparator errors must terminate
    # the loop via Ordering::Equal. Changing either must be detected.
    results = [n["Aggregate"][0]["Adt"] for n in extract.walk(body)
               if "Aggregate" in n and n["Aggregate"][0]["Adt"][0]["id"] == 286]
    require(len(results) == 2, "wrong closure return sites")
    for result in results:
        result[1] = 2
        rejects(lambda: generate(doc), "wrong error termination")
        result[1] = 1
    require(extract.fingerprint(doc) == pins["mir"], "unexpected input mutation")


def check(out):
    pins = read(HERE / "pins.json")
    report = read(out / "report.json")
    require(report["pins"] == pins and sources() == pins["sources"], "pin mismatch")
    require(report["status"] == "conditional" and report["production_import_equivalence"] == "open",
            "unexpected verdict")
    require(report["parent"] == read(out / "replay/report.json") and
            report["parent"]["pins"] == read(BASE / "search_pins.json"), "changed parent")
    doc = read(out / "storage.llbc")
    require(extract.fingerprint(doc) == pins["mir"] and inspect(doc) == report["origins"], "MIR drift")
    flow, paths, loop = generate(doc)
    require(report["paths"] == paths and report["loop"] == loop and
            sha(flow.encode()) == digest(out / "replay/CompareFlow.lean") == pins["generated"],
            "projection drift")
    require(statements((out / "replay/CompareProof.log").read_text()) == pins["statements"],
            "statement drift")
    mutations(doc, pins)
    print("Recomputed 272 comparator and four search branches. Five LLBC mutations rejected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    check(parser.parse_args().out.resolve())
