"""Recompute the extended LLBC projection and test mutation sensitivity."""
import argparse
from pathlib import Path

from controls import check, rejects
from replay_metered import HERE, digest, fingerprint, project, read, require, sha, sources, types
from metered import BOUNDARIES, GET
from extract import walk


def inspect_metered(access, out):
    check(access)
    pins = read(HERE / "metered_pins.json")
    report = read(out / "report.json")
    require(report["pins"] == pins and sources() == pins["sources"], "metered inputs changed")
    require(report["parent"] == read(HERE / "pins.json") and report["status"] == "conditional" and
            report["production_import_equivalence"] == "open", "invalid coverage")
    require(report["boundaries"] == {str(k): v for k, v in BOUNDARIES.items()}, "boundary drift")
    require(types((out / "MeteredProof.log").read_text()) == pins["statements"], "type drift")
    doc = read(out / "storage.llbc")
    require(fingerprint(doc) == pins["mir"], "changed metered translation")
    program, paths = project(doc)
    require(sha(program.encode()) == digest(out / "MeteredLookup.lean") == pins["generated"]
            and paths == report["paths"], "changed metered projection")

    funcs = doc["translated"]["fun_decls"]
    # Change the extracted limb of the tuple's declared memory size.
    size, = [e["Integer"]["Unsigned"] for e in walk(funcs[421]["body"]) if "Integer" in e]
    require(size == ["U64", "16"], "wrong size origin")
    size[1] = "15"
    changed, _ = project(doc)
    require("pay 24 " in changed and sha(changed.encode()) != pins["generated"]
            and fingerprint(doc) != pins["mir"], "entry-size mutation not detected")
    size[1] = "16"

    # Charge a different cost dimension in the actual charge_access method.
    cost, = [n["Aggregate"][0]["Adt"] for n in walk(funcs[334]["body"])
             if "Aggregate" in n and n["Aggregate"][0]["Adt"][0]["id"] == 322]
    cost[1] = 1
    rejects(lambda: project(doc), "wrong access cost")
    cost[1] = 2

    # A missing get body must not silently fall back to the prior opaque projection.
    funcs[GET]["body"] = "Opaque"
    require(fingerprint(doc) != pins["mir"], "missing get still matches production LLBC")
    print("Recomputed all six lookup cases and twelve composed decisions. "
          "Detected changed memory size, cost dimension and missing get body.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--access", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    inspect_metered(args.access.resolve(), args.out.resolve())
