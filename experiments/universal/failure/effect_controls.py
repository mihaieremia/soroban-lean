"""Mutation checks for diagnostic and outer event loop projections."""
import argparse
import json
from pathlib import Path

from controls import reject
from project import require, walk
import diagnostics
import journal


def controls(diag, events):
    data = json.loads((diag / "diag.llbc").read_text())
    original = diagnostics.project(data)
    closure, = [f for f in data["translated"]["fun_decls"] if f and isinstance(f["body"], dict)
                and f["item_meta"]["span"]["Untagged"]["data"]["beg"]["line"] == 284
                and f["item_meta"]["name"][-1].get("Ident") == ["call_once", 0]]
    code, = [x["Assign"][1]["Use"][0]["Copy"][0] for x in walk(closure["body"])
             if "Assign" in x and x["Assign"][0]["kind"] == {"Local": 17}]
    field = code["kind"]["Projection"][0]["kind"]["Projection"][1]["Field"]
    field[1] = 2
    reject(diagnostics.project, data)
    field[1] = 1
    require(diagnostics.project(data) == original, "restored diagnostic payload differs")
    charge, = [f for f in data["translated"]["fun_decls"] if f and isinstance(f["body"], dict)
               and f["item_meta"]["span"]["Untagged"]["data"]["beg"]["line"] == 176
               and f["item_meta"]["name"][-1].get("Ident") == ["call_mut", 0]]
    status, = [x["Assign"][1]["Aggregate"][0]["Adt"] for x in walk(charge["body"])
               if "Assign" in x and x["Assign"][0]["kind"] == {"Local": 14}]
    status[1] = 0
    reject(diagnostics.project, data)

    data = json.loads((events / "rollback3.llbc").read_text())
    original = journal.project(data)
    body, = [f["body"]["Structured"]["body"] for f in data["translated"]["fun_decls"]
             if f and isinstance(f["body"], dict)]
    flag, = [x["Assign"][1]["Aggregate"][0]["Adt"] for x in walk(body)
             if "Assign" in x and x["Assign"][0]["kind"] == {"Local": 15}]
    flag[1] = 1
    require(journal.project(data) != original, "rollback status change hidden")
    flag[1] = 0
    target, = [x["Assign"][0]["kind"] for x in walk(body)
               if "Assign" in x and "Projection" in x["Assign"][0]["kind"]]
    target["Projection"][1]["Field"][1] = 0
    reject(journal.project, data)
    print("diagnostic and rollback negative controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("diagnostics", type=Path)
    parser.add_argument("events", type=Path)
    args = parser.parse_args()
    controls(args.diagnostics, args.events)
