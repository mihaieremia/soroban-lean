"""Mutation checks for production-body and callback-dataflow validation."""
import argparse
import json
from pathlib import Path

from check import abstract, origins, projection
from project import walk


def reject(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError(f"mutation passed {f.__name__}")


def controls(out):
    original = json.loads((out / "failure.llbc").read_text())
    origins(original)
    f, = [f for f in original["translated"]["fun_decls"] if f and
          f["item_meta"]["name"][-1].get("Ident") == ["augment_err_result", 0]
          and isinstance(f["body"], dict)]
    f["body"] = "Opaque"
    reject(origins, original)
    code = (out / "Failure.lean").read_text()
    abstract(code)
    reject(abstract, code + "\naxiom bogus : False\n")
    reject(abstract, code + "\ntheorem bogus : False := by sorry\n")

    data = json.loads((out / "dispatch.llbc").read_text())
    projection(data)
    assignments = [node["Assign"] for node in walk(data) if "Assign" in node]
    # Replace the saved escalation trap with a different value.
    saved = [rhs["Use"][0]["Move"]["kind"] for place, rhs in assignments
                 if place["kind"] == {"Local": 0} and
                 rhs.get("Use", [{}])[0].get("Move", {}).get("kind") == {"Local": 68}]
    for value in saved:
        value["Local"] = 67
    reject(projection, data)
    for value in saved:
        value["Local"] = 68
    # Change the copied HostError field to the debug-info field.
    copied = next(rhs["Use"][0]["Copy"][0]["kind"]["Projection"][1]
                  for place, rhs in assignments if place["kind"] == {"Local": 96})
    copied["Field"][1] = 1
    reject(projection, data)
    copied["Field"][1] = 0
    projection(data)
    print("failure negative controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    controls(parser.parse_args().out)
