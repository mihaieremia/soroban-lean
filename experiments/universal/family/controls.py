"""Check the inventory against fresh LLBC and reject mismatched inputs in memory."""
import argparse
from copy import deepcopy
from pathlib import Path

from check import (GETTERS, HERE, canonical, inspect, read, require, sha,
                   shared_sites, wrappers)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(f"{fn.__name__} accepted changed evidence")


def verify(row, digest):
    require(sha(canonical(row)) == digest, "changed extraction")


def validate(base):
    report = read(base / "report.json")
    pins = read(HERE / "pins.json")
    require(report["pins"] == pins and report["status"] == "dependency_inventory_only",
            "wrong family report")
    require([g["id"] for g in report["getters"]] == list(GETTERS), "changed target order")
    require(report["shared_sites"] == shared_sites(report["getters"]), "changed shared sites")
    imports = report["imports"]
    require(sha(wrappers(imports).encode()) == pins["wrapper"], "wrong getter wrappers")
    index = {entry["id"]: entry for entry in imports}
    reject(wrappers, imports + [index["x.3"]])
    bad = deepcopy(imports)
    next(i for i in bad if i["id"] == "x.3")["return"] = "U64Val"
    reject(wrappers, bad)
    for row in report["getters"]:
        key = row["id"]
        root = key.replace(".", "")
        data = read(base / (root + ".llbc"))
        log = (base / (root + ".log")).read_text()
        diagnostics = [s for s in log.splitlines() if s.startswith(("warning:", "error:"))]
        require(row == inspect(data, index[key], diagnostics), "LLBC and report disagree")
        verify(row, pins["getters"][key])
        reject(verify, dict(row, production_correspondence="proved"), pins["getters"][key])
        if diagnostics:
            reject(verify, dict(row, diagnostics=[]), pins["getters"][key])

    data = read(base / "x3.llbc")
    reject(inspect, data, index["x.2"], [])
    nodes = report["getters"][0]["nodes"]
    for name in ("soroban_env_host::host::get_ledger_sequence",
                 "soroban_env_host::host::try_borrow_ledger", "core::cell::drop"):
        altered = deepcopy(data)
        node, = [n for n in nodes if n["name"] == name]
        altered["translated"]["fun_decls"][node["id"]]["body"] = "Opaque"
        reject(inspect, altered, index["x.3"], [])
    invalid = deepcopy(data)
    invalid["translated"]["fun_decls"][1]["item_meta"]["span"]["Untagged"]["data"]["beg"]["line"] += 1
    reject(inspect, invalid, index["x.3"], [])
    no_globals = deepcopy(data)
    no_globals["translated"]["global_decls"] = []
    reject(inspect, no_globals, index["x.3"], [])
    print("Ledger getter inventory and negative controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    validate(parser.parse_args().base.resolve())
