"""Mutation checks against a finished dispatch replay, without modifying that replay."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, ROOT, check_marshal, digest, statements
from project import TARGET, name, registration, relative_roots, require


def rejected(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(f"{fn.__name__} accepted changed evidence")


def controls(out):
    pins = json.loads((HERE / "pins.json").read_text())
    require(json.loads((out / "report.json").read_text())["pins"] == pins, "stale dispatch report")
    data = json.loads((out / "registration.llbc").read_text())["translated"]
    registration(data)
    target, = [f for f in data["fun_decls"] if f and name(f) == TARGET]
    target["item_meta"]["name"][-1]["Ident"][0] = "get_ledger_timestamp"
    rejected(registration, data)
    data = json.loads((out / "relative.llbc").read_text())["translated"]
    for f in filter(None, data["fun_decls"]):
        if name(f).endswith("::absolute_to_relative"):
            f["body"] = "Opaque"
    rejected(relative_roots, data)
    lib = out / "marshal"
    data = json.loads((lib / "marshal.llbc").read_text())["translated"]
    check_marshal(data)
    for f in filter(None, data["fun_decls"]):
        if name(f).endswith("::marshal_from_self"):
            f["body"] = "Opaque"
    rejected(check_marshal, data)
    word = (out / "Word.log").read_text()
    rejected(statements, word + "\n" + word)
    original = lib / "Callback.lean"
    require(digest(original) == pins["generated"]["Callback"], "callback changed")
    with TemporaryDirectory() as tmp:
        base = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(base), LEAN_NUM_THREADS="2")

        def lean(module):
            return subprocess.run(["lake", "env", "lean", "--root=" + tmp,
                                   "-o", base / (module + ".olean"), base / (module + ".lean")],
                                  cwd=ROOT / "aeneas-bridge", env=env, text=True, timeout=180,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

        (base / "Order.lean").write_text((HERE / "Order.lean").read_text())
        for corrupt in (False, True):
            text = original.read_text()
            if corrupt:
                text = text.replace(".charge_budget, .get_ledger_sequence", ".get_ledger_sequence", 1)
            (base / "Callback.lean").write_text(text)
            require(lean("Callback").returncode == 0, "could not compile callback fixture")
            result = lean("Order")
            if corrupt:
                require(result.returncode == 1 and "Tactic `rfl` failed" in result.stdout,
                        "missing charge did not fail the Lean order proof")
            else:
                require(result.returncode == 0, "unmodified order failed")
    print("dispatch controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    controls(parser.parse_args().out.resolve())
