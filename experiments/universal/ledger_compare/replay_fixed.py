"""Fresh comparator replay extended through all fixed-payload MemCmp requests."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from replay_compare import HERE, ROOT, digest, extract, read, require, run, sha
from fixed_projection import generate_fixed
from negative import check
from controls import rejects


def sources():
    return {name: digest(HERE / name) for name in
            ("pins.json", "fixed_projection.py", "FixedProof.lean", "negative.py", "replay_fixed.py")}


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            data = json.loads(line.split(" ", 1)[1])
            require(data["name"] not in result, "duplicate theorem type")
            result[data["name"]] = sha(data["type"].encode())
    require(len(result) == 3, "missing fixed charge statements")
    return result


def prove(lean, flow):
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(lean))
    env.pop("LEAN_SRC_PATH", None)

    def compile(name, text, success=True):
        path = lean / (name + ".lean")
        path.write_text(text)
        log = lean / (name + ".log")
        args = ["lean", "--root=" + str(lean)]
        if success:
            args += ["-o", path.with_suffix(".olean")]
        with log.open("w") as stream:
            proc = subprocess.run([*args, path], cwd=ROOT, env=env, timeout=300,
                                  stdout=stream, stderr=subprocess.STDOUT)
        require(proc.returncode == (0 if success else 1), f"unexpected Lean exit in {log}")
        return log.read_text()

    proof = (HERE / "FixedProof.lean").read_text()
    for i, (old, new) in enumerate((("some 36", "some 32"), (".error e, result.2", ".error e, s"))):
        require(old in flow, "missing fixed control token")
        compile("FixedFlow", flow.replace(old, new, 1))
        log = compile(f"WrongFixed{i}", proof, False)
        require("error" in log and ("rfl" in log or "unsolved goals" in log), "wrong control rejection")
    compile("FixedFlow", flow)
    return statements(compile("FixedProof", proof))


def verify_extension(out):
    check(out)
    locks = read(HERE / "fixed_pins.json")
    require(sources() == locks["sources"], "changed fixed inputs")
    doc = read(out / "storage.llbc")
    require(extract.fingerprint(doc) == read(HERE / "pins.json")["mir"], "unexpected extraction")
    flow, paths = generate_fixed(doc)
    require(sha(flow.encode()) == locks["generated"], "changed fixed projection")
    funcs = doc["translated"]["fun_decls"]
    cost, = [v["Aggregate"][0]["Adt"] for v in extract.walk(funcs[407]["body"])
             if "Aggregate" in v and v["Aggregate"][0].get("Adt", [{}])[0].get("id") == 322]
    cost[1] = 2
    rejects(lambda: generate_fixed(doc), "wrong comparison charge")
    cost[1] = 3
    amount, = [v["Integer"]["Unsigned"] for v in extract.walk(funcs[501]["body"]) if "Integer" in v]
    require(amount == ["U64", "32"], "wrong account size")
    amount[1] = "31"
    rejects(lambda: generate_fixed(doc), "native layout exceeds declared size")
    require(prove(out / "replay", flow) == locks["statements"], "statement drift")
    require(sources() == locks["sources"] and digest(out / "replay/FixedFlow.lean") == locks["generated"],
            "fixed evidence changed")
    result = dict(format="srbl-ledger-fixed-comparisons-v1", status="conditional",
                  production_import_equivalence="open", paths=paths, pins=locks,
                  parent=read(HERE / "pins.json"),
                  assumptions=["Trusted compiler, Charon, pinned layouts and specialized execution.",
                               "Derived ordinal comparisons and ScVal comparison supplied.",
                               "Budget charge transition supplied. All enclosing memory and effect duties remain."])
    (out / "fixed.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("access", "metered", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    run(args.access.resolve(), args.metered.resolve(), args.out.resolve())
    print(verify_extension(args.out.resolve()))
