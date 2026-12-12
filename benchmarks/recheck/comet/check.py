"""Regenerate and check the Comet getter from the installed wheel environment."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / "examples/fee-split/lean"
LOCK = json.loads((HERE / "subject.json").read_bytes())
DISPATCH = "contracts::c_pool::comet::__get_swap_fee::invoke_raw"
GETTER = "c_pool.comet.CometPoolContract.get_swap_fee"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def statement(log):
    rows = [json.loads(line.split(" ", 1)[1]) for line in log.splitlines()
            if line.startswith("SRBL_THEOREM_TYPE ")]
    require(len(rows) == 1 and rows[0]["name"] == LOCK["theorem"], "wrong getter theorem")
    value = sha256(rows[0]["type"].encode()).hexdigest()
    require(value == LOCK["statement_sha256"], "getter statement changed")
    return value


def extract(out, cli):
    from srbl_core.scan import scan_endpoint, scan_ethnum_compatibility, scan_extract

    project = out / "source"
    override, change = scan_ethnum_compatibility(project, out / "compat", 300)
    require({k: v for k, v in change.items() if k != "path"} == LOCK["extraction_override"],
            "unrecognized extraction override")
    attempt, functions = scan_extract("native", project, out / "linked", 600,
                                      ["--locked", "--package", LOCK["package"], "--lib", *override],
                                      start_from=DISPATCH)
    save(out / "attempt.json", attempt)
    require(attempt["status"] == "generated", "targeted extraction failed, see attempt.json")
    link, failure = scan_endpoint(LOCK["endpoint"], functions, "native")
    require(link and not failure and link["dispatchers"] == [DISPATCH]
            and link["file"] == "contracts/src/c_pool/comet.rs" and link["line"] == 261
            and link["lean"] == ["contracts." + GETTER]
            and not link["unresolved_calls"] and not link["missing_function_ids"], "unexpected getter dispatch")
    wasm = project / "target/wasm32-unknown-unknown/optimized/comet.wasm"
    discovery = json.loads(subprocess.check_output(
        [cli, "discover", "--wasm", wasm, "--rust-inventory", attempt["inventory"], "--json"]))
    save(out / "discovery.json", discovery)
    endpoint, = [e for e in discovery["endpoints"] if e["name"] == LOCK["endpoint"]]
    require(endpoint["inputs"] == [] and endpoint["outputs"] == ["i128"], "unexpected getter ABI")
    graph = discovery["static_calls"][LOCK["endpoint"]]
    require(any(f["path"] == "contracts::c_pool::metadata::read_swap_fee" and f["body_available"]
                for f in graph["reachable_static_functions"]), "missing storage helper")
    return link


def declaration(path, name):
    hits = re.findall(r"^(?:def|inductive)\s+" + re.escape(name) + r"(?=\s).*?(?=\n\n)",
                      path.read_text(), re.M | re.S)
    require(len(hits) == 1, f"missing or ambiguous extraction of {name}")
    return hits[0]


def prove(out):
    generated = out / "linked/EndpointScan"
    keys = declaration(generated / "Types.lean", "c_pool.storage_types.DataKey")
    body = "\n\n".join(declaration(generated / "Funs.lean", name)
                       for name in ("c_pool.metadata.read_swap_fee", GETTER))
    (out / "slice.txt").write_text(keys + "\n\n" + body)
    require(digest(out / "slice.txt") == LOCK["slice_sha256"], "generated declarations changed")
    bindings = HERE / "Bindings.lean.in"
    require(digest(bindings) == LOCK["bindings_sha256"], "getter bindings changed")
    template = bindings.read_text().replace("-- KEYS", keys)
    require(template.count("-- EXTRACTED") == 2, "expected result and state interpretations")
    for name in ("Trial", "Wrong"):
        source = out / f"{name}.lean"
        selected = body if name == "Trial" else body.replace("DataKey.SwapFee", "DataKey.TotalShares")
        source.write_text(template.replace("-- EXTRACTED", selected))
        log = out / f"{name}.log"
        with log.open("w") as stream:
            run = subprocess.run(["lake", "env", "lean", "--root", out, source], cwd=LEAN,
                                 stdout=stream, stderr=subprocess.STDOUT, timeout=300)
        if name == "Trial":
            require(run.returncode == 0 and "Trial:" in log.read_text(), "getter proof failed, see Trial.log")
            locked = statement(log.read_text())
        else:
            require(run.returncode == 1 and "unsolved goals" in log.read_text(), "wrong-key control failed")
    return locked


def main(out, cli):
    require(digest(out / "source.tar") == LOCK["archive_sha256"], "unexpected Comet revision")
    source = out / "source"
    require(digest(source / "Cargo.lock") == LOCK["cargo_lock_sha256"], "Cargo.lock changed")
    with tarfile.open(out / "source.tar") as archive:
        for member in archive:
            if member.isfile():
                require((source / member.name).read_bytes() == archive.extractfile(member).read(),
                        f"source changed: {member.name}")
    for name, expected in LOCK["artifact_sha256"].items():
        require(digest(source / "target/wasm32-unknown-unknown/optimized" / name) == expected, "Wasm changed")
    require("test test::test_factory ... ok" in (out / "test.log").read_text(), "factory observation missing")
    root = extract(out, cli)
    checked = prove(out)
    result = dict(format="srbl-comet-trial-v1", subject=LOCK, root=root, statement=checked,
                  extracted_source="proved_under_assumptions", wasm_test="passed",
                  wasm_export="open", wrong_key="rejected", review="required")
    result["files"] = {p.name: digest(p) for p in out.iterdir() if p.is_file() and p.name != "summary.json"}
    save(out / "summary.json", result)
    print(out / "summary.json")


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
