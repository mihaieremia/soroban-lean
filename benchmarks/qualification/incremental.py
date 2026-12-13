"""Check selective cache reuse after a frozen edit in the multi-crate project."""
import argparse
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from benchmarks.qualification import prepare, score
from srbl_core.execution import require
from srbl_core.hybrid import _comparison, _receipt
from srbl_core.stages import _execute


def verify(workspace, folder, previous, jobs):
    cli = [os.environ["SRBL_BIN"]] if os.environ.get("SRBL_BIN") else [sys.executable, str(score.ROOT / "cli/srbl.py")]
    cmd = [*cli, "run", "--workspace", workspace / "contract", "--spec", workspace / "spec.json",
           "--mode", "offline", "--require-coverage", "--jobs", str(jobs), "--json", "--out", folder]
    if previous:
        cmd.extend(["--previous", previous])
    with folder.with_suffix(".log").open("xb") as log:
        code = _execute(cmd, score.ROOT, log, 1800)
    report = _receipt(folder)
    require(report["exit_code"] == code == 1, "expected the deliberately false property to be refuted")
    return report


def check(project, before, clean, warm):
    require(_comparison(clean) == _comparison(warm), "incremental obligations differ from clean ones")
    require(before["inputs"]["sources"] != clean["inputs"]["sources"], "no source change observed")
    warm_rows = score.source.index(warm["obligations"])
    original = score.source.index(before["obligations"])
    change = project["change"]
    reused, refreshed = [], []
    for case in project["cases"]:
        key = case["id"]
        row = warm_rows[key]
        for receipt in (row, original[key]):
            require(receipt["status"] == {"Proven": "proved", "Refuted": "refuted"}[case["expected"]]
                    and receipt["replay"] == "passed", f"missing replay for {key}")
        cached = row["checks"][0].get("candidate_origin") == "previous"
        if case["endpoint"] == change["endpoint"] and case["package"] == change["package"]:
            require(not cached and row["dependencies_sha256"] != original[key]["dependencies_sha256"],
                    "stale proof after edit")
            refreshed.append(key)
        elif case["package"] != change["package"] and case["expected"] == "Proven":
            require(cached, "no candidate reuse in the untouched crate")
            reused.append(key)
    require(refreshed and reused, "incomplete incremental control")
    return dict(refreshed=refreshed, reused=reused, before=before["sha256"],
                clean=clean["sha256"], warm=warm["sha256"])


def run(out, jobs):
    project, = [p for p in prepare.manifest()["projects"] if p.get("change")]
    out.mkdir(parents=True)
    workspace = out / "input"
    prepare.materialize(workspace, project)
    change = project["change"]
    before = verify(workspace, out / "first", None, jobs)
    source = workspace / project["packages"][change["package"]]["source"]
    text = source.read_text()
    require(text.count(change["before"]) == 1, "ambiguous source edit")
    source.write_text(text.replace(change["before"], change["after"]))
    clean = verify(workspace, out / "clean", None, jobs)
    warm = verify(workspace, out / "warm", out / "first", jobs)
    result = check(project, before, clean, warm)
    score.save(out / "comparison.json", result)
    print(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    os.environ.update(CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1",
                      SRBL_HOME=str(score.ROOT))
    os.environ.pop("CARGO_TARGET_DIR", None)
    run(args.out.resolve(), args.jobs)
