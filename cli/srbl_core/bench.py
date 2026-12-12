"""Re-run the three property adapters from the matching trusted checkout."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from zipfile import ZipFile

from .demo import new_run, offline
from .execution import CheckError, require, write_json

ADAPTERS = {"stellar-increment": "increment", "oz-capped": "capped", "script3-governor": "governor"}


def attempt(case, panel, cache, out, pins):
    key = case["id"]
    folder = panel.parent / "external" / ADAPTERS[key]
    dest = out / key
    row = dict(id=key, endpoint=case["endpoint"], revision=case["revision"], status="blocked",
               review="required", exports=None, log=key + ".log")
    start = time.monotonic()
    try:
        for path, digest in pins.items():
            if path.startswith(folder.name + "/"):
                require(sha256((folder.parent / path).read_bytes()).hexdigest() == digest,
                        f"adapter differs from wheel: {path}")
        with (out / row["log"]).open("w") as log:
            run = subprocess.run([sys.executable, "-I", folder / "run.py", "--panel", cache, "--out", dest],
                                 stdout=log, stderr=subprocess.STDOUT, timeout=1800)
        row["exit"] = run.returncode
        require(run.returncode == 0, "adapter failed, inspect log")
        summary = dest / "summary.json"
        data = json.loads(summary.read_bytes())
        identity = data.get("case", data)
        require(identity["id"] == key and identity["revision"] == case["revision"]
                and data["status"] == "checked" and data["wasm_test"] == "passed"
                and data["extracted_source"] == "proved_under_assumptions" and data["theorems"]
                and data["wasm_sha256"] == case["wasm_sha256"][case["package"].replace("-", "_") + ".wasm"],
                "incomplete or inconsistent proof package")
        scan = json.loads((dest / "scan.json").read_bytes())
        exports = scan["packages"][case["package"]]["endpoints"] if "packages" in scan else scan["endpoints"]
        names = [entry["name"] for entry in exports]
        require(names.count(case["endpoint"]) == 1, "missing or ambiguous endpoint")
        row.update(status="checked", exports=len(names), excluded=sorted(set(names) - {case["endpoint"]}),
                   summary=key + "/summary.json", summary_sha256=sha256(summary.read_bytes()).hexdigest(),
                   assumptions=data.get("subject", data)["assumptions"],
                   **{k: data[k] for k in ("theorems", "extracted_source", "wasm_sha256", "wasm_test")})
    except (OSError, ValueError, KeyError, TypeError, CheckError, subprocess.TimeoutExpired) as exc:
        row["error"] = str(exc)
    row["seconds"] = round(time.monotonic() - start, 3)
    return row


def bench(args):
    offline()
    panel = args.panel.resolve()
    with ZipFile(Path(__file__).with_name("examples.zip")) as z:
        locked = z.read("panel.lock.json")
        pins = json.loads(z.read("adapters.json"))
    require(panel.read_bytes() == locked, "use the original panel.lock.json from this wheel's checkout")
    os.environ["SRBL_BIN"] = str(Path(sys.executable).with_name("srbl"))
    out = new_run(args.out)
    rows = [attempt(case, panel, args.cache.resolve(), out, pins) for case in json.loads(locked)["cases"]]
    checked = sum(row["status"] == "checked" for row in rows)
    report = dict(format="srbl-panel-result-v1", panel_sha256=sha256(locked).hexdigest(),
                  attempted=len(rows), checked=checked, blocked=len(rows)-checked, reviewed=0,
                  independently_accepted=0, production="pending", rows=rows,
                  exit_code=3 if checked == len(rows) else 2)
    write_json(out / "scorecard.json", report)
    lines = ["# Local property checks", "", "| Property | Technical | Seconds | Evidence |",
             "|---|---|---:|---|"]
    for row in rows:
        path = row.get("summary", row["log"])
        lines.append(f"| {row['id']} | {row['status']} | {row['seconds']} | [details]({path}) |")
    lines += ["", f"Checked {checked}/{len(rows)} under assumptions. Independent review and production acceptance pending."]
    (out / "scorecard.md").write_text("\n".join(lines) + "\n")
    return dict(report, output=str(out))
