#!/usr/bin/env bash
# Replay typed cells against a freshly built SDK 30 fixture.
set -euo pipefail
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1} CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-1}
unset CARGO_TARGET_DIR PYTHONPATH LEAN_PATH
mkdir "${1:?pass a fresh output directory}"
out=$(cd "$1" && pwd)
cd "$(dirname "$0")/../.."
mkdir -p "$out/contract/src"
cp experiments/strict/TypedCells.rs "$out/contract/src/lib.rs"
cp experiments/strict/Contract.toml "$out/contract/Cargo.toml"
cp experiments/strict/contract.lock "$out/contract/Cargo.lock"
python3 -B cli/srbl.py scan --workspace "$out/contract" --out "$out/scan" --json > "$out/scan.json"
PYTHONPATH=cli python3 -B - "$out" <<'PY'
import json
from pathlib import Path
import sys
from srbl_core.storage_binding import bind
from srbl_core.execution import require

out = Path(sys.argv[1])
scan = json.loads((out / "scan/report.json").read_text())
result = bind(scan, Path.cwd(), out / "proof")
expected = {
    "persistent": {"get", "put", "del"},
    "instance": {"loads", "saves"},
    "temporary": {"has", "set_book", "get_book"},
}
require(set(result["endpoints"]) == {"strict-registry::" + name for group in expected.values()
                                    for name in group}, "unexpected endpoint inventory")
for target, row in result["endpoints"].items():
    name = target.split("::")[1]
    require(row["status"] == "checked_under_model" and row["correspondence"] == "open"
            and row["replay"] == "passed" and row["level"] == "L2", f"{target}: {row['diagnostics']}")
    require(name in expected[row["binding"]["durability"]], "wrong storage class")
    law = "effect" if name in {"put", "del", "saves", "set_book"} else "lookup"
    for theorem in ("transition", law, "rollback"):
        require("StorageBinding." + theorem in row["statements"], "missing storage law")
    print(target, row["status"], row["operations"])
PY

# Share the compiler cache, while retaining independent extraction artifacts.
export CARGO_TARGET_DIR="$out/contract/target"
mkdir -p "$out/callbacks/src"
cp experiments/strict/CellActions.rs "$out/callbacks/src/lib.rs"
cp experiments/strict/Contract.toml "$out/callbacks/Cargo.toml"
cp experiments/strict/contract.lock "$out/callbacks/Cargo.lock"
python3 -B cli/srbl.py scan --workspace "$out/callbacks" --out "$out/callback_scan" --json > "$out/callback_scan.json"
PYTHONPATH=cli python3 -B - "$out" <<'PY'
import json
from pathlib import Path
import sys
from srbl_core.storage_binding import bind
from srbl_core.execution import require

out = Path(sys.argv[1])
scan = json.loads((out / "callback_scan/report.json").read_text())
result = bind(scan, Path.cwd(), out / "callback_proof")
expected = {
    "read": "lookup", "save": "effect", "renew": "deadline", "limited": "deadline",
    "conditional": "updated", "fill": "updated", "replace": "updated",
}
require(set(result["endpoints"]) == {"strict-registry::" + name for name in expected},
        "unexpected callback endpoint inventory")
for target, row in result["endpoints"].items():
    name = target.split("::")[1]
    require(row["status"] == "checked_under_model" and row["correspondence"] == "open"
            and row["replay"] == "passed" and row["level"] == "L2", f"{target}: {row['diagnostics']}")
    if name in {"save", "read"}:
        require(row["binding"]["helpers"] == ["store" if name == "save" else "load"], "lost helper")
    if expected[name] == "updated":
        callback = "replace" if name == "replace" else "default"
        require(row["binding"]["callback"] == callback, "wrong closure")
    for theorem in ("transition", expected[name], "rollback"):
        require("StorageBinding." + theorem in row["statements"], "missing callback or storage law")
    print(target, row["status"], row["operations"])
PY
