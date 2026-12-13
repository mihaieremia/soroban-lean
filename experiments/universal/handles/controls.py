"""Replay a corrupt drop register and a corrupt increment in isolation."""
import json
from pathlib import Path
import sys
import tempfile

from check import HERE, mir, read_pins, run, sha, statements
from project import body, emit, ops, require


def main(out):
    data = json.loads((out / "handles.llbc").read_text())
    pins = read_pins()
    require(mir(data) == pins["mir"], "LLBC baseline")
    d = data["translated"]
    _, good = emit(d)
    require(sha(good.encode()) == pins["projection"], "projection baseline")
    ops(body(d, 11))[-2]["Drop"]["place"]["kind"]["Local"] = 1
    try:
        emit(d)
    except ValueError as exc:
        require(str(exc) == "wrong Host drop", "unrelated projection failure")
    else:
        raise ValueError("accepted wrong Host drop")
    bad = good.replace("stored := n + 1", "stored := n + 2")
    require(bad != good, "mutation missed")
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        base = Path(tmp)
        for label, src in (("good", good), ("bad", bad)):
            folder = base / label
            folder.mkdir()
            (folder / "Lifetime.lean").write_text(src)
            run(["lake", "env", "lean", f"--root={folder}", "-o", folder / "Lifetime.olean",
                 folder / "Lifetime.lean"], LEAN_PATH=str(folder))
            try:
                log = run(["lake", "env", "lean", f"--root={HERE}", HERE / "Balance.lean"],
                          LEAN_PATH=str(folder))
            except RuntimeError as exc:
                require(label == "bad" and "HostHandles.clone_live" in str(exc),
                        "unrelated Lean failure")
            else:
                require(label == "good" and statements(log) == pins["Balance"], "bad replay")
    print("wrong Host drop rejected by projection, increment by two rejected by Lean")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
