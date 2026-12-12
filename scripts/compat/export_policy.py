"""Recheck the installed export gate, including the original supplied bytes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def exercise(out):
    out.mkdir(parents=True)
    artifact = out / "supplied.wasm"
    contents = bytes.fromhex((ROOT / "experiments/wasm/fee.wasm.hex").read_text())
    for name in ("replaced", "restricted"):
        initial = contents + b"!" if name == "replaced" else contents
        artifact.write_bytes(initial)
        target = out / name
        cmd = [os.environ["SRBL_BIN"], "check", "--manifest", ROOT / "examples/fee-split/exact-fee.json",
               "--goals", ROOT / "examples/verification/fee-restricted.goals.json", "--certificate",
               ROOT / "experiments/wasm/certificate.json", "--artifact", artifact,
               "--technical", "--offline", "--json", "--out", target]
        with (out / (name + ".log")).open("w") as log, (out / (name + ".json")).open("w") as stream:
            proc = subprocess.Popen(cmd, cwd=out, text=True, stdout=stream, stderr=subprocess.PIPE)
            for line in proc.stderr:
                log.write(line)
                if line.strip() == "srbl: native":
                    # Simulate the build replacing an input artifact after the check began.
                    artifact.write_bytes(contents)
            stream.flush()
            data = json.loads((out / (name + ".json")).read_bytes())
            code = proc.wait()
        assert code == data["exit_code"] == (4 if name == "replaced" else 0), data["diagnostics"]
        assert data["supplied_sha256"] == hashlib.sha256(initial).hexdigest()
        claim, = data["claims"]
        assert claim["review"] == "required"
        if name == "replaced":
            assert "artifact_digest_mismatch" in data["diagnostics"]
            assert claim["evidence"]["wasm_export"] == "open"
        else:
            assert claim["evidence"]["wasm_export"] == "proved_under_assumptions"
            assert claim["subject"]["export"]["artifact"] == data["supplied_sha256"]
        print(name, code, claim["evidence"]["wasm_export"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    exercise(parser.parse_args().out.resolve())
