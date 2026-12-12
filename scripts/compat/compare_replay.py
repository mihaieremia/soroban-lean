"""Compare a newly completed technical recheck to the original fee bundle.

This is a regression assertion for trusted runs. It cannot grant approval.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile


def compare(bundle, run, match=None):
    report = json.loads((run / "result.json").read_bytes())
    if report["bundle_sha256"] != sha256(bundle.read_bytes()).hexdigest():
        raise ValueError("replayed a different bundle")
    if report["changed"] or report["status"] != "satisfied" or report["exit_code"] != 0:
        raise ValueError("fresh recheck failed or changed inputs")
    with ZipFile(bundle) as archive:
        original = json.loads(archive.read("review-draft.json"))
    draft = json.loads((run / "verification/review-draft.json").read_bytes())
    if original != draft:
        raise ValueError("review subject, assumptions or inputs changed")
    goal, = original["subject"]["goals"]["goals"]
    claim, = report["claims"]
    expected = list(dict.fromkeys([*goal["requires"], *original["subject"]["additional_scopes"]]))
    if (claim["goal"] != goal or claim["requested"] != expected
            or claim["missing"] or claim["review"] != "required"):
        raise ValueError("expected an unsigned technical match")
    if "wasm_export" in goal["requires"]:
        certificate = claim["subject"]["export"].copy()
        log = run / "verification/export/lean.log"
        if certificate.pop("lean_log_sha256") != sha256(log.read_bytes()).hexdigest():
            raise ValueError("fresh proof log differs")
        if certificate != original["subject"]["export"]:
            raise ValueError("export certificate changed")
    encoded = json.dumps(draft, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    receipt = dict(bundle_sha256=report["bundle_sha256"], review_inputs=len(draft["inputs"]),
                   review_sha256=sha256(encoded).hexdigest(),
                   requested=claim["requested"], review=claim["review"])
    if match is not None and json.loads(match.read_bytes()) != receipt:
        raise ValueError("bundle or review evidence differs from the reference replay")
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("run", type=Path)
    parser.add_argument("--match", type=Path, help="Compare with a receipt for the same bundle from another run")
    args = parser.parse_args()
    print(json.dumps(compare(args.bundle, args.run, args.match)))
