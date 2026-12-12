"""Automatic qualification of explicitly requested properties, without a reviewer decision."""
from argparse import Namespace
from copy import deepcopy
import re
import subprocess

from .check import check, read
from .demo import new_run
from .evidence import fingerprint
from .execution import CheckError, digest, require, write_json
from .goals import STATUS, policy


def receipt(run, claims, draft_sha256):
    """Bind the entire proof subject, excluding only the run-specific Lean timing log."""
    path = run / "review-draft.json"
    require(digest(path) == draft_sha256, "changed review draft")
    draft = read(path)
    require(draft["format"] == "srbl-review-v2" and draft["inputs"], "expected a scoped review draft")
    require(claims and not policy(claims), "expected a successful fresh check")
    subject = draft["subject"]
    goals = subject["goals"]
    require([c["goal"] for c in claims] == goals["goals"], "inconsistent goal inventory")
    stable = deepcopy(claims)
    for claim in stable:
        goal = claim["goal"]
        require(claim["package"] == goals["package"] and claim["id"] == goal["id"]
                and claim["endpoints"] == goal["endpoints"], "inconsistent claim identity")
        require(set(claim["requested"]) == set(goal["requires"]) | set(subject["additional_scopes"]),
                "inconsistent requested scopes")
        export = claim["subject"].get("export")
        if export is not None:
            require(export.pop("lean_log_sha256", None) == digest(run / "export/lean.log"), "changed export log")
        require(export == subject.get("export"), "changed certificate")
    return fingerprint(dict(binding=draft, claims=stable)), draft["missing"]


def qualify(args):
    expected = args.expect
    require(expected is None or re.fullmatch("[0-9a-f]{64}", expected), "expected lowercase receipt SHA-256")
    out = new_run(args.out)
    details = dict(format="srbl-qualification-v1", mode="automated", runs=[], directory=str(out))

    def finish(code, reasons):
        record = dict(details, exit_code=code, status=STATUS[code] if code else "qualified", diagnostics=reasons)
        write_json(out / "qualification.json", record)
        return record

    for name in ("first", "repeat"):
        run = out / name
        row = dict(path=name)
        details["runs"].append(row)
        try:
            options = dict(vars(args), out=run, technical=True, review=None, require=sorted(set(args.require)))
            result = check(Namespace(**options))
            row.update(status=result["status"], exit_code=result["exit_code"])
            if result["exit_code"]:
                reasons = list(result["diagnostics"])
                for claim in result["claims"]:
                    reasons.extend(f"{claim['id']}: {gap}" for gap in claim["missing"])
                    if "counterexample" in claim:
                        reasons.append(f"{claim['id']}: checked counterexample in {name}/result.json")
                return finish(result["exit_code"], reasons or [f"Inspect {name}/result.json"])
            sha, missing = receipt(run, result["claims"], result["artifacts"]["review-draft.json"])
        except (OSError, ValueError, CheckError, subprocess.TimeoutExpired) as error:
            row.update(status="error", exit_code=2)
            return finish(2, [f"{name}: {error}"])
        except KeyError as error:
            row.update(status="error", exit_code=2)
            return finish(2, [f"{name}: missing field {error}"])
        row["sha256"] = sha
        if missing:
            return finish(3, missing)
    if sha != details["runs"][0]["sha256"]:
        return finish(4, ["qualification_receipt_mismatch", "first and repeat receipts differ"])
    if expected and expected != sha:
        return finish(4, ["qualification_receipt_mismatch", f"expected {expected}, got {sha}"])
    details.update(sha256=sha, properties=[
        dict(id=c["id"], requested=c["requested"], evidence=c["evidence"], assumptions=c["assumptions"])
        for c in result["claims"]])
    return finish(0, [])
