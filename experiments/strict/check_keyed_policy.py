"""Check the real srbl repo --strict receipt for KeyedStorage.json and its six endpoints."""
import argparse
import copy
from check_sequence import HERE, Path, fingerprint, require, transition_report
from srbl_core import correspondence, repository_report
from srbl_core.execution import CheckError


def verify(folder):
    report = transition_report.read(folder / "hybrid.json")
    spec = transition_report.read(HERE / "KeyedStorage.json")
    package = "strict-registry"
    names = {"position", "save", "replace", "erase", "exists", "clear"}
    expected = sorted(package + "::" + name for name in names)
    checked = correspondence.inspect(folder, report)
    require(checked["status"] == "incomplete" and checked["exit_code"] == 3 and not checked["changed"],
            "expected unchanged conditional evidence")
    require(sorted(checked["endpoints"]) == expected, "different endpoint inventory")
    invariant, = report["obligations"]
    require(invariant["predicate"] == spec and invariant["proof"] == "open", "different policy verdict")
    rows = {name: row["transition"] for name, row in checked["endpoints"].items()}
    require(all(row["status"] == "checked_under_model" and row["correspondence"] == "open"
                for row in rows.values()), "missing transition or incorrect proof level")
    getter = rows[package + "::position"]
    policy = getter["record_policy"]
    require(policy["status"] == "open" and policy["spec_sha256"] == fingerprint(spec)
            and policy["inventory"] == expected, "different policy binding")
    require([(w["endpoint"].split("::")[-1], w["premise"]) for w in policy["writers"]] ==
            [("erase", "exclude_matching_removal"), ("replace", "prove_input_predicate"),
             ("save", "prove_input_predicate")], "writer obligations changed")
    for suffix in ("committed", "failed", "history", "writer_0", "writer_1", "writer_2"):
        require("RecordProof.Ledger.History.policy_" + suffix in getter["statements"], "missing policy theorem")
    view = repository_report.summary(report)
    require("Exclude successful removals" in repository_report._markdown(view),
            "missing policy premise in repository view")
    require(any("exclude_matching_removal" in (failure.text or "")
                for failure in repository_report._junit(view).getroot().iter("failure")), "missing CI premise")
    changed = copy.deepcopy(report)
    changed["strict"]["endpoints"][package + "::position"]["transition"]["record_policy"]["writers"].pop()
    base = folder / "correspondence" / report["strict"]["packages"][package]["directory"]
    try:
        transition_report.inspect(folder, changed, package, base, lambda *_: None)
    except CheckError as error:
        require("different record policy" in str(error), "unexpected inspection error")
    else:
        raise AssertionError("inspection accepted a dropped writer premise")
    print(len(rows), "endpoints,", sum(len(row["statements"]) for row in rows.values()),
          "conditional transition statements, policy open")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    verify(parser.parse_args().folder.resolve())
