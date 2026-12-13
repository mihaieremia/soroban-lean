"""Summarize x.3 component proofs and their remaining production obligations."""

SCOPE = {
    "body": (
        "Getter body", ["body", "caller", "delivery"],
        "The extracted getter returns the ledger field and preserves the supplied caller.",
        "Bind the ledger accessor and caller token to the same live Host and VM throughout dispatch."),
    "core": (
        "Core semantics", ["bridge", "composition", "joint", "delivery"],
        "On success the ABI word encodes the sequence at read time.",
        "Relate the projected phase schedule to every reachable production execution, including callbacks."),
    "state": (
        "State", ["state", "trace", "tracecells", "frame", "access", "store"],
        "The projected gate restores both borrow counters before each hook. Hook state changes remain visible.",
        "Prove the initial and final representation relation, pointer identities and hook effects."),
    "dispatch_abi": (
        "Dispatch and ABI", ["dispatch", "arg", "selection", "caller", "delivery", "outcome"],
        "For scheduled observations the projected x.3 graph selects success exactly when the call succeeds.",
        "Justify all branch observations from live Wasmi execution and cover drops and abnormal exits."),
    "metering": (
        "Metering", ["meter", "flow", "schedule", "store", "writeback", "disabled", "delivery"],
        "Settlement, charging and refill track caller fuel and shared writes, including retained debits.",
        "Bind the live budget allocation, metering configuration and error conversion effects to each step."),
    "errors": (
        "Errors and traps", ["failure", "diagnostics", "trap", "delivery"],
        "The projected failure paths preserve selected trap payloads and model diagnostic attempts.",
        "Supply concrete reporting and escalation implementations, with debug data and their state effects."),
    "rollback": (
        "Rollback", ["journal", "frame", "refinement"],
        "The event rollback proof covers arbitrary marks and repeated rollback.",
        "Prove cleanup on every callback exit and preservation of the state required by outer rollback."),
}


def render(report):
    target = report["target"]
    coverage = report["coverage"]
    lines = ["# Production host correspondence", "",
             f'**{coverage["proved"]}/{coverage["total"]} complete imports.** '
             f'**{target["id"]} {target["name"]}** is **{target["status"]}**.', "",
             f'The replay checked {report["component_statement_count"]} distinct component statements. '
             'Only linked import certificates contribute to coverage.', "",
             "## Evidence for the ledger sequence getter", ""]
    if set(target["duties"]) != set(SCOPE):
        raise ValueError("unreported production duty")
    for duty, (title, keys, result, blocker) in SCOPE.items():
        lines.extend([f'### {title}', "", f'Registry status **{target["duties"][duty]}**. {result}', ""])
        if target["status"] == "open":
            lines.extend([blocker, ""])
        refs = []
        for key in keys:
            if key in report["components"]:
                refs.append(f'[{key}]({key}/report.json)')
            elif key in target["evidence"]:
                refs.append(f'[{key}](replay/report.json)')
            else:
                raise ValueError("missing evidence for " + key)
        lines.extend([" · ".join(refs), ""])
    lines.extend(["## Scope and trust", "",
                  "The proof relies on the pinned build, Rust frontend, Charon, Aeneas, Lean kernel "
                  "and the component-specific projections. See the [component assumptions](report.json) "
                  "and [production registry](replay/report.json) for exact evidence and outstanding duties.", ""])
    return "\n".join(lines)
