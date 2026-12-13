"""Summarize x.3 component proofs and their remaining production obligations."""

SCOPE = {
    "body": (
        "Getter body", ["body", "caller", "ownership", "delivery"],
        "The extracted getter returns the ledger field and preserves the supplied caller.",
        "Bind the ledger accessor and caller token to the same live Host and VM throughout dispatch."),
    "core": (
        "Core semantics", ["bridge", "composition", "joint", "delivery", "dataflow", "correspondence", "evaluation", "effects"],
        "Given the caller adapter and typed effects, a successful call pushes the sequence at read time. A trap leaves the guest stack unchanged. A full stack prevents the callback.",
        "Instantiate the external effects for the live host and justify the execution projection for all reachable states."),
    "state": (
        "State", ["state", "trace", "tracecells", "frame", "access", "store", "representation", "handles", "lifecycle", "hook"],
        "The projected gate restores both borrow counters before each hook. Hook state changes remain visible.",
        "Prove the initial and final representation relation, pointer identities and hook effects."),
    "dispatch_abi": (
        "Dispatch and ABI", ["trampoline", "dispatch", "arg", "selection", "caller", "delivery", "outcome", "operands", "dataflow"],
        "The typed dispatch projection selects branches from operation results and agrees with the schedule under the stated adapters.",
        "Justify all branch observations from live Wasmi execution and cover drops and abnormal exits."),
    "metering": (
        "Metering", ["shadow", "meter", "flow", "schedule", "store", "writeback", "disabled", "delivery"],
        "Settlement, charging and refill track caller fuel and shared writes, including retained debits.",
        "Bind the live budget allocation, metering configuration and error conversion effects to each step."),
    "errors": (
        "Errors and traps", ["eventpush", "debuggate", "metererror", "failure", "diagnostics", "trap", "delivery", "escalation"],
        "The projected failure paths preserve selected trap payloads and model diagnostic attempts.",
        "Supply concrete reporting and escalation implementations, with debug data and their state effects."),
    "rollback": (
        "Rollback", ["pop", "journal", "frame", "refinement"],
        "The event rollback proof covers arbitrary marks and repeated rollback.",
        "Prove cleanup on every callback exit and preservation of the state required by outer rollback."),
}


def render(report):
    target = report["target"]
    coverage = report["coverage"]
    graph = report["proof_graph"]
    lines = ["# Production host correspondence", "",
             f'**{coverage["proved"]}/{coverage["total"]} complete imports.** '
             f'**{target["id"]} {target["name"]}** is **{target["status"]}**.', "",
             f'The replay checked {report["component_statement_count"]} distinct component statements. '
             'Only linked import certificates contribute to coverage.', "",
             "## Which statements contribute to the combined proof?", "",
             f'The conditional theorem `{graph["root"]}` and the pinned theorems reachable through '
             f'its proof terms account for **{len(graph["reachable"])}** statements. '
             f'The other **{len(graph["separate"])}** were checked separately. '
             'This traversal follows theorem references only. It does not expand definitions. '
             'Lean rejected the conditional theorem as a closed production agreement.', "",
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
