"""Diagnostic-guided edits to restricted tactic sequences. Lean checks every edit."""


def diagnosis(text):
    """Classify a bounded checker log and locate an outstanding goal."""
    lower = text.lower()
    goal = next((ln.strip()[:384] for ln in text.splitlines() if ln.lstrip().startswith("⊢")), "")
    for kind, markers, advice in (
        ("finished", ("no goals to be solved", "no goals left"), "Remove trailing tactics."),
        ("timeout", ("timeout", "heartbeats"), "Use a narrower tactic or prove a local helper."),
        ("identifier", ("unknown identifier", "unknown constant"), "Use names in scope and introduce binders."),
        ("rewrite", ("did not find instance", "rewrite failed", "made no progress"), "Change rewrite direction or unfold the root."),
        ("type", ("type mismatch", "application type mismatch"), "Align argument types and inspect coercions."),
        ("arithmetic", ("omega", "ring failed", "linarith"), "Try a different arithmetic tactic or state a helper lemma."),
        ("branches", ("case ", "split failed"), "Discharge all branches separately."),
        ("incomplete", ("unsolved goals", "rfl failed"), "Use the remaining goal to select a closing tactic."),
    ):
        if any(m in lower for m in markers):
            return dict(kind=kind, goal=goal, advice=advice)
    return dict(kind="other", goal=goal, advice="Use a distinct tactic sequence for the unchanged claim.")


def edits(previous, issue):
    """Return small local repairs, never touching the statement or imports."""
    if not previous:
        return []
    steps = previous["steps"]
    last = steps[-1]
    kind = issue["kind"]
    if kind == "finished" and len(steps) > 1:
        return [dict(steps=steps[:-1])]
    if not isinstance(last, str):
        return []
    if kind == "rewrite" and last.startswith(("rw ", "rw_back ")):
        head, name = last.split(" ", 1)
        return [dict(steps=steps[:-1] + [("rw " if head == "rw_back" else "rw_back ") + name])]
    closer = "ring" if "*" in issue["goal"] else "omega"
    if kind == "arithmetic":
        return [dict(steps=steps[:-1] + [closer])]
    if kind == "incomplete" and issue["goal"] and len(steps) < 32:
        return [dict(steps=steps + [closer])]
    return []
