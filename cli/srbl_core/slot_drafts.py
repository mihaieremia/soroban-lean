"""Prove exact per-key storage drafts on an already reviewed numeric slot model."""
from . import slot_model, state_candidates
from .evidence import fingerprint
from .execution import digest, require, run, write_json
from .lean import signature_hashes, statement_hashes, theorem_commands
from .pipeline import read
from .storage_effects import result_types
import re


def match(row, effects, package, abi):
    """Match the entire candidate including ordered observations and any result."""
    target, = row["entrypoints"]
    name = target.removeprefix(package + "::")
    method = effects["endpoints"][name]
    predicate = row["predicate"]
    require(target == package + "::" + name and row.get("intent") == "inferred"
            and row.get("source") == "inferred" and row.get("locked") is False
            and row["dependencies"]["abi_sha256"] == fingerprint(abi),
            "different endpoint or ABI")
    fields = effects["fields"]
    for expected, _ in state_candidates._goals(method, fields):
        if method["output"] is not None:
            expected["result"] = dict(abi=abi["outputs"], expressions=method.get("result_expressions"))
        if predicate == expected:
            return name
    raise ValueError("draft differs from reviewed effects")


def statements(row, name, effects):
    """An arbitrary fallback preserves absence and values outside the named schema."""
    method = effects["endpoints"][name]
    predicate = row["predicate"]
    scope = predicate["collection"]
    require(scope["kind"] == "slot", "expected numeric slot")
    fields = effects["fields"]
    domain = {k: v["key"] for k, v in sorted(fields.items())
              if v["type"] == scope["value_type"] and v["storage"] == scope["storage"]}
    require(domain and len(set(domain.values())) == len(domain)
            and all(re.fullmatch(r"[a-zA-Z_]\w*::[a-zA-Z_]\w*", key) for key in domain.values()),
            "expected unique named keys")
    indexes = {key: i for i, key in enumerate(domain.values())}
    def lookup(state):
        expr = "fallback q"
        for field, key in reversed(domain.items()):
            expr = f"(if q = {indexes[key]} then some ({state}.f_{field} : Int) else {expr})"
        return expr
    before, after = lookup("s"), lookup("t")
    operation = predicate["operation"]
    if operation == "storage_frame":
        excluded = predicate["relation"]["excluding"]
        test = "".join(f"q ≠ {indexes[key]} → " for key in excluded)
        conclusion = f"{test}{after} = {before}"
    else:
        require(operation == "storage_reconciliation", "unsupported storage draft")
        terms = []
        for site in predicate["observations"]:
            arg = site["amount"]
            require(arg in method["inputs"] and site["sign"] in (-1, 1), "unknown delta")
            sign = "-" if site["sign"] == -1 else ""
            terms.append(f"(if q = {indexes[site['key']]} then {sign}(x_{arg} : Int) else 0)")
        conclusion = f"{after}.getD 0 = {before}.getD 0 + ({' + '.join(terms)})"

    number = slot_model.domain(fields)
    args = ["x_" + p for p in method["inputs"]]
    binders = "(s : State)" + "".join(f" ({a} : {number})" for a in args) + " (t : State)"
    intro = " ".join(["s", *args, "t"])
    arity = len(result_types(method["output"]))
    fn = ("invoke_" if arity else "step_") + name
    if arity:
        binders += " (r : " + " × ".join([number] * arity) + ")"
        intro += " r"
    result = "(t, r)" if arity else "t"
    success = " ".join([fn, "s", *args]) + " = some " + result
    claim = f"∀ {binders}, {success} → ∀ (fallback : Nat → Option Int) (q : Nat), {conclusion}"
    cases = "\n".join(f"    by_cases h{i} : q = {i}\n    · subst q; simp_all <;> omega" for i in indexes.values())
    proof = f"""  intro {intro} h fallback q
  unfold {fn} at h
  split at h
  · cases h
{cases}
    simp_all
  · contradiction"""
    return claim, proof, indexes


def compile_claims(items, effects):
    base = slot_model.generate(effects) + "\nnamespace SlotModel\n"
    signatures, proofs, index = [], [], {}
    for i, (row, endpoint) in enumerate(items):
        claim, proof, keys = statements(row, endpoint, effects)
        name = f"draft_{i}_{endpoint}"
        signatures.append(f"def {name} : Prop := {claim}")
        proofs.append(f"theorem {name} : {claim} := by\n{proof}")
        index[row["id"]] = dict(theorem="SlotModel." + name, keys=keys, predicate_sha256=fingerprint(row["predicate"]))
    def file(lines):
        return base + "\n".join(lines) + "\nend SlotModel\n"
    return file(signatures), file(proofs), index


def _prove(directory, library, items, effects):
    directory.mkdir()
    signatures, proofs, index = compile_claims(items, effects)
    require(len(index) == len(items), "duplicate storage draft")
    names = [entry["theorem"] for entry in index.values()]
    sig = directory / "Signatures.lean"
    sig.write_text(signatures)
    expected = signature_hashes(sig, names, library, directory)
    source = proofs + "\n" + theorem_commands(names, True) + "\n#assert_module_standard_axioms\n"
    for label in ("Proof", "Replay"):
        path = directory / (label + ".lean")
        log = directory / (label + ".log")
        path.write_text(source)
        run(["lake", "env", "lean", "--root", directory, path], library, log, timeout=120)
        require(statement_hashes(log, names) == expected and path.read_text() == source
                and sig.read_text() == signatures, "storage draft changed")
    for entry in index.values():
        entry["statement_sha256"] = expected[entry["theorem"]]
    result = dict(status="checked_under_model", correspondence="open", replay="passed",
                  effects_sha256=fingerprint(effects), model_sha256=digest(path), claims=index)
    result["sha256"] = fingerprint(result)
    write_json(directory / "report.json", result)
    return result


def discharge(rows, out, library):
    """Reuse only an independently replayed and reviewed numeric package binding."""
    from .pipeline import ERRORS
    for parent in rows:
        item = parent.get("stateful", {})
        if (item.get("specification", {}).get("format") != "srbl-slots-v1" or
                parent.get("status") != "checked_under_model" or parent.get("replay") != "passed"):
            continue
        package = item["package"]
        targets = {t for t in parent["entrypoints"]}
        drafts = [r for r in rows if r.get("status") == "open" and r.get("kind") == "accounting"
                  and (r.get("predicate") or {}).get("operation") in ("storage_frame", "storage_reconciliation")
                  and r["predicate"]["collection"]["kind"] == "slot" and len(r["entrypoints"]) == 1
                  and r["entrypoints"][0] in targets]
        if not drafts:
            continue
        try:
            path = out / parent["model_report"]
            binding = read(path)
            require(binding["sha256"] == parent["checks"][0]["receipt"] ==
                    fingerprint({k: v for k, v in binding.items() if k not in ("sha256", "directory")})
                    and binding["package"] == package, "different slot binding")
            effects = read(path.parent / "effects.json")
            proof = read(path.parent / "proof/report.json")
            require(proof["effects_sha256"] == fingerprint(effects) and
                    proof["sha256"] == binding["model_receipt"] ==
                    fingerprint({k: v for k, v in proof.items() if k != "sha256"}), "different slot proof")
            accepted = []
            for row in drafts:
                name = row["entrypoints"][0].split("::")[-1]
                site = binding["bindings"][name]
                if site["review"].get("operands", {}).get("status") != "matched":
                    continue
                try:
                    require(row["sha256"] == fingerprint({k: v for k, v in row.items() if k != "sha256"}),
                            "changed draft")
                    deps = row["dependencies"]
                    require(fingerprint(deps) == row["dependencies_sha256"] and
                            deps["source_sha256"] == parent["dependencies"]["source_sha256"] and
                            deps["source_sha256"] in binding["sources"].values(), "different source")
                    match(row, effects, package, site["abi"])
                except ERRORS:
                    continue
                accepted.append((row, name))
            if not accepted:
                continue
            directory = path.parent / "drafts"
            result = _prove(directory, library, accepted, effects)
        except ERRORS as error:
            for row in drafts:
                row["diagnostics"] = [str(error)]
                row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
            continue
        for row, name in accepted:
            claim = result["claims"][row["id"]]
            row.update(status="checked_under_model", proof="checked_under_model", replay="passed",
                       proposal_sha256=row["sha256"], model_report=str((directory / "report.json").relative_to(out)),
                       receipt=result["sha256"], binding_receipt=binding["sha256"],
                       theorem_types={claim["theorem"]: claim["statement_sha256"]})
            row["assumptions"] = list(dict.fromkeys(row["assumptions"] + binding["assumptions"] + [
                "Distinct typed storage keys have distinct numeric indices. Unmodeled entries share an unchanged fallback."]))
            row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
