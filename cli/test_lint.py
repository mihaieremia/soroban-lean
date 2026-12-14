"""Source lints for srbl_core that turn repeated agent mistakes into test failures.

1. No new except clause may name KeyError, TypeError, IndexError or
   AttributeError, directly or through an alias such as pipeline.ERRORS. Such
   a handler turns a programming bug into a silent fallback. The existing
   handlers are a ratchet: the allowlist may only shrink.
2. No code outside the producer may index a storage effect's optional keys.
   Consumers read typed records from effect_records.of(row).
"""
import ast
from collections import Counter
from functools import lru_cache
from pathlib import Path
import unittest

CORE = Path(__file__).resolve().parent / "srbl_core"
PROGRAMMING = {"KeyError", "TypeError", "IndexError", "AttributeError"}
FIX = ("Raise CheckError at the validation boundary instead: check the shape where the data "
       "enters (execution.require or a parse function such as effect_records.parse) and catch "
       "only CheckError downstream.")

EXTERNAL = "reads an external shape (Rust source, JSON, LLBC or provider output) that has no validator yet"
PER_CANDIDATE = "per-candidate boundary on pipeline.ERRORS: records the failure and tries the next candidate"
COMMAND = "command-level boundary that turns any failure of one run into a reported status"
ENCODER = "json/ast encoding of untrusted values: TypeError is the encoder's own rejection"

# Recorded 2026-12-14. Lower a count when you remove a handler; never raise one.
ALLOWED_HANDLERS = {
    "accounting_flows.py::_client_transfers": (1, EXTERNAL),
    "accounting_flows.py::_observations": (1, EXTERNAL),
    "address_slot.py::verify": (2, PER_CANDIDATE),
    "automatic.py::attempt_method": (1, PER_CANDIDATE),
    "automatic.py::automatic": (1, PER_CANDIDATE),
    "bench.py::attempt": (1, COMMAND),
    "boundary_translation.py::recover_boundaries": (2, PER_CANDIDATE),
    "codec_generator.py::_interface": (2, EXTERNAL),
    "codec_generator.py::plan": (1, EXTERNAL),
    "discovery_context.py::_snippet": (1, EXTERNAL),
    "functional_review.py::review": (1, EXTERNAL),
    "functional_specs.py::propose": (1, EXTERNAL),
    "helper_closure.py::_endpoint": (1, EXTERNAL),
    "helper_closure.py::inventory": (1, EXTERNAL),
    "hybrid.py::_draft": (1, PER_CANDIDATE),
    "hybrid.py::_scan": (1, PER_CANDIDATE),
    "hybrid_models.py::verify": (1, PER_CANDIDATE),
    "hybrid_session.py::_advance": (1, PER_CANDIDATE),
    "invariant_compiler.py::compile_contract": (1, EXTERNAL),
    "keyed_policy.py::bind": (1, EXTERNAL),
    "parallelism.py::proof_jobs": (1, EXTERNAL),
    "pipeline.py::pipeline": (2, PER_CANDIDATE),
    "predicate_feedback.py::diagnose": (1, EXTERNAL),
    "proof_repair.py::render": (1, ENCODER),
    "protocol_accounting.py::infer": (2, PER_CANDIDATE),
    "protocol_flows.py::_observations": (1, EXTERNAL),
    "provenance.py::write_provenance": (1, COMMAND),
    "provider_authorization.py::Authorization.check": (1, EXTERNAL),
    "providers.py::provider_complete": (1, EXTERNAL),
    "qualification.py::qualify": (1, EXTERNAL),
    "reviewed_claims.py::freeze": (1, EXTERNAL),
    "reviewed_claims.py::freeze_source": (1, EXTERNAL),
    "reviewed_claims.py::models": (1, EXTERNAL),
    "reviewed_extensions.py::candidates": (1, PER_CANDIDATE),
    "reviewed_extensions.py::specifications": (1, PER_CANDIDATE),
    "reviewed_replay.py::validate": (1, EXTERNAL),
    "reviewed_workflow.py::_prepare": (1, PER_CANDIDATE),
    "reviewed_workflow.py::_prove": (1, PER_CANDIDATE),
    "routing.py::_encode": (1, ENCODER),
    "scan.py::_retry_codec": (1, EXTERNAL),
    "scan.py::scan_extract": (2, EXTERNAL),
    "scan.py::scan_workspace": (1, COMMAND),
    "sdk_links.py::resolve": (1, PER_CANDIDATE),
    "setup_source.py::readiness": (1, COMMAND),
    "setup_source.py::setup": (1, COMMAND),
    "simple_rule.py::simple_rule": (1, EXTERNAL),
    "slot_drafts.py::discharge": (2, PER_CANDIDATE),
    "slot_operands.py::review": (1, EXTERNAL),
    "source_resolution.py::resolve": (1, EXTERNAL),
    "stateful.py::stateful": (1, COMMAND),
    "storage_helpers.py::forwarded": (1, EXTERNAL),
    "storage_invariants.py::check_effects": (1, PER_CANDIDATE),
    "storage_invariants.py::verify": (1, PER_CANDIDATE),
    "storage_operations.py::project": (1, EXTERNAL),
    "storage_review.py::review": (1, EXTERNAL),
    "storage_transition.py::extract_initializer": (1, EXTERNAL),
    "storage_workflow.py::verify": (1, PER_CANDIDATE),
    "strategies.py::_read": (1, ENCODER),
    "theorem_dependencies.py::_json": (1, ENCODER),
    "theorem_registry.py::register_codec": (1, EXTERNAL),
    "transfer.py::verify": (1, PER_CANDIDATE),
    "translation_recovery.py::_retry_package": (2, PER_CANDIDATE),
    "translation_recovery.py::recover_scan": (2, PER_CANDIDATE),
    "translation_review.py::review": (1, EXTERNAL),
    "type_compiler.py::_rust.scope": (1, EXTERNAL),
    "type_compiler.py::compile_schema": (2, EXTERNAL),
    "type_compiler.py::expanded_types": (1, EXTERNAL),
    "type_compiler.py::parse_type": (1, EXTERNAL),
    "typed_codec.py::bind": (1, EXTERNAL),
    "verify.py::verify": (1, COMMAND),
}
# Module-level tuples that bundle programming errors. Every handler naming one counts.
ALLOWED_ALIASES = {
    "boundary_translation.py::_ERRORS": "per-boundary translation retry set, see PER_CANDIDATE",
    "pipeline.py::ERRORS": "shared per-candidate error set, see PER_CANDIDATE",
    "translation_recovery.py::_ERRORS": "per-package translation retry set, see PER_CANDIDATE",
}

# Keys that only storage effects use and the producer sets conditionally.
EFFECT_KEYS = {"bind", "result_index", "variable"}
EFFECT_OWNERS = {"storage_effects.py", "effect_records.py"}


def _names(node):
    if isinstance(node, ast.Starred):
        return _names(node.value)
    if isinstance(node, ast.Tuple):
        return [n for e in node.elts for n in _names(e)]
    if isinstance(node, ast.Name):
        return [node.id]
    if isinstance(node, ast.Attribute):
        return [node.attr]
    return []


@lru_cache(maxsize=None)
def _parse(text):
    return ast.parse(text)


def _walk(tree, scope=()):
    """(node, enclosing qualified name) for every node."""
    for child in ast.iter_child_nodes(tree):
        inner = scope + (child.name,) if isinstance(
            child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) else scope
        yield child, ".".join(scope) or "<module>"
        yield from _walk(child, inner)


def aliases(sources):
    """{'file::name': name} for module-level tuples that include a programming error."""
    found = {}
    for name, text in sources.items():
        for node in _parse(text).body:
            if (isinstance(node, ast.Assign) and isinstance(node.value, ast.Tuple)
                    and PROGRAMMING & set(_names(node.value))):
                for target in node.targets:
                    if isinstance(target, ast.Name):
                        found[f"{name}::{target.id}"] = target.id
    return found


def handlers(sources):
    """Counter of 'file::scope' for except clauses that name a programming error."""
    bad = PROGRAMMING | set(aliases(sources).values())
    found = Counter()
    for name, text in sources.items():
        for node, scope in _walk(_parse(text)):
            if isinstance(node, ast.ExceptHandler) and node.type is not None and bad & set(_names(node.type)):
                found[f"{name}::{scope}"] += 1
    return found


def effect_key_uses(sources):
    """file:line of x["bind"], x.get("bind") or "bind" in x outside the producer."""
    found = []
    for name, text in sources.items():
        if name in EFFECT_OWNERS:
            continue
        for node, _ in _walk(_parse(text)):
            key = None
            if isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Constant):
                key = node.slice.value
            elif (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                  and node.func.attr in ("get", "pop", "setdefault") and node.args
                  and isinstance(node.args[0], ast.Constant)):
                key = node.args[0].value
            elif (isinstance(node, ast.Compare) and isinstance(node.left, ast.Constant)
                  and any(isinstance(op, (ast.In, ast.NotIn)) for op in node.ops)):
                key = node.left.value
            if isinstance(key, str) and key in EFFECT_KEYS:
                found.append(f"{name}:{node.lineno} uses effect key {key!r}")
    return found


def core_sources():
    return {p.name: p.read_text() for p in sorted(CORE.glob("*.py"))}


def handler_violations(sources):
    errors = []
    for alias in sorted(aliases(sources).keys() - ALLOWED_ALIASES.keys()):
        errors.append(f"{alias} bundles {sorted(PROGRAMMING)} into a new exception alias. {FIX}")
    actual = handlers(sources)
    for key, count in sorted(actual.items()):
        allowed = ALLOWED_HANDLERS.get(key, (0, None))[0]
        if count > allowed:
            errors.append(f"{key}: {count} except clause(s) catch KeyError, TypeError, IndexError or "
                          f"AttributeError (directly or via pipeline.ERRORS); {allowed} allowed. {FIX}")
    for key, (allowed, _) in sorted(ALLOWED_HANDLERS.items()):
        if actual.get(key, 0) < allowed:
            errors.append(f"{key}: only {actual.get(key, 0)} handler(s) remain; lower ALLOWED_HANDLERS "
                          f"in test_lint.py from {allowed} so the ratchet keeps them out.")
    return errors


class Lint(unittest.TestCase):
    def test_no_new_programming_error_handlers(self):
        errors = handler_violations(core_sources())
        self.assertFalse(errors, "\n".join(errors))

    def test_every_allowlisted_handler_has_a_reason(self):
        for key, (count, reason) in ALLOWED_HANDLERS.items():
            self.assertTrue(count > 0 and reason, key)
        self.assertTrue(all(ALLOWED_ALIASES.values()))

    def test_effects_are_read_through_typed_records(self):
        uses = effect_key_uses(core_sources())
        self.assertFalse(uses, "\n".join(uses) + "\nStorage effects set these keys only conditionally. "
                         "Read effect_records.of(row) and test the record's Optional field for None.")

    def test_lint_catches_new_handlers_and_aliases(self):
        sources = core_sources()
        sources["new.py"] = "def f(x):\n    try:\n        return x['bind']\n    except (KeyError, ValueError):\n        return None\n"
        sources["alias.py"] = ("from .pipeline import ERRORS\nBAD = (OSError, IndexError)\n"
                               "def g():\n    try:\n        pass\n    except ERRORS:\n        pass\n"
                               "    try:\n        pass\n    except BAD:\n        pass\n"
                               "    try:\n        pass\n    except (ValueError, *ERRORS):\n        pass\n")
        errors = "\n".join(handler_violations(sources))
        self.assertIn("new.py::f: 1 except clause(s)", errors)
        self.assertIn("alias.py::g: 3 except clause(s)", errors)
        self.assertIn("alias.py::BAD bundles", errors)
        self.assertIn("Raise CheckError at the validation boundary", errors)
        del sources["new.py"], sources["alias.py"]
        sources["pipeline.py"] = sources["pipeline.py"].replace("except ERRORS", "except CheckError", 1)
        self.assertIn("lower ALLOWED_HANDLERS", "\n".join(handler_violations(sources)))


if __name__ == "__main__":
    unittest.main()
