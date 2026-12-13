"""Portable controls for the isolated accept_admin translation."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from srbl_core import enum_recovery as enum
from srbl_core.execution import CheckError, digest


class EnumRecovery(unittest.TestCase):
    def test_scope_and_source_identity(self):
        self.assertEqual(enum.candidates({}, "pool::get_admin", {}, {}), [])
        with self.assertRaisesRegex(CheckError, "unrecognized"):
            enum.candidates({}, enum._TARGET, {"entrypoints": [enum._TARGET]}, {})

    def test_failed_attempt_pins(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            original = root / "body-3/contract.llbc"
            original.parent.mkdir()
            original.write_text("original")
            attempt = dict(mode="native", status="failed", selector=enum._SELECTOR, endpoint="accept_admin",
                           stages=[dict(stage="aeneas", status="failed",
                                        diagnostics=["Not allowed to expand enumerations with several variants"])],
                           flags=dict(charon=["--dest-file", str(original), "--start-from", enum._SELECTOR]),
                           artifacts={"contract.llbc": digest(original)})
            project = dict(wasm=dict(path=str(root / "pool.wasm")), attempts=[attempt])
            self.assertEqual(enum._attempt(project), (original, digest(original)))
            for edit in (dict(status="generated"), dict(selector="other"), dict(mode="shim"),
                         dict(stages=[dict(stage="aeneas", status="failed", diagnostics=["another failure"])])):
                with self.assertRaises(CheckError):
                    enum._attempt(dict(project, attempts=[dict(attempt, **edit)]))
            with self.assertRaises(CheckError):
                enum._attempt(dict(project, attempts=[attempt, attempt]))
            original.write_text("changed")
            with self.assertRaisesRegex(CheckError, "changed original"):
                enum._attempt(project)

    def test_missing_or_changed_local_body_rejected(self):
        root = dict(path="method", file="test.rs", line=3)
        helper = dict(path="helper", file="helper.rs", span={"beg": {"line": 7}})
        graph = dict(root=root, helpers=[helper])
        functions = [dict(root, id=1, local=True, body_available=True, unresolved_calls=0, calls=[2, 3, 4]),
                     dict(helper, id=2, local=True, body_available=True, unresolved_calls=0),
                     dict(path="soroban_sdk::env::panic_with_error", id=3, local=False),
                     dict(path="soroban_sdk::address::require_auth", id=4, local=False)]
        enum._check_calls(functions, graph)
        for i, edit in [(0, dict(calls=[2, 3])), (1, dict(body_available=False)), (1, dict(span={})),
                        (2, dict(path="another_function")), (3, dict(path="different_auth"))]:
            altered = deepcopy(functions)
            altered[i].update(edit)
            with self.assertRaises(CheckError):
                enum._check_calls(altered, graph)

    def test_statement_preserves_both_arms(self):
        statement, proof, _ = enum._property()
        for marker in ("Option.elim prop", "errors.PoolError.BadRequest", "panic_with_error",
                       "require_auth a", "i adminKey a", "events.PoolEvents.set_admin e current a"):
            self.assertIn(marker, statement)
        self.assertIn("cases prop", proof)
