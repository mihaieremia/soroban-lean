"""Portable controls for the explicitly conditional panic continuation."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.execution import CheckError
from srbl_core import unit_recovery as recovery


def _sample():
    name = [{"Ident": ["soroban_sdk", 0]}, {"Ident": ["env", 0]},
            {"Impl": {"Ty": {"kind": "InherentImplBlock"}}}, {"Ident": ["panic_with_error", 0]}]
    decl = dict(def_id=0, item_meta=dict(name=name, is_local=False),
                signature=dict(output={"Value": [5, "Never"]}), body="Opaque")
    stmt = dict(span={"Deduplicated": 123}, id=41, comments_before=[],
                kind=dict(Call=dict(call=dict(func={"Regular": {"kind": {"Fun": 0}}}, args=[12]),
                                    dest=dict(ty={"Deduplicated": 5}), on_unwind=dict(id=42, statements=[]))))
    block = dict(id=45, statements=[stmt])
    caller = dict(def_id=1, item_meta=dict(name=[{"Ident": ["caller", 0]}], is_local=True),
                  body=dict(Structured=dict(body=block)))
    return dict(translated=dict(fun_decls=[decl, caller]))


def _body(data):
    return data["translated"]["fun_decls"][1]["body"]["Structured"]["body"]


class UnitRecovery(unittest.TestCase):
    def test_only_append_to_unreachable_normal_path(self):
        data = _sample()
        initial = deepcopy(data)
        new, changes = recovery.normalize(data)
        self.assertEqual(initial, data)
        self.assertEqual((new, changes), recovery.normalize(data))
        self.assertEqual(len(changes), 1)
        successor = _body(new)["statements"].pop()
        self.assertEqual(initial, new)
        self.assertEqual(successor["span"], {"Deduplicated": 123})
        self.assertGreater(successor["id"], 45)
        self.assertIn("Panic", successor["kind"])
        self.assertEqual(changes[0]["successor_sha256"], recovery.fingerprint(successor))

    def test_reject_lookalike_sdk_or_wrong_type(self):
        for mutate in (
            lambda d: d["item_meta"].update(is_local=True),
            lambda d: d["item_meta"]["name"][0].update(Ident=["other_sdk", 0]),
            lambda d: d["item_meta"]["name"][3].update(Ident=["return_value", 0]),
            lambda d: d["signature"].update(output={"Value": [5, "Unit"]}),
            lambda d: d.update(body={"Structured": {}}),
        ):
            data = _sample()
            mutate(data["translated"]["fun_decls"][0])
            with self.assertRaises(CheckError):
                recovery.normalize(data)

    def test_reject_nonterminal_and_wrong_destination(self):
        data = _sample()
        block = _body(data)
        block["statements"].append(dict(id=80, kind="Return"))
        with self.assertRaisesRegex(CheckError, "no terminal"):
            recovery.normalize(data)
        block["statements"].pop()
        block["statements"][0]["kind"]["Call"]["dest"]["ty"] = {"Deduplicated": 6}
        with self.assertRaisesRegex(CheckError, "destination"):
            recovery.normalize(data)

    def test_already_normalized_is_not_rewritten_again(self):
        data, _ = recovery.normalize(_sample())
        with self.assertRaisesRegex(CheckError, "no terminal"):
            recovery.normalize(data)

    def test_pins_are_checked_before_execution(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / "contract.llbc"
            path.write_bytes(b"{}")
            with patch.object(recovery, "run") as invoke:
                with self.assertRaisesRegex(CheckError, "changed unit recovery input"):
                    recovery.generate(path, "0" * 64)
                invoke.assert_not_called()

    def test_no_guessing_from_similar_names(self):
        self.assertEqual(recovery.candidates({}, "pool::deploy", {}, {}), [])
        with self.assertRaisesRegex(CheckError, "unrecognized unit recovery source"):
            recovery.candidates({}, "pool-factory::deploy", {"entrypoints": []}, {})
