"""Typed storage effects: producer guarantees, matcher equivalence, and the
state_candidates KeyError regression that motivated them."""
from pathlib import Path
import copy
import types
import unittest
from unittest import mock

from srbl_core import address_slot, effect_records, state_candidates, storage_effects, storage_invariants
from srbl_core.effect_records import Get, Has, Let, MapSet, RequireAuth, Set
from srbl_core.execution import CheckError, require
from srbl_core.pipeline import ERRORS
import test_address_slot
import test_lint

ROOT = Path(__file__).resolve().parents[2]
ACCOUNTING = (ROOT / "tests/workflow/accounting.rs").read_text()
CORE = Path(__file__).resolve().parents[1] / "srbl_core"

SHAPES = """
#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env, Map};
#[contracttype]
pub enum Key { Units, Flag, Tally }
#[contract]
pub struct Book;
#[contractimpl]
impl Book {
    pub fn tail(e: Env) -> u64 {
        e.storage().instance().get(&Key::Units).unwrap_or(0)
    }
    pub fn bound(e: Env, n: u64) {
        let units: u64 = e.storage().instance().get(&Key::Units).unwrap();
        let more = units + n;
        e.storage().instance().set(&Key::Units, &more);
    }
    pub fn pair(e: Env) -> (u64, u64) {
        (e.storage().instance().get(&Key::Units).unwrap(), 1u64)
    }
    pub fn flag(e: Env) -> bool {
        let seen: bool = e.storage().instance().has(&Key::Flag);
        e.storage().instance().remove(&Key::Flag);
        seen
    }
    pub fn raise(e: Env) {
        e.storage().instance().set(&Key::Flag, &true);
    }
    pub fn tally(e: Env, who: Address, n: i128) {
        let mut m: Map<Address, i128> = e.storage().instance().get(&Key::Tally).unwrap();
        m.set(who, n);
        e.storage().instance().set(&Key::Tally, &m);
    }
}
"""


def _old_check_action(row, role, total, balances, ty):
    """storage_invariants._check_action as of main 172d115, kept verbatim as the reference."""
    effects = row["effects"]
    inputs = row["inputs"]
    require(isinstance(inputs, dict) and isinstance(effects, list), "missing method shape")
    require(row["output"] is None and len(effects) == (3 if role == "init" else 6),
            "unexpected output or effect count")
    if role == "init":
        require(not inputs, "initializer must have no arguments")
        m = effects[0]["bind"]
        expected = [dict(op="let", bind=m, value=f"Map::new(&{row['env']})"),
                    dict(op="set", field=total, value=f"0{ty}")]
    else:
        owners = [k for k, v in inputs.items() if v == "Address"]
        amounts = [k for k, v in inputs.items() if v == ty]
        move = role == "transfer"
        require(len(owners) == (2 if move else 1) and len(amounts) == 1
                and len(inputs) == len(owners) + 1, "unexpected account or amount parameters")
        amount, = amounts
        m = effects[0 if move else 1]["bind"]
        expected = []
        if not move:
            t = effects[0]["bind"]
            expected.append(dict(op="get", field=total, bind=t))
        expected.append(dict(op="get", field=balances, bind=m))
        for index, owner in enumerate(owners):
            op = "+" if role == "credit" or index == 1 else "-"
            prior = effects[len(expected)]["bind"]
            expected += [dict(op="let", bind=prior, value=f"{m}.get({owner}.clone()).unwrap_or(0)"),
                         dict(op="map_set", variable=m, index=owner, value=f"{prior}{op}{amount}")]
        if not move:
            expected.append(dict(op="set", field=total, value=f"({t}{op}{amount})"))
    expected.append(dict(op="set", field=balances, value=m))
    locals_ = {e["bind"]: f"Map<Address,{ty}>" if e["bind"] == m else ty
               for e in expected if "bind" in e}
    require(row["local_types"] == locals_, "unexpected local types")
    require(effects == expected, f"ordered effects do not implement the {role} template")


def _old_address_match(effects, k, v, field="persistent[Address]"):
    """The two whole-dict comparisons of address_slot.candidate as of main 172d115."""
    if effects == [dict(op="get", field=field, address=k, default="0")]:
        return "read"
    if effects == [dict(op="require_auth", address=k), dict(op="set", field=field, address=k, value=v)]:
        return "write"
    return None


def mutations(effects):
    """Near misses of an effect list: every key dropped, added, altered; reorders."""
    yield effects
    extra = dict(bind="x", default="0", address="owner", value="v", field="f", result_index=0)
    for i, effect in enumerate(effects):
        for key in effect:
            yield [*effects[:i], {k: v for k, v in effect.items() if k != key}, *effects[i+1:]]
            if key != "op" and isinstance(effect[key], str):
                yield [*effects[:i], dict(effect, **{key: effect[key] + "x"}), *effects[i+1:]]
        for key, value in extra.items():
            if key not in effect:
                yield [*effects[:i], dict(effect, **{key: value}), *effects[i+1:]]
        for op in ("get", "has", "set", "remove", "let", "map_set", "require_auth"):
            if op != effect["op"]:
                yield [*effects[:i], dict(effect, op=op), *effects[i+1:]]
        yield effects[:i] + effects[i+1:]
        if i:
            yield [*effects[:i-1], effect, effects[i-1], *effects[i+1:]]


def outcome(check, *args):
    try:
        check(*args)
    except ERRORS as error:
        return type(error) is CheckError or "crash"
    return "match"


class Producer(unittest.TestCase):
    def setUp(self):
        result = storage_effects.extract(SHAPES, address_keys=True)
        self.assertEqual(result["status"], "supported", result["diagnostics"])
        self.rows = {name: effect_records.of(row) for name, row in result["endpoints"].items()}

    def test_optional_keys_are_explicit_none(self):
        tail, = self.rows["tail"]
        self.assertEqual(tail, Get(field="units", default="0"))
        self.assertIsNone(tail.bind)  # the exact field state_candidates once indexed
        get, let, put = self.rows["bound"]
        self.assertEqual((get.bind, get.default, let.bind, put.value), ("units", None, "more", "more"))
        self.assertEqual(self.rows["pair"], [Get(field="units", bind="__srbl_result_0", result_index=0)])
        self.assertEqual(self.rows["flag"][0], Has(field="flag", bind="seen"))
        self.assertIsInstance(self.rows["tally"][1], MapSet)
        self.assertFalse(hasattr(self.rows["tally"][1], "field"))

    def test_records_round_trip_to_the_unchanged_json_shape(self):
        result = storage_effects.extract(SHAPES, address_keys=True)
        for row in result["endpoints"].values():
            self.assertEqual([effect_records.to_dict(e) for e in effect_records.of(row)], row["effects"])

    def test_parse_rejects_wrong_shapes_with_check_error(self):
        for raw, message in ((dict(op="set", field="a"), "missing required key 'value'"),
                             (dict(op="let", value="1"), "missing required key 'bind'"),
                             (dict(op="map_set", variable="m", value="1"), "'index'"),
                             (dict(op="require_auth"), "'address'"),
                             (dict(op="get", field="a", bind=None), "round-trip"),
                             (dict(op="get", field="a", result_index=0), "must bind"),
                             (dict(op="get", field="a", bind=1), "must be str"),
                             (dict(op="get", field="a", result_index=True, bind="r"), "must be int"),
                             (dict(op="let", bind="x", value="1", field="f"), "unexpected keys"),
                             (dict(op="call"), "unknown storage effect op"),
                             ("get", "must be an object")):
            with self.subTest(raw=raw), self.assertRaisesRegex(CheckError, message):
                effect_records.validate([raw])

    def test_validator_rejects_producer_drift(self):
        # A producer regression (a set that loses its value) fails in extract
        # itself, not later as a KeyError in whichever consumer runs first.
        original = storage_effects._Method.parse

        def drift(self):
            method = original(self)
            for effect in method["effects"]:
                if effect["op"] == "set":
                    del effect["value"]
            return method
        with mock.patch.object(storage_effects._Method, "parse", drift), \
                self.assertRaisesRegex(CheckError, "set effect is missing required key 'value'"):
            storage_effects.extract(SHAPES, address_keys=True)


class Matchers(unittest.TestCase):
    """Field-wise record comparisons accept exactly what whole-dict equality accepted."""

    def test_address_slot_templates_are_unchanged(self):
        rows = test_address_slot.claims()
        checked = set()
        for name, k, v in (("p::view", "who", None), ("p::save", "owner", "units")):
            item = rows[name]
            target, = item["entrypoints"]
            base = item["effects"][target]["operations"]
            for effects in mutations(base):
                variant = copy.deepcopy(item)
                variant["effects"][target]["operations"] = effects
                result = address_slot.candidate(variant)
                old = _old_address_match(effects, k, v) if effects else None
                self.assertEqual(old, result and result["operation"], effects)
                checked.add(old)
        self.assertEqual(checked, {"read", "write", None})

    def test_storage_invariant_templates_are_unchanged(self):
        result = storage_effects.extract(ACCOUNTING)
        self.assertEqual(result["status"], "supported")
        matched = set()
        for name, row in result["endpoints"].items():
            for effects in mutations(row["effects"]):
                variant = dict(row, effects=effects)
                for role in ("init", "credit", "debit", "transfer"):
                    args = variant, role, "totalShares", "balances", "u128"
                    new = outcome(storage_invariants._check_action, *args)
                    old = outcome(_old_check_action, *copy.deepcopy(args))
                    self.assertNotEqual(new, "crash", (name, role, effects))
                    self.assertEqual(old == "match", new == "match", (name, role, effects))
                    if new == "match":
                        matched.add((name, role))
        self.assertEqual(matched, {("initialize", "init"), ("deposit", "credit"),
                                   ("withdraw", "debit"), ("transfer", "transfer")})


OLD_READ = '''                if _zero(effect.get("default", "0"), ty):
                    origins[effect["bind"]] = dict(field=field, key=key, type=ty, read=i)'''
NEW_READ = '''                if effect.bind is not None and _zero(effect.default or "0", ty):
                    origins[effect.bind] = dict(field=field, key=key, type=ty, read=i)'''


class Regression(unittest.TestCase):
    """Re-introduce the unguarded effect["bind"] that crashed `srbl repo --strict`."""

    def mutant(self):
        text = (CORE / "state_candidates.py").read_text()
        self.assertEqual(text.count(NEW_READ), 1)
        text = text.replace(NEW_READ, OLD_READ)
        module = types.ModuleType("srbl_core._state_candidates_mutant")
        module.__package__ = "srbl_core"
        exec(compile(text, "state_candidates.py", "exec"), module.__dict__)
        return text, module

    def test_lint_names_the_reintroduced_key(self):
        text, _ = self.mutant()
        uses = test_lint.effect_key_uses({"state_candidates.py": text})
        self.assertEqual(len(uses), 1)
        self.assertIn("uses effect key 'bind'", uses[0])

    def test_type_fails_on_every_read_not_only_tail_reads(self):
        # The dict version crashed only on the rare tail read. On records the old
        # line fails on an ordinary bound read, so any happy-path test catches it.
        _, module = self.mutant()
        fields = dict(units=dict(key="Key::Units", storage="instance", type="u64"))
        row = dict(inputs=dict(n="u64"), effects=[
            dict(op="get", field="units", bind="u", default="0"), dict(op="set", field="units", value="u+n")])
        self.assertTrue(state_candidates._updates(row, fields))
        with self.assertRaises((TypeError, AttributeError)):
            module._updates(row, fields)

    def test_old_dict_code_crashed_only_on_the_tail_read(self):
        # The motivating failure, for the record: dicts hide the bug until a tail read.
        fields = dict(units=dict(key="Key::Units", storage="instance", type="u64"))
        effect = dict(op="get", field="units", default="0")
        origins = {}
        with self.assertRaises(KeyError):
            if state_candidates._zero(effect.get("default", "0"), "u64"):
                origins[effect["bind"]] = fields["units"]
        self.assertIsNone(Get(field="units", default="0").bind)


if __name__ == "__main__":
    unittest.main()
