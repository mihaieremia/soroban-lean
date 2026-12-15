"""Portable controls for address-keyed model selection and reviewed claims."""
from pathlib import Path
import tempfile
import unittest

from srbl_core import address_slot, formula, hybrid_review, obligations, storage_effects
from srbl_core.execution import CheckError
from srbl_core.routing import Router


SOURCE = """
pub fn save(e: Env, owner: Address, units: u32) {
    owner.require_auth();
    e.storage().persistent().set(&owner, &units);
}
pub fn view(e: Env, who: Address) -> u32 {
    e.storage().persistent().get(&who).unwrap_or(0)
}
"""


def inventory():
    def endpoint(name, key, write):
        inputs = [dict(name=key, type="address")]
        if write:
            inputs.append(dict(name="units", type="u32"))
        return dict(name=name, abi=dict(name=name, inputs=inputs, outputs=[] if write else ["u32"]))
    endpoints = [endpoint("save", "owner", True), endpoint("view", "who", False)]
    return dict(status="completed", packages=dict(p=dict(status="discovered", endpoints=endpoints)))


def claims(source=SOURCE):
    plan = obligations.collect(inventory(), design="save: Store authorized units.\nview: Read units or zero.",
                               sources={"p": source})
    return {r["entrypoints"][0]: r for r in plan["obligations"]}


class DirectStorage(unittest.TestCase):
    def test_address_aliases_have_one_ledger_namespace(self):
        result = storage_effects.extract(SOURCE, address_keys=True)
        self.assertEqual(result["status"], "supported")
        self.assertEqual(list(result["fields"]), ["persistent[Address]"])
        self.assertEqual(result["endpoints"]["save"]["writes"], result["endpoints"]["view"]["reads"])
        self.assertEqual(storage_effects.extract(SOURCE)["status"], "blocked")
        rows = claims()
        self.assertEqual(address_slot.candidate(rows["p::save"])["authorize"], "owner")
        self.assertEqual(address_slot.candidate(rows["p::view"])["key"], "who")

    def test_unmatched_effects_remain_open(self):
        for old, new, name in (("owner.require_auth();", "", "save"),
                               ("persistent()", "temporary()", "view"),
                               ("unwrap_or(0)", "unwrap_or(5)", "view"),
                               ("&units", "&1u32", "save"),
                               ("&owner", "&unknown", "save")):
            with self.subTest(old=old):
                self.assertIsNone(address_slot.candidate(claims(SOURCE.replace(old, new))["p::" + name]))
        row = claims()["p::view"]
        self.assertIsNone(address_slot.candidate(dict(row, predicate={"operation": "min"})))

    def test_review_and_cached_replay(self):
        item = claims()["p::save"]
        predicate = address_slot.candidate(item)
        match = dict(status="matched", domain="success", assumptions=[], issues=[])
        with tempfile.TemporaryDirectory() as tmp:
            queue = Router(Path(tmp), provider="recorded", responses=[predicate, match])
            result = address_slot.interpret(item, predicate, queue)
            self.assertEqual(result["status"], "matched")
            self.assertEqual(result, address_slot.interpret(item, predicate, Router(Path(tmp))))
            self.assertEqual([e["stage"] for e in queue.summary()["events"]], ["propose", "review"])

    def test_dissent_and_changed_authority(self):
        item = claims()["p::save"]
        predicate = address_slot.candidate(item)
        dissent = dict(status="open", domain="success", assumptions=[], issues=["unclear"])
        with tempfile.TemporaryDirectory() as tmp:
            queue = Router(Path(tmp), provider="recorded", responses=[predicate, dissent])
            self.assertEqual(address_slot.interpret(item, predicate, queue)["status"], "open")
        with tempfile.TemporaryDirectory() as tmp:
            queue = Router(Path(tmp), provider="recorded", attempts=1, responses=[dict(predicate, authorize="other")])
            with self.assertRaises(CheckError):
                address_slot.interpret(item, predicate, queue)

    def test_native_domain_discharges_only_implied_bounds(self):
        abi = dict(name="free", inputs=[dict(name=x, type="u32") for x in ("used", "limit")], outputs=["u32"])
        text = "ifle(y,x,0,sub(y,x))"
        operation = formula.operation("expr", text, None)
        self.assertTrue(formula.parse(operation).conditions)
        self.assertFalse(formula.parse(operation, native=True).conditions)
        claim = hybrid_review._compile(dict(operation="expr", formula=text), abi)
        self.assertEqual(claim["domain"], "all")
        self.assertNotIn("→", claim["statement"])
        for bad in ("ifle(x,y,0,sub(y,x))", "ifeq(x,y,0,sub(y,x))", "iflt(add(x,1),y,0,1)"):
            claim = hybrid_review._compile(dict(operation="expr", formula=bad), abi)
            self.assertEqual(claim["domain"], "representable")
