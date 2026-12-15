"""Strict transition disposition and replay controls."""
import copy
import os
from pathlib import Path
import tempfile
import unittest

from srbl_core import transition_report as tr
from srbl_core.execution import CheckError


class TransitionTests(unittest.TestCase):
    def test_incomplete_schema_keeps_all_endpoints_open(self):
        names = ["p::one", "p::two"]
        report = {"repository": {"endpoint_index": {}, "inventory": names + ["q::other"]}}
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            rows = tr.attach(report, root, root, root, "p", {}, {"directory": "0"})
            self.assertEqual(list(rows), names)
            for row in rows.values():
                self.assertEqual((row["status"], row["correspondence"]), ("open", "open"))
                self.assertIn("codec", row["diagnostic"])
                self.assertNotIn("statements", row)

    def test_last_write_per_namespace(self):
        reader = dict(key=["crate::Key", "Accounts"], record="crate::Position")
        accounts = dict(key=reader["key"], durability="persistent",
                        value=(("map", "soroban_sdk::address::Address", reader["record"]), "empty"))
        supply = dict(key=["crate::Key", "Supply"], durability="persistent", value=("i128", 42))
        temporary = dict(accounts, durability="temporary", value=("i128", 7))
        writes = [supply, accounts, accounts, temporary, dict(supply, value=("i128", 0))]
        self.assertEqual(tr.transition_chain.matching_slot(dict(writes=writes), reader), 2)
        text = tr.transition_chain.final_values(writes)
        for i in range(len(writes)):
            self.assertEqual(f"(cell{i} ctx).read t" in text, i in [2, 3, 4])
        writes.append(dict(temporary, durability="persistent"))
        self.assertIsNone(tr.transition_chain.matching_slot(dict(writes=writes), reader))
        self.assertEqual(tr.transition_chain.matching_slot(dict(writes=[accounts]), reader), 0)

    def test_reconciliation_cells(self):
        accounts = ("crate::Key", "Accounts")
        total = ("crate::Key", "TotalSupply")
        writer = dict(format="srbl-map-builder-v1", loaded=accounts, record="crate::Position")
        book = dict(key=accounts, durability="persistent",
                    value=(("map", "soroban_sdk::address::Address", writer["record"]), "empty"))
        supply = dict(key=total, durability="persistent", value=("i128", 42))
        init = dict(format="srbl-storage-transition-v1", writes=[supply, book, dict(supply, value=("i128", 0)),
                                                                dict(supply, durability="temporary")])
        self.assertEqual(tr.ledger_accounting.matching_cells(init, writer), (1, [2]))
        init["writes"].append(dict(book, key=total))
        self.assertEqual(tr.ledger_accounting.matching_cells(init, writer), (1, []))
        init["writes"].append(dict(supply, key=accounts))
        self.assertEqual(tr.ledger_accounting.matching_cells(init, writer), (None, []))

    def test_source_required(self):
        for source in ({"status": "open"}, {"status": "resolved", "trait_impl": True}):
            with self.assertRaisesRegex(tr.UnsupportedTransition, "resolved inherent"):
                tr.project({}, source, "init")

    @unittest.skipUnless(os.getenv("SRBL_REPLACE_RUN"), "requires populated map receipt")
    def test_map_builder(self):
        folder = Path(os.environ["SRBL_REPLACE_RUN"])
        report = tr.read(folder / "report.json")
        source = report["repository"]["endpoint_index"]["strict-registry::replace"]["source"]
        base = folder / "correspondence/0"
        doc = tr.read(base / "transitions/contract.llbc")
        model = tr.project(doc, source, "replace")
        self.assertEqual(model["writes"][0]["value"][1], [[0, 1], [2, 3]])
        schema = tr.read(base / "schema.json")
        writer = next(fn for fn in schema["functions"] if fn["name"] == "replace")
        generated = tr.plan(dict(schema=schema, transition=model))
        names = {name.split(".")[-1] for name in generated["theorems"]}
        self.assertTrue({"abi_commit", "abi_post", "abi_build_failure", "abi_save_failure", "abi_export", "abi_export_full"} <= names)
        self.assertEqual({name for name in names if name.startswith("reject_input_")},
                         {f"reject_input_{i}" for i in range(len(writer["inputs"]))})
        self.assertEqual({name for name in names if name.startswith("sum_")},
                         {"sum_balance", "sum_rewards", "sum_updated_at"})
        self.assertIn("row.f_balance.toInt", generated["source"])
        self.assertIn("row.f_updated_at.toNat", generated["source"])
        for field in ("balance", "rewards", "updated_at"):
            claim = generated["source"].split(f"theorem sum_{field} ", 1)[1].split(":= by", 1)[0]
            self.assertIn(f"StoredMap.fieldChange ValCodec.address T_Position.codec amount_{field}", claim)
            self.assertIn("(pairs a0 a1 a2 a3)", claim)
            self.assertIn("(target ctx).read t", claim)
            self.assertIn("current - prior = delta", claim)
            self.assertIn("∃ (ys : OrderedMap", claim)
        if "loaded" in model:
            self.assertIn("raw_post", names)
            claim = generated["source"].split("theorem raw_post", 1)[1].split(":= by", 1)[0]
            self.assertIn("CollectionAbi.Ordered before", claim)
            self.assertIn("StoredMap.lookupAfter", claim)
            self.assertNotIn("OrderedMap.entries", claim)
        source_text = generated["source"].split("def invokeWrite", 1)[1].split("theorem", 1)[0]
        bindings = generated["abi_codecs"]
        offsets = [source_text.index(f"{bindings[f'replace::input:{i}']}.fromGuest frame w{i}")
                   for i in range(len(writer["inputs"]))]
        self.assertEqual(offsets, sorted(offsets))
        writer["outputs"] = ["Address"]
        with self.assertRaisesRegex(CheckError, "map writer ABI mismatch"):
            tr.plan(dict(schema=schema, transition=model))
        writer["outputs"] = []
        writer["inputs"].reverse()
        with self.assertRaisesRegex(CheckError, "map writer ABI mismatch"):
            tr.plan(dict(schema=schema, transition=model))
        fn = doc["translated"]["fun_decls"][model["declaration"]]
        ops = fn["body"]["Structured"]["body"]["statements"]
        if report["format"] in ("srbl-update-helpers-v1", "srbl-accounting-check-v1"):
            decls = doc["translated"]["fun_decls"]
            helpers = [c for c in model["calls"] if "definition" in c]
            _, apply, put, again, _ = helpers
            self.assertEqual(put["declaration"], again["declaration"])
            leaf = decls[put["declaration"]]
            original, leaf["body"] = leaf["body"], "Opaque"
            with self.assertRaisesRegex(tr.UnsupportedTransition, "opaque helper"):
                tr.project(doc, source, "replace")
            leaf["body"] = original
            borrow = next(op["kind"]["Assign"][1]["Ref"] for op in ops
                          if "Assign" in op["kind"] and op["kind"]["Assign"][1].get("Ref", {}).get("kind") == "Mut")
            borrow["kind"] = "Shared"
            with self.assertRaisesRegex(tr.UnsupportedTransition, "invalid mutable reborrow"):
                tr.project(doc, source, "replace")
            borrow["kind"] = "Mut"
            forwarded = next(op["kind"]["Call"]["call"]["args"] for op in ops if op["id"] == apply["statement"])
            forwarded[2], forwarded[4] = forwarded[4], forwarded[2]
            changed = tr.project(doc, source, "replace")
            self.assertEqual(changed["writes"][0]["value"][1], [[0, 3], [2, 1]])
            self.assertNotEqual(changed["source"], model["source"])
            forwarded[2], forwarded[4] = forwarded[4], forwarded[2]
            ops = leaf["body"]["Structured"]["body"]["statements"]
        if report["format"] == "srbl-update-check-v1":
            self.assertEqual(model["loaded"], model["writes"][0]["key"])
            scope = tr.Initializer(doc)
            ref = next(op["kind"]["Assign"][1]["Use"][0]["Read"]["kind"]["Global"]
                       for op in ops if "Assign" in op["kind"] and
                       "Read" in op["kind"]["Assign"][1].get("Use", [{}])[0])
            callee = scope.decl("global", ref["id"])["value"]["Untagged"][0]["Call"][0]["kind"]["Fun"]
            constant = scope.decl("fun", callee)["body"]["Structured"]["body"]["statements"]
            variant = next(op["kind"]["Assign"][1]["Aggregate"][0]["Adt"] for op in constant
                           if "Assign" in op["kind"] and "Aggregate" in op["kind"]["Assign"][1])
            self.assertEqual(variant[1], 0)
            variant[1] = 1
            with self.assertRaisesRegex(tr.UnsupportedTransition, "loaded and saved keys differ"):
                tr.project(doc, source, "replace")
            variant[1] = 0
            unwrap = next(c["statement"] for c in model["calls"] if c["callee"].endswith("Option::unwrap"))
            call = next(op["kind"]["Call"]["call"] for op in ops if op["id"] == unwrap)
            place = call["args"][0]["Move"]["kind"]
            original = place["Local"]
            place["Local"] = 1
            with self.assertRaisesRegex(tr.UnsupportedTransition, "unwrap does not consume loaded map"):
                tr.project(doc, source, "replace")
            place["Local"] = original
        sites = [c["statement"] for c in model["calls"] if c["callee"].endswith("Map::set")]
        calls = [op["kind"]["Call"]["call"] for op in ops if op["id"] in sites]
        types = calls[-1]["func"]["Regular"]["generics"]["types"]
        types[2], types[3] = types[3], types[2]
        with self.assertRaisesRegex(tr.UnsupportedTransition, "map conversion errors"):
            tr.project(doc, source, "replace")
        types[2], types[3] = types[3], types[2]
        args = calls[-1]["args"]
        args[1], args[2] = args[2], args[1]
        with self.assertRaisesRegex(tr.UnsupportedTransition, "map specialization mismatch"):
            tr.project(doc, source, "replace")

    @unittest.skipUnless(os.getenv("SRBL_TRANSITION_RUN"), "requires strict registry capture")
    def test_export_flow(self):
        folder = Path(os.environ["SRBL_TRANSITION_RUN"])
        report = tr.read(folder / "hybrid.json")
        source = report["repository"]["endpoint_index"]["strict-registry::read"]["source"]
        doc = tr.read(folder / "correspondence/0/transitions/contract.llbc")
        flow = {}
        model = tr.project(doc, source, "read", dispatch=flow)
        self.assertEqual(flow["implementation"], model["declaration"])
        self.assertEqual(flow["inner"][-2]["arguments"], ["result0", "result2"])
        self.assertEqual(flow["inner"][-1]["arguments"], ["result3", "env"])
        functions = doc["translated"]["fun_decls"]
        raw = functions[flow["outer"][-1]["declaration"]]
        calls = [s["kind"]["Call"] for s in raw["body"]["Structured"]["body"]["statements"]
                 if "Call" in s["kind"]]
        invoke = calls[-2]["call"]["func"]["Regular"]["kind"]
        invoke["Fun"] = flow["export"]
        with self.assertRaisesRegex(tr.UnsupportedTransition, "different dispatched implementation"):
            tr.project(doc, source, "read")
        invoke["Fun"] = flow["implementation"]
        args = calls[-1]["call"]["args"]
        args[0] = args[1]
        with self.assertRaisesRegex(tr.UnsupportedTransition, "different ABI return conversion"):
            tr.project(doc, source, "read")

    @unittest.skipUnless(os.getenv("SRBL_TRANSITION_RUN"), "requires strict registry capture")
    def test_map_flow(self):
        folder = Path(os.environ["SRBL_TRANSITION_RUN"])
        report = tr.read(folder / "hybrid.json")
        source = report["repository"]["endpoint_index"]["strict-registry::read"]["source"]
        doc = tr.read(folder / "correspondence/0/transitions/contract.llbc")
        model = tr.project(doc, source, "read")
        schema = tr.read(folder / "correspondence/0/schema.json")
        fn = next(fn for fn in schema["functions"] if fn["name"] == "read")
        subject = tr._subject(schema, model, {})
        self.assertIn("RecordProof.Ledger.abi_return", tr.plan(subject)["theorems"])
        for field, changed in (("outputs", ["Address"]), ("inputs", [{"name": "owner", "type": "i128"}])):
            original = fn[field]
            fn[field] = changed
            with self.assertRaisesRegex(CheckError, "read ABI does not match"):
                tr.plan(subject)
            fn[field] = original
        self.assertEqual(model["key"], ("strict_registry::DataKey", "Accounts"))
        self.assertEqual(model["record"], "strict_registry::Position")
        init = tr.project(doc, report["repository"]["endpoint_index"]["strict-registry::initialize"]["source"],
                          "initialize")
        self.assertEqual(tr.transition_chain.matching_slot(init, model), 0)
        duplicate = copy.deepcopy(init)
        duplicate["writes"][1]["key"] = model["key"]
        self.assertIsNone(tr.transition_chain.matching_slot(duplicate, model))
        duplicate["writes"][1]["value"] = init["writes"][0]["value"]
        self.assertEqual(tr.transition_chain.matching_slot(duplicate, model), 1)
        self.assertEqual(tr._subject({}, model, {"init": init})["writers"][0]["endpoint"], init["endpoint"])
        self.assertEqual([x["callee"].split("::")[-1] for x in model["calls"]],
                         ["storage", "persistent", "get", "branch", "from_residual", "get"])
        fn = doc["translated"]["fun_decls"][model["declaration"]]
        ops = fn["body"]["Structured"]["body"]["statements"]
        switch = next(op["kind"]["Switch"] for op in ops if "Switch" in op["kind"])
        tags = switch["data"]["branches"]
        tags[0][1] = 1
        with self.assertRaisesRegex(tr.UnsupportedTransition, "changed Option branch"):
            tr.project(doc, source, "read")
        tags[0][1] = 0
        lookup = next(op for op in ops if op["id"] == model["calls"][-1]["statement"])
        args = lookup["kind"]["Call"]["call"]["args"]
        args[1] = args[0]
        with self.assertRaises(tr.UnsupportedTransition):
            tr.project(doc, source, "read")

    @unittest.skipUnless(os.getenv("SRBL_TRANSITION_RUN"), "requires strict registry receipt")
    def test_registry(self):
        folder = Path(os.environ["SRBL_TRANSITION_RUN"])
        report = tr.read(folder / "hybrid.json")
        package = "strict-registry"
        base = folder / "correspondence/0"
        rows = report["strict"]["endpoints"]
        init = rows[package + "::initialize"]["transition"]
        self.assertEqual(init["status"], "checked_under_model")
        self.assertEqual(init["writes"], 2)
        self.assertEqual(set(init["statements"]), {"RecordProof.Ledger." + name for name in
                                                   ("committed", "second_failure", "rollback", "final_values")})
        read = rows[package + "::read"]["transition"]
        self.assertEqual(read["status"], "checked_under_model")
        self.assertEqual(read["writes"], 0)
        self.assertEqual(set(read["statements"]), {"RecordProof.Ledger." + name for name in
                                                   tr.map_read_transition.NAMES + [
                                                       "Chain0.after_commit", "Chain0.after_failure",
                                                       "Chain0.return_commit", "Chain0.return_failure"]})
        self.assertEqual(read["chains"], ["strict_registry::Registry::initialize"])
        self.assertTrue(all(r["transition"]["correspondence"] == "open" for r in rows.values()))
        self.assertTrue(all("production host" in r["open"] for r in rows.values()))
        dependencies = {}
        tr.inspect(folder, report, package, base, dependencies.__setitem__)
        self.assertIn("SorobanLean/SDK/OrderedWrites.lean", dependencies)
        edited = copy.deepcopy(report)
        edited["strict"]["endpoints"][package + "::initialize"]["transition"]["writes"] = 1
        with self.assertRaisesRegex(CheckError, "different transition projection"):
            tr.inspect(folder, edited, package, base, dependencies.__setitem__)
        changed = copy.deepcopy(report["repository"]["endpoint_index"][package + "::initialize"]["source"])
        changed["source_sha256"] = "0" * 64
        with self.assertRaisesRegex(tr.UnsupportedTransition, "different source bytes"):
            tr.project(tr.read(base / "transitions/contract.llbc"), changed, "initialize")


if __name__ == "__main__":
    unittest.main()
