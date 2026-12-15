"""Portable controls for matching persistent keys and straight-line LLBC calls."""
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError, write_json
from srbl_core.storage_review import review


def metadata(name, local=False):
    return dict(name=[dict(Ident=[n, 0]) for n in name.split("::")], is_local=local)


def local(i):
    return dict(kind=dict(Local=i))


def decl(i, name, *statements):
    fn = dict(def_id=i, item_meta=metadata(name, bool(statements)))
    if statements:
        body = dict(statements=[dict(kind=k) for k in (*statements, "Return")])
        fn["body"] = dict(Structured=dict(body=body))
    return fn


def call(i, dest, *args):
    return dict(Call=dict(dest=local(dest), call=dict(func=dict(Regular=dict(kind=dict(Fun=i))),
                                                     args=[dict(Move=local(a)) for a in args])))


def promotion(i, name, init):
    ptr = dict(Call=[dict(kind=dict(Fun=i)), []])
    glob = dict(def_id=i, value=dict(Value=[i, [ptr, {}]]), global_kind="AnonConst")
    body = decl(i, name, dict(Assign=[local(1), init]), dict(Assign=[local(0), dict(Ref=dict(place=local(1)))]))
    return glob, body


class StorageReviewTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.llbc = Path(work.name) / "contract.llbc"
        self.origin = dict(llbc_id=9, rust="project::init")
        self.method = dict(effects=[dict(op="set", field="lower", value="10u32")])
        self.fields = dict(lower=dict(storage="persistent", key="Slot::Lower", type="u32"))
        self.slot = dict(def_id=4, item_meta=metadata("project::Slot", True),
                         kind=dict(Enum=[dict(id=0, fields=[], name="Lower"), dict(id=1, fields=[], name="Upper")]))
        key, key_fn = promotion(5, "project::key", dict(Aggregate=[dict(Adt=[dict(id=4), 0, None]), []]))
        integer = dict(Integer=dict(Unsigned=["U32", "10"]))
        val, val_fn = promotion(6, "project::val", dict(Use=[dict(Const=dict(Value=[8, [integer, {}]])), "Yes"]))

        def load(i):
            return dict(Assign=[local(i), dict(Use=[dict(Read=dict(kind=dict(Global=dict(id=i)))), "Yes"])])

        self.setter = call(3, 10, 4, 7, 6)
        root = decl(9, "project::init", call(1, 2, 1), call(2, 4, 2), load(5), load(6),
                    dict(Assign=[local(7), dict(Ref=dict(place=dict(kind=dict(Projection=[local(5), "Deref"]))))]),
                    self.setter)
        self.statements = root["body"]["Structured"]["body"]["statements"]
        self.funcs = [root, key_fn, val_fn, decl(1, "soroban_sdk::env::storage"),
                      decl(2, "soroban_sdk::storage::persistent"), decl(3, "soroban_sdk::storage::set")]
        self.data = dict(fun_decls=self.funcs, global_decls=[key, val], type_decls=[self.slot])

    def check(self):
        write_json(self.llbc, dict(translated=self.data))
        return review(self.llbc, self.origin, self.method, self.fields)

    def test_promoted_enum_key_and_integer(self):
        result = self.check()
        self.assertEqual(result["status"], "matched")
        self.assertEqual(result["correspondence"], "open")
        self.assertEqual(result["calls"][-1], dict(path="soroban_sdk::storage::set",
                                                   arity=3, key="Slot::Lower", literal="10u32"))

    def test_different_variant_same_type(self):
        self.slot["kind"]["Enum"][0]["name"] = "Other"
        with self.assertRaisesRegex(CheckError, "calls or keys"):
            self.check()

    def test_literal_mismatch(self):
        self.method["effects"][0]["value"] = "11u32"
        with self.assertRaisesRegex(CheckError, "calls or keys"):
            self.check()

    def test_extra_store(self):
        self.statements.insert(-1, dict(kind=self.setter))
        with self.assertRaisesRegex(CheckError, "calls or keys"):
            self.check()

    def test_wrong_path(self):
        self.funcs[-1]["item_meta"] = metadata("other::storage::set")
        with self.assertRaisesRegex(CheckError, "calls or keys"):
            self.check()

    def test_conditional_and_loop(self):
        for kind in (dict(Switch={}), dict(Loop={}), "Return"):
            self.statements.insert(1, dict(kind=kind))
            with self.assertRaisesRegex(CheckError, "control flow"):
                self.check()
            self.statements.pop(1)

    def test_call_during_unwind(self):
        self.setter["Call"]["on_unwind"] = dict(statements=[dict(kind=call(1, 2, 1)), dict(kind="UnwindResume")])
        with self.assertRaisesRegex(CheckError, "control flow"):
            self.check()

    def test_unrelated_receiver(self):
        self.setter["Call"]["call"]["args"][0] = dict(Move=local(1))
        with self.assertRaisesRegex(CheckError, "receiver"):
            self.check()

    def test_single_durability_must_agree(self):
        for kind in ("instance", "temporary"):
            self.fields["lower"]["storage"] = kind
            with self.assertRaisesRegex(CheckError, "calls or keys"):
                self.check()
            self.funcs[-2]["item_meta"] = metadata("soroban_sdk::storage::" + kind)
            self.assertEqual(self.check()["status"], "matched")

    def test_plain_arithmetic_and_checked_calls_distinguished(self):
        item = dict(op="let", bind="next", value="lower+amount")
        self.method["effects"].append(item)
        self.assertEqual(self.check()["status"], "matched")
        item["value"] = "lower.checked_add(amount).unwrap()"
        with self.assertRaisesRegex(CheckError, "calls or keys"):
            self.check()

    def test_numeric_dataflow_and_return_order(self):
        from srbl_core import slot_operands

        def copy(i):
            return dict(Copy=[local(i), {}])

        body = self.funcs[0]["body"]["Structured"]
        body["locals"] = dict(arg_count=3, locals=[dict(index=i, name=n)
                                                  for i, n in enumerate([None, "env", "x", "y"])])
        self.statements.insert(0, dict(kind=dict(Assign=[local(12), dict(
            BinaryOp=[{"Sub": "Panic"}, copy(2), copy(3)])])))
        self.setter["Call"]["call"]["args"][2] = copy(12)
        pair = dict(Aggregate=[dict(Adt=[dict(builtin="Tuple"), None, None]), [copy(12), copy(3)]])
        self.statements.insert(-1, dict(kind=dict(Assign=[local(0), pair])))
        self.method.update(env="env", inputs={"x": "u32", "y": "u32"}, output="(u32,u32)",
                           effects=[dict(op="let", bind="z", value="x-y"),
                                    dict(op="set", field="lower", value="z")],
                           result_expressions=["z", "y"])
        self.check()
        def verify():
            return slot_operands.review(self.llbc, self.origin, self.method, self.fields)

        self.assertEqual(verify()["returns"], [("site", 1), ("arg", "y")])
        self.method["result_expressions"].reverse()
        with self.assertRaisesRegex(CheckError, "operands differ"):
            verify()
        self.method["result_expressions"].reverse()
        self.method["effects"][0]["value"] = "y-x"
        with self.assertRaisesRegex(CheckError, "operands differ"):
            verify()
        self.method["effects"][0]["value"] = "x-y"
        self.method["effects"][1]["value"] = "x"
        with self.assertRaisesRegex(CheckError, "operands differ"):
            verify()
