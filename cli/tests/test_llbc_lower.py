"""Unit tests for generic LLBC pre-Aeneas lowering passes (cli/srbl_core/llbc_lower.py)."""
import json
import tempfile
import unittest
from pathlib import Path

from srbl_core import llbc_lower


def _ident(name):
    return {"Ident": [name, 0]}


def _local(idx, ty=None):
    return {"kind": {"Local": idx}, "ty": ty}


def _fun(fid, name, stmts=None, is_local=True, arg_count=0, extra_locals=3):
    locs = [
        {
            "index": i,
            "name": None,
            "span": {"Deduplicated": 1},
            "ty": {"Scalar": "Bool"},
            "mutable": True,
            "borrowck_constraints": [],
            "drop_flag_for": None,
        }
        for i in range(arg_count + extra_locals + 1)
    ]
    body = (
        {"Structured": {"locals": {"arg_count": arg_count, "locals": locs}, "body": {"span": {"Deduplicated": 1}, "id": 10, "statements": stmts}}}
        if stmts is not None
        else "Opaque"
    )
    return {"def_id": fid, "item_meta": {"name": [_ident(p) for p in name.split("::")], "is_local": is_local}, "body": body}


class TestLlbcLower(unittest.TestCase):
    def test_devirtualize_fnptr_preserves_nested_dedup_types_and_rewrites_dynamic_call(self):
        fnptr_ty = {
            "Value": [
                50,
                {
                    "FnPtr": {
                        "regions": [{"index": 0, "late_bound": True}],
                        "skip_binder": {"inputs": [{"Value": [51, {"Scalar": "Bool"}]}], "output": {"Scalar": "Bool"}},
                    }
                },
            ]
        }
        caller_stmts = [
            {
                "span": {"Deduplicated": 51},  # same int id 51 in span space must not be touched
                "id": 100,
                "kind": {
                    "Assign": [
                        _local(1, fnptr_ty),
                        {"UnaryOp": [{"Cast": "FnDefToFnPtr"}, {"Const": {"Value": [60, [{"FnDef": {"kind": {"Fun": 3}}}, None]]}}]},
                    ]
                },
            },
            {
                "span": {"Deduplicated": 51},
                "id": 101,
                "kind": {
                    "Call": {
                        "call": {
                            "func": {"Regular": {"kind": {"Fun": 2}}},
                            "args": [{"Move": _local(1, {"Deduplicated": 50})}],
                        },
                        "dest": _local(0),
                    }
                },
            },
        ]
        callee_stmts = [
            {
                "span": {"Deduplicated": 51},
                "id": 102,
                "kind": {
                    "Call": {
                        "call": {
                            "func": {"Dynamic": [{"Move": _local(1, {"Deduplicated": 50})}, {"regions": [{"Body": 0}]}]},
                            "args": [],
                        },
                        "dest": _local(0),
                    }
                },
            }
        ]
        data = {
            "translated": {
                "global_decls": [],
                "trait_decls": [{"id": 9, "ty": {"Deduplicated": 51}}],
                "fun_decls": [
                    _fun(1, "p::caller", caller_stmts, arg_count=0),
                    _fun(2, "p::callee", callee_stmts, arg_count=1),
                    _fun(3, "p::target", [], arg_count=0),
                ],
            }
        }
        n = llbc_lower.devirtualize_fnptr(data)
        self.assertEqual(n, 1)
        # Span id 51 must stay Deduplicated; trait_decls[0].ty must materialize Value [51, ...]
        self.assertEqual(data["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"][0]["span"], {"Deduplicated": 51})
        self.assertEqual(data["translated"]["trait_decls"][0]["ty"], {"Value": [51, {"Scalar": "Bool"}]})
        # Dynamic call became Regular Fun 3
        call_func = data["translated"]["fun_decls"][1]["body"]["Structured"]["body"]["statements"][0]["kind"]["Call"]["call"]["func"]
        self.assertEqual(call_func["Regular"]["kind"]["Fun"], 3)

    def test_rewrite_global_reads_only_local_structured_inits(self):
        stmts = [
            {"span": {"Deduplicated": 1}, "id": 10, "kind": {"Assign": [_local(1), {"Use": [{"Read": {"kind": {"Global": {"id": 1}}}}, "Yes"]}]}},
            {"span": {"Deduplicated": 1}, "id": 11, "kind": {"Assign": [_local(2), {"Use": [{"Read": {"kind": {"Global": {"id": 2}}}}, "Yes"]}]}},
        ]
        promoted = _fun(1, "p::main", stmts)
        promoted["item_meta"]["name"].append({"Builtin": ["PromotedConst", 0]})
        data = {
            "translated": {
                "global_decls": [
                    {"def_id": 1, "value": {"Value": [70, [{"Call": [{"kind": {"Fun": 10}, "generics": {}}, []]}, None]]}},
                    {"def_id": 2, "value": {"Value": [71, [{"Call": [{"kind": {"Fun": 11}, "generics": {}}, []]}, None]]}},
                ],
                "fun_decls": [
                    promoted,
                    _fun(10, "p::LOCAL_CONST", [], is_local=True),
                    _fun(11, "ext::VOID", None, is_local=False),
                ],
            }
        }
        n = llbc_lower.rewrite_global_reads(data)
        self.assertEqual(n, 1)
        self.assertIn("Call", stmts[0]["kind"])
        self.assertEqual(stmts[0]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"], 10)
        self.assertIn("Assign", stmts[1]["kind"])

    def test_lower_nested_loops_rewrites_break_outer_and_return(self):
        stmts = [
            {
                "span": {"Deduplicated": 1},
                "id": 10,
                "kind": {
                    "Loop": {
                        "span": {"Deduplicated": 1},
                        "id": 11,
                        "statements": [
                            {
                                "span": {"Deduplicated": 1},
                                "id": 12,
                                "kind": {
                                    "Loop": {
                                        "span": {"Deduplicated": 1},
                                        "id": 13,
                                        "statements": [
                                            {"span": {"Deduplicated": 1}, "id": 14, "kind": {"Break": 1}},
                                            {"span": {"Deduplicated": 1}, "id": 15, "kind": "Return"},
                                        ],
                                    }
                                },
                            }
                        ],
                    }
                },
            }
        ]
        data = {"translated": {"global_decls": [], "fun_decls": [_fun(1, "p::nested", stmts)]}}
        n = llbc_lower.lower_nested_loops(data)
        self.assertEqual(n, 1)
        dumped = json.dumps(data["translated"]["fun_decls"][0]["body"]["Structured"]["body"])
        self.assertNotIn('"Break": 1', dumped)
        self.assertIn('"Break": 0', dumped)
        # Return only appears outside the loops (in post-loop Switch), never inside Loop
        self.assertFalse(llbc_lower._has_nested_break_or_ret(data["translated"]["fun_decls"][0]["body"]["Structured"]["body"]))

    def test_lower_file_noop_and_record(self):
        data = {"translated": {"global_decls": [], "fun_decls": [_fun(1, "p::simple", [])]}}
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "contract.llbc"
            p.write_text(json.dumps(data))
            self.assertIsNone(llbc_lower.lower(p))
            self.assertFalse(p.with_name(llbc_lower.RECORD).exists())

            data["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"].append(
                {"span": {"Deduplicated": 1}, "id": 99, "kind": {"Loop": {"span": {"Deduplicated": 1}, "id": 98, "statements": [
                    {"span": {"Deduplicated": 1}, "id": 97, "kind": "Return"}
                ]}}}
            )
            p.write_text(json.dumps(data))
            rec = llbc_lower.lower(p)
            self.assertIsNotNone(rec)
            self.assertEqual(rec["counts"]["nested_loops"], 1)
            self.assertTrue(p.with_name(llbc_lower.RECORD).is_file())


if __name__ == "__main__":
    unittest.main()
