"""Controls for terminating `!`-returning calls in Charon LLBC before Aeneas."""
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from srbl_core import diverging_calls as dc, scan
from srbl_core.execution import CheckError, digest

NAME = [{"Ident": ["soroban_sdk", 0]}, {"Ident": ["env", 0]},
        {"Impl": {"Ty": {}}}, {"Ident": ["panic_with_error", 0]}]


def statement(i, kind):
    return {"span": {"Deduplicated": 1}, "id": i, "kind": kind, "comments_before": []}


def call(i, dest_ty, fun=1):
    unwind = {"span": {"Deduplicated": 1}, "id": 90 + i,
              "statements": [statement(95 + i, {"StorageDead": 1}), statement(99 + i, "UnwindResume")]}
    return statement(i, {"Call": {"call": {"func": {"Regular": {"kind": {"Fun": fun}, "generics": {}}},
                                           "args": [], "safety": "Inherit"},
                                  "dest": {"kind": {"Local": 2}, "ty": dest_ty}, "on_unwind": unwind}})


def llbc():
    """require_nonnegative: `if neg { e.panic_with_error(..) }`, the panic branch with no terminator."""
    then = {"span": {"Deduplicated": 1}, "id": 10,
            "statements": [call(11, {"Value": [7, "Never"]}), statement(12, {"StorageDead": 3})]}
    other = {"span": {"Deduplicated": 1}, "id": 20, "statements": [statement(21, "Return")]}
    body = {"span": {"Deduplicated": 1}, "id": 1, "statements": [
        call(2, {"Deduplicated": 4}, fun=2),
        statement(3, {"Switch": {"If": [{"Copy": {}}, then, other]}}),
        call(4, {"Deduplicated": 7}),
    ]}
    caller = {"def_id": 0, "item_meta": {"name": [{"Ident": ["pool", 0]}, {"Ident": ["require_nonnegative", 0]}]},
              "body": {"Structured": {"span": {}, "locals": {}, "body": body}}}
    callee = {"def_id": 1, "item_meta": {"name": NAME}, "body": "Opaque",
              "signature": {"inputs": [], "output": {"Deduplicated": 7}}}
    helper = {"def_id": 2, "item_meta": {"name": [{"Ident": ["core", 0]}, {"Ident": ["is_negative", 0]}]},
              "body": "Opaque", "signature": {"inputs": [], "output": {"Deduplicated": 4}}}
    return {"charon_version": "0.1.315", "translated": {"fun_decls": [caller, callee, helper]}}


def blocks(o):
    if isinstance(o, dict):
        if "statements" in o:
            yield o
        for v in o.values():
            yield from blocks(v)
    elif isinstance(o, list):
        for v in o:
            yield from blocks(v)


class DivergingCalls(unittest.TestCase):
    def test_rewrite_terminates_only_never_calls(self):
        data = llbc()
        records, skipped = dc.rewrite(data)
        self.assertEqual(skipped, [])
        # The nested then-branch call and the trailing top-level call; not the bool call.
        self.assertEqual([(r["id"], r["function"], r["callee"], r["dropped_statements"]) for r in records],
                         [(0, "pool::require_nonnegative", "soroban_sdk::env::panic_with_error", 1),
                          (0, "pool::require_nonnegative", "soroban_sdk::env::panic_with_error", 0)])
        body = data["translated"]["fun_decls"][0]["body"]["Structured"]["body"]
        then = body["statements"][1]["kind"]["Switch"]["If"][1]
        kinds = [list(s["kind"])[0] if isinstance(s["kind"], dict) else s["kind"] for s in then["statements"]]
        self.assertEqual(kinds, ["Call", "Panic"])
        panic = then["statements"][1]["kind"]["Panic"]
        self.assertEqual(panic["name"], NAME)
        self.assertEqual([list(b["kind"])[0] if isinstance(b["kind"], dict) else b["kind"]
                          for b in panic["on_unwind"]["statements"]], ["StorageDead", "UnwindResume"])
        self.assertEqual(list(body["statements"][-1]["kind"]), ["Panic"])
        self.assertEqual(list(body["statements"][0]["kind"]), ["Call"])
        statements = [s["id"] for b in blocks(body) for s in b["statements"]]
        self.assertEqual(len(statements), len(set(statements)), "statement ids stay unique")
        block_ids = [b["id"] for b in blocks(body)]
        self.assertEqual(len(block_ids), len(set(block_ids)), "block ids stay unique")
        self.assertEqual(dc.rewrite(data), ([], []), "the rewrite is idempotent")

    def test_never_interned_in_a_generic_argument_is_found(self):
        # Charon interns `!` where it first occurs, here inside a generics list;
        # every later use, including the call destination, is a reference.
        data = llbc()
        body = data["translated"]["fun_decls"][0]["body"]["Structured"]["body"]
        then = body["statements"][1]["kind"]["Switch"]["If"][1]
        then["statements"][0]["kind"]["Call"]["dest"]["ty"] = {"Deduplicated": 7}
        body["statements"][2]["kind"]["Call"]["dest"]["ty"] = {"Deduplicated": 7}
        body["statements"][0]["kind"]["Call"]["call"]["func"]["Regular"]["generics"] = {
            "types": [{"Value": [7, "Never"]}]}
        records, _ = dc.rewrite(data)
        self.assertEqual(len(records), 2)

    def test_only_declared_never_callees_are_rewritten(self):
        data = llbc()
        # A generic `fn f<T>() -> T` instantiated at `!`: the destination is `!`
        # but the declared output is not. Aeneas must still see it unchanged.
        data["translated"]["fun_decls"][1]["signature"]["output"] = {"Deduplicated": 4}
        before = json.dumps(data)
        records, skipped = dc.rewrite(data)
        self.assertEqual(records, [])
        self.assertEqual([s["callee"] for s in skipped], ["soroban_sdk::env::panic_with_error"] * 2)
        self.assertEqual(json.dumps(data), before)
        two = llbc()
        two["translated"]["fun_decls"][2]["signature"]["output"] = {"Value": [8, "Never"]}
        with self.assertRaisesRegex(CheckError, "one interned Never"):
            dc.rewrite(two)

    def test_terminate_keeps_charon_original_and_pins_both(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "contract.llbc"
            path.write_text(json.dumps(llbc()))
            before = digest(path)
            record = dc.terminate(path)
            self.assertEqual(record["charon_llbc_sha256"], before)
            self.assertEqual(digest(path.with_name("contract.charon.llbc")), before)
            self.assertEqual(record["rewritten_llbc_sha256"], digest(path))
            self.assertEqual(record["assumption"], dc.ASSUMPTION)
            self.assertEqual(dc.recorded(path), record)
            self.assertEqual(set(dc.pins(path)), {path.with_name(dc.ORIGINAL), path.with_name(dc.RECORD)})
            extra = dc.evidence(path)
            self.assertEqual(extra["assumptions"], [dc.ASSUMPTION])
            self.assertEqual([c["dropped_statements"] for c in extra["llbc_rewrite"]["calls"]], [1, 0])
            merged = dc.merge(dict(assumptions=["other"]), path)
            self.assertEqual(merged["assumptions"], ["other", dc.ASSUMPTION])
            self.assertEqual(dc.merge(merged, path)["assumptions"], ["other", dc.ASSUMPTION])
            with self.assertRaises(CheckError):
                dc.terminate(path)
            # Tampering with either LLBC, or removing part of the rewrite, is detected.
            original = path.with_name(dc.ORIGINAL)
            saved = original.read_bytes()
            original.write_bytes(saved + b" ")
            with self.assertRaisesRegex(CheckError, "differs"):
                dc.evidence(path)
            original.write_bytes(saved)
            rewritten = path.read_bytes()
            path.write_bytes(rewritten + b" ")
            with self.assertRaisesRegex(CheckError, "differs"):
                dc.recorded(path)
            path.write_bytes(rewritten)
            original.unlink()
            with self.assertRaisesRegex(CheckError, "incomplete"):
                dc.pins(path)
            clean = Path(tmp) / "clean" / "contract.llbc"
            clean.parent.mkdir()
            data = llbc()
            data["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"] = []
            clean.write_text(json.dumps(data))
            self.assertIsNone(dc.terminate(clean))
            self.assertFalse(clean.with_name("contract.charon.llbc").exists())
            self.assertEqual((dc.recorded(clean), dc.pins(clean), dc.evidence(clean)), (None, {}, {}))

    def test_evidence_states_the_rewrite(self):
        attempt = {"llbc_rewrite": dict(name="terminate_diverging_calls", charon_llbc_sha256="a" * 64,
                                        rewritten_llbc_sha256="b" * 64, assumption=dc.ASSUMPTION,
                                        calls=[dict(id=3, function="pool::helper", callee="sdk::panic",
                                                    dropped_statements=2),
                                               dict(id=9, function="pool::other", callee="sdk::panic",
                                                    dropped_statements=0)])}
        evidence = scan.annotate_rewrite(dict(rust="pool::f", reachable_ids=[1, 3]), attempt)
        self.assertEqual(evidence["assumptions"], [dc.ASSUMPTION])
        self.assertEqual(evidence["diverging_calls"], ["pool::helper"])
        self.assertEqual(evidence["llbc_rewrite"]["charon_llbc_sha256"], "a" * 64)
        self.assertEqual(evidence["llbc_rewrite"]["calls"],
                         [dict(function="pool::helper", callee="sdk::panic", dropped_statements=2),
                          dict(function="pool::other", callee="sdk::panic", dropped_statements=0)])
        self.assertEqual(scan.annotate_rewrite(dict(rust="pool::f", reachable_ids=[1]), {}), dict(rust="pool::f"))

    def test_failed_aeneas_still_pins_the_charon_original(self):
        from unittest.mock import patch
        from srbl_core import hybrid

        def stage(name, argv, cwd, out, timeout):
            if name == "charon":
                (out / "contract.llbc").write_text(json.dumps(llbc()))
                return dict(stage=name, status="passed")
            return dict(stage=name, status="failed")
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "scan" / "pkg" / "endpoint-1"
            with patch.object(scan, "scan_stage", side_effect=stage):
                attempt, _ = scan.scan_extract("native", Path(tmp), out, 10, start_from="pool::f")
            self.assertEqual(attempt["status"], "failed")
            self.assertEqual(set(attempt["artifacts"]), {"contract.llbc", dc.ORIGINAL, dc.RECORD})
            self.assertEqual(attempt["artifacts"][dc.ORIGINAL], attempt["llbc_rewrite"]["charon_llbc_sha256"])
            pinned = {p.name for p in hybrid._translation_artifacts(Path(tmp))}
            self.assertTrue({"contract.llbc", dc.ORIGINAL, dc.RECORD} <= pinned)

    @unittest.skipUnless(os.environ.get("SRBL_DIVERGING_E2E") == "1" and shutil.which("charon")
                         and shutil.which("aeneas"), "pinned Charon and Aeneas integration")
    def test_pinned_aeneas_translates_after_rewrite(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src").mkdir()
            (root / "Cargo.toml").write_text('[package]\nname = "nev"\nversion = "0.1.0"\nedition = "2021"\n'
                                             '[lib]\npath = "src/lib.rs"\n[workspace]\n')
            (root / "Cargo.lock").write_text('version = 3\n[[package]]\nname = "nev"\nversion = "0.1.0"\n')
            (root / "src/lib.rs").write_text(
                "pub struct Env;\nimpl Env { #[inline(never)] pub fn panic_with_error(&self, c: u32) -> ! "
                "{ let _ = c; panic!(\"host\") } }\n"
                "pub fn require_positive(e: &Env, x: u32) { if x == 0 { e.panic_with_error(7); } }\n"
                "pub fn closure_user(e: &Env, x: Option<u32>) -> u32 { x.unwrap_or_else(|| e.panic_with_error(3)) }\n"
                # Negative controls: nothing below returns `!`.
                "pub type Fatal = u32;\n"
                "#[inline(never)] pub fn looks_fatal(c: u32) -> Fatal { c + 1 }\n"
                "#[inline(never)] pub fn make<T: Default>() -> T { T::default() }\n"
                "pub fn alias_and_generic(c: u32) -> u32 { let a = looks_fatal(c); let b: u32 = make(); a + b }\n"
                "pub fn panicking_closure(x: Option<u32>) -> Option<u32> "
                "{ x.map(|v| if v == 0 { panic!(\"zero\") } else { v - 1 }) }\n"
                "pub fn guarded_closure(e: &Env, x: Option<u32>) -> Option<u32> "
                "{ x.map(|v| { if v == 0 { e.panic_with_error(4) } v }) }\n")
            attempt, functions = scan.scan_extract("native", root, root / "out", 600, ["--offline"])
            self.assertEqual(attempt["status"], "generated", attempt)
            calls = sorted((c["function"], c["callee"]) for c in attempt["llbc_rewrite"]["calls"])
            # Only the three `panic_with_error` call sites. The alias, the
            # generic instantiated at u32, built-in panic!, and the calls that
            # invoke the closures (Option::map, unwrap_or_else) stay untouched.
            self.assertEqual(calls, [("nev::closure_user::call_once", "nev::panic_with_error"),
                                     ("nev::guarded_closure::call_once", "nev::panic_with_error"),
                                     ("nev::require_positive", "nev::panic_with_error")])
            funs = Path(attempt["lean"]).read_text()
            self.assertIn("fail panic", funs)

            def body(name):
                start = re.search(rf"^def {re.escape(name)}(?=[ \n])", funs, re.M).start()
                return funs[start:funs.index("\n\n", start)]
            for name in ("alias_and_generic", "panicking_closure", "guarded_closure", "closure_user"):
                self.assertNotIn("fail panic", body(name), name)
            # Inside the non-diverging closure only the `!` branch ends in a panic.
            inner = body("guarded_closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32U32.call_once")
            self.assertIn("fail panic", inner)
            self.assertIn("else ok tupled_args", inner)
            self.assertIn("contract.charon.llbc", attempt["artifacts"])
            self.assertIn("contract.rewrite.json", attempt["artifacts"])
            self.assertTrue(any(f["name"] == "require_positive" for f in functions))


if __name__ == "__main__":
    unittest.main()
