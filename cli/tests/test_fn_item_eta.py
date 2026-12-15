"""Controls for eta-expanding a function item passed as a closure, for extraction only."""
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from srbl_core import fn_item_eta as eta, scan
from srbl_core.execution import CheckError, digest

SOURCE = """pub struct Env;
pub struct Entry { pub amount: u32 }
pub fn run_batch<E, R>(env: &Env, entries: &[E], mut leg: impl FnMut(&Env, &E) -> R) -> u32 {
    let mut n = 0;
    for e in entries { let _ = leg(env, e); n += 1; }
    n
}
pub fn apply(_env: &Env, entry: &Entry) -> u32 { entry.amount + 1 }
pub fn supply(env: Env, entries: Vec<Entry>) -> u32 { run_batch(&env, &entries, apply) }
pub fn borrow(env: Env, entries: Vec<Entry>) -> u32 { run_batch(&env, &entries, |e, x| apply(e, x)) }
"""
SUPPLY = (9, 54, 9, 86)
APPLY = ("src/lib.rs", 8, 0, 8, 67)
LOG = ("[Error] Unimplemented: found an occurrence of a lifetime constraint relating\n"
       "         a higher-ranked lifetime to a free lifetime.\n"
       "Source: 'src/lib.rs', lines 8:0-8:67\n"
       "Compiler source: llbc/TypesAnalysis.ml, line 990\n"
       "[Warn ] Could not translate the function signature of 'hr::{impl core::ops::function::FnMut<"
       "(&'_0 hr::Env, &'_1 hr::Entry), u32> for for<'_0_1, '_1_1> hr::apply<'_0_1, '_1_1>}::call_mut "
       "because of previous error\n")


def span(l0, c0, l1, c1):
    return {"Untagged": {"data": {"file_id": 0, "beg": {"line": l0, "col": c0}, "end": {"line": l1, "col": c1}}}}


def name(*parts, impl=None):
    out = [{"Ident": [p, 0]} for p in parts]
    if impl is not None:
        out.append({"Impl": {"Trait": impl}})
    return out


def llbc(call_impl=0):
    call = {"span": {"Value": [1, {"data": {"file_id": 0, "beg": {"line": SUPPLY[0], "col": SUPPLY[1]},
                                            "end": {"line": SUPPLY[2], "col": SUPPLY[3]}}}]},
            "id": 3, "comments_before": [],
            "kind": {"Call": {"call": {"func": {"Regular": {"kind": {"Fun": 9}, "generics": {
                "trait_refs": [{"kind": {"TraitImpl": {"id": call_impl, "generics": {}}}}]}}}, "args": []},
                "dest": {"kind": {"Local": 0}, "ty": {"Deduplicated": 1}}, "on_unwind": None}}}
    body = lambda statements: {"Structured": {"body": {"span": {}, "id": 0, "statements": statements}}}
    meta = lambda n, s, local=True: {"name": n, "span": s, "is_local": local}
    return {"translated": {
        "files": [{"id": 0, "name": {"Local": "src/lib.rs"}}],
        "trait_decls": [{"def_id": 0, "item_meta": meta(name("core", "ops", "function", "FnMut"), span(1, 0, 1, 1), False)},
                        {"def_id": 1, "item_meta": meta(name("core", "clone", "Clone"), span(1, 0, 1, 1), False)}],
        "trait_impls": [{"def_id": 0, "impl_trait": {"id": 0}, "item_meta": meta(name("hr", impl=0), span(8, 0, 8, 67))},
                        {"def_id": 1, "impl_trait": {"id": 0}, "item_meta": meta(name("hr", impl=1), span(10, 80, 10, 95))}],
        "fun_decls": [
            {"def_id": 0, "item_meta": meta(name("hr", "apply"), span(8, 0, 8, 67)), "body": body([]),
             "signature": {"inputs": [{}, {}], "output": {}}},
            {"def_id": 1, "item_meta": meta(name("hr", "supply"), span(9, 0, 9, 87)), "body": body([call]),
             "signature": {"inputs": [{}, {}], "output": {}}},
            {"def_id": 2, "item_meta": meta(name("hr", impl=0) + [{"Ident": ["call_mut", 0]}], span(8, 0, 8, 67)),
             "body": body([]), "signature": {"inputs": [{}, {}], "output": {}}},
            {"def_id": 3, "item_meta": meta(name("hr", "borrow", impl=1) + [{"Ident": ["call_mut", 0]}],
                                            span(10, 80, 10, 95)), "body": body([]),
             "signature": {"inputs": [{}, {}], "output": {}}},
        ]}}


class FnItemEta(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.ws = self.root / "ws"
        (self.ws / "src").mkdir(parents=True)
        (self.ws / "src/lib.rs").write_text(SOURCE)
        (self.ws / "target").mkdir()
        (self.ws / "target/big").write_text("build output")
        self.llbc = self.root / "contract.llbc"
        self.llbc.write_text(json.dumps(llbc()))

    def failed(self, text=LOG):
        log = self.root / "aeneas.log"
        log.write_text(text)
        return dict(stages=[dict(stage="charon", status="passed"),
                            dict(stage="aeneas", status="failed", log=str(log))])

    def test_failed_shims_reads_only_the_rejected_function_items(self):
        self.assertEqual(eta.failed_shims(self.failed()), {("src/lib.rs", 8, 0, 8, 67)})
        self.assertEqual(eta.failed_shims(self.failed("[Error] Unimplemented\n")), set())
        self.assertEqual(eta.failed_shims(dict(stages=[dict(stage="aeneas", status="passed")])), set())

    def test_plan_edits_only_the_rejected_argument(self):
        edits = eta.plan(self.llbc, self.ws, {APPLY})
        self.assertEqual(len(edits), 1)
        edit, = edits
        self.assertEqual((edit["file"], edit["span"], edit["function"], edit["arity"], edit["before"]),
                         ("src/lib.rs", list(SUPPLY), "hr::apply", 2, "apply"))
        self.assertEqual(edit["after"], "|__srbl_eta0, __srbl_eta1| apply(__srbl_eta0, __srbl_eta1)")
        # Negative controls: nothing named by the log, or a closure's own Fn* impl.
        self.assertEqual(eta.plan(self.llbc, self.ws, set()), [])
        self.llbc.write_text(json.dumps(llbc(call_impl=1)))
        self.assertEqual(eta.plan(self.llbc, self.ws, {APPLY, ("src/lib.rs", 10, 80, 10, 95)}), [])

    def test_ambiguous_argument_is_refused(self):
        (self.ws / "src/lib.rs").write_text(SOURCE.replace(
            "run_batch(&env, &entries, apply) }", "run_batch(&env, &[apply], apply) }"))
        with self.assertRaisesRegex(CheckError, "expected one function-item argument"):
            eta.plan(self.llbc, self.ws, {APPLY})

    def test_copy_record_and_tamper_checks(self):
        edits = eta.plan(self.llbc, self.ws, {APPLY})
        copy = self.root / "copy"
        record = eta.materialize(self.ws, edits, copy)
        self.assertFalse((copy / "target").exists(), "build outputs are not copied")
        text = (copy / "src/lib.rs").read_text()
        self.assertIn("run_batch(&env, &entries, |__srbl_eta0, __srbl_eta1| apply(__srbl_eta0, __srbl_eta1))", text)
        self.assertEqual(text.replace("|__srbl_eta0, __srbl_eta1| apply(__srbl_eta0, __srbl_eta1)", "apply", 1),
                         SOURCE, "only the planned argument changes")
        self.assertEqual(eta.recorded(copy), record)
        extra = eta.evidence(copy)
        self.assertEqual(extra["assumptions"], [eta.ASSUMPTION])
        self.assertEqual(extra["source_rewrite"]["files"][0]["original_sha256"], digest(self.ws / "src/lib.rs"))
        merged = eta.merge(dict(assumptions=["other"]), copy)
        self.assertEqual(merged["assumptions"], ["other", eta.ASSUMPTION])
        again = eta.rematerialize(self.ws, extra["source_rewrite"], self.root / "again")
        self.assertEqual(again["files"], record["files"])
        self.assertIsNone(eta.recorded(self.ws))
        (copy / "src/lib.rs").write_text(text + "\n")
        with self.assertRaisesRegex(CheckError, "differs from its record"):
            eta.recorded(copy)
        (copy / "src/lib.rs").write_text(text)
        (self.ws / "src/lib.rs").write_text(SOURCE + "\n")
        with self.assertRaisesRegex(CheckError, "differs from its record"):
            eta.evidence(copy)
        with self.assertRaisesRegex(CheckError, "changed source"):
            eta.rematerialize(self.ws, extra["source_rewrite"], self.root / "third")

    def test_copy_inside_the_workspace_does_not_recurse(self):
        edits = eta.plan(self.llbc, self.ws, {APPLY})
        inner = self.ws / "runs" / "scan" / "eta-1-workspace"
        eta.materialize(self.ws, edits, inner)
        self.assertFalse((inner / "runs").exists())

    def test_evidence_states_the_eta_copy(self):
        edits = eta.plan(self.llbc, self.ws, {APPLY})
        copy = self.root / "copy"
        eta.materialize(self.ws, edits, copy)
        evidence = scan.annotate_rewrite(dict(rust="hr::supply", reachable_ids=[]), dict(source_copy=str(copy)))
        self.assertEqual(evidence["assumptions"], [eta.ASSUMPTION])
        self.assertEqual(evidence["source_rewrite"]["edits"][0]["before"], "apply")

    @unittest.skipUnless(os.environ.get("SRBL_DIVERGING_E2E") == "1" and shutil.which("charon")
                         and shutil.which("aeneas"), "pinned Charon and Aeneas integration")
    def test_pinned_aeneas_translates_after_eta(self):
        (self.ws / "Cargo.toml").write_text('[package]\nname = "hr"\nversion = "0.1.0"\nedition = "2021"\n'
                                           '[lib]\npath = "src/lib.rs"\n[workspace]\n')
        (self.ws / "Cargo.lock").write_text('version = 3\n[[package]]\nname = "hr"\nversion = "0.1.0"\n')
        # Negative control: a function item whose shim translates is never rewritten.
        (self.ws / "src/lib.rs").write_text(SOURCE + "pub fn double(x: u32) -> u32 { x * 2 }\n"
                                            "pub fn mapped(x: Option<u32>) -> Option<u32> { x.map(double) }\n")
        failed, _ = scan.scan_extract("native", self.ws, self.root / "body-1", 600, ["--offline"],
                                      start_from="hr::supply")
        self.assertEqual(failed["status"], "failed")
        self.assertEqual(eta.failed_shims(failed), {APPLY})
        metadata = dict(target_directory=str(self.ws / "target"))
        attempt, functions = scan._retry_eta(self.ws, self.root / "eta-1", metadata, failed, 600, ["--offline"])
        self.assertEqual(attempt["status"], "generated", attempt)
        self.assertEqual([e["function"] for e in attempt["source_rewrite"]["edits"]], ["hr::apply"])
        self.assertTrue(any(f["name"] == "supply" for f in functions))
        clean, _ = scan.scan_extract("native", self.ws, self.root / "body-2", 600, ["--offline"],
                                     start_from="hr::mapped")
        self.assertEqual(clean["status"], "generated")
        self.assertEqual(eta.failed_shims(clean), set())


if __name__ == "__main__":
    unittest.main()
