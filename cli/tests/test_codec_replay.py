"""Fresh codec replay controls. Set SRBL_E2E=1 to rebuild Lean imports twice."""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import codec_replay as c
from srbl_core.execution import CheckError, digest
from srbl_core.lean import theorem_commands


LIBRARY = Path(__file__).resolve().parents[2]
SCHEMA = dict(types=[
    dict(kind="struct", name="Position",
         fields=[dict(name="amount", type="i128"), dict(name="epoch", type="u32")]),
    dict(kind="struct", name="Book",
         fields=[dict(name="records", type=dict(kind="Map", args=["Address", "Position"]))]),
    dict(kind="enum", name="DataKey",
         variants=[dict(name="Account", args=["Address"]), dict(name="Total", args=[])])
], diagnostics=[])


class CodecReplay(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name) / "evidence"
        self.plan = c._plan(SCHEMA)
        self.build = dict(statements={n: "a" * 64 for n in self.plan["theorems"]},
                          proof="b" * 64, lean_toolchain="test",
                          dependencies={"lean-toolchain": digest(LIBRARY / "lean-toolchain")})

    def test_pins_both_fresh_runs(self):
        with patch.object(c, "_build", return_value=self.build) as build:
            r = c.replay(SCHEMA, LIBRARY, self.out, expected=self.build["statements"])
        self.assertEqual(sorted(x.args[1] for x in build.call_args_list),
                         [self.out / "initial", self.out / "replay"])
        self.assertEqual(r["status"], "replayed")
        self.assertEqual((r["sdk_correspondence"], r["host_correspondence"]), ("open", "open"))
        self.assertEqual(r, json.loads((self.out / "report.json").read_text()))
        with self.assertRaises(FileExistsError):
            c.replay(SCHEMA, LIBRARY, self.out)

    def test_repeated_trusted_generator(self):
        from unittest.mock import Mock
        generate = Mock(return_value=self.plan)
        with patch.object(c, "_build", return_value=self.build):
            result = c._replay(SCHEMA, LIBRARY, self.out, generator=generate, scope="trait_model")
        self.assertEqual(generate.call_count, 2)
        self.assertEqual(result["scope"], "trait_model")
        self.assertEqual(result["sdk_correspondence"], "open")

    def test_preserve_missing_declarations(self):
        with patch.object(c, "_build", return_value=self.build):
            r = c.replay(dict(SCHEMA, diagnostics=["missing type"]), LIBRARY, self.out)
        self.assertEqual((r["status"], r["diagnostics"]), ("partial", ["missing type"]))

    def test_empty_schema_does_not_pass(self):
        with patch.object(c, "_build") as build:
            r = c.replay(dict(types=[], diagnostics=[]), LIBRARY, self.out)
        build.assert_not_called()
        self.assertEqual((r["status"], r["statements"]), ("open", {}))
        self.assertTrue(r["diagnostics"])

    def test_session_keeps_trees_independent_and_discards_cache(self):
        with patch.object(c, "_build", return_value=self.build) as build:
            with c.session():
                c.replay(SCHEMA, LIBRARY, self.out)
                c.replay(SCHEMA, LIBRARY, self.out.parent / "other")
        trees = {x.args[1]: x.args[3] for x in build.call_args_list}
        self.assertNotEqual(trees[self.out / "initial"][0], trees[self.out / "replay"][0])
        for stage in ("initial", "replay"):
            first = trees[self.out / stage]
            self.assertIs(first, trees[self.out.parent / "other" / stage])
            self.assertFalse(first[0].parent.exists())

    def test_reextract_before_publishing_wasm(self):
        wasm = self.out.parent / "subject.wasm"
        wasm.write_bytes(b"synthetic")
        current = dict(SCHEMA, wasm_sha256=digest(wasm))
        with patch.object(c, "_build", return_value=self.build), patch(
                "srbl_core.type_compiler.extract", side_effect=[current, dict(current, types=[])]):
            with self.assertRaisesRegex(CheckError, "changed contract types"):
                c.replay_wasm(wasm, LIBRARY, self.out)
        self.assertFalse((self.out / "report.json").exists())

    def test_wasm_hash_mismatch(self):
        wasm = self.out.parent / "subject.wasm"
        wasm.write_bytes(b"synthetic")
        with patch("srbl_core.type_compiler.extract", return_value=dict(SCHEMA, wasm_sha256="0" * 64)):
            with self.assertRaisesRegex(CheckError, "changed codec input"):
                c.replay_wasm(wasm, LIBRARY, self.out)
        self.assertFalse(self.out.exists())

    def test_changed_evidence(self):
        for key in ("proof", "dependencies", "statements", "lean_toolchain", "theorem_dependencies_sha256"):
            with self.subTest(key=key), patch.object(c, "_build", side_effect=[
                self.build, dict(self.build, **{key: "changed"})
            ]), self.assertRaisesRegex(CheckError, "changed during replay"):
                c.replay(SCHEMA, LIBRARY, self.out / key)
            self.assertFalse((self.out / key / "report.json").exists())

    def test_changed_statement_lock(self):
        locks = dict(self.build["statements"])
        name = next(iter(locks))
        controls = [({}, "added"), (dict(locks, Absent="a" * 64), "missing"),
                    (dict(locks, **{name: "b" * 64}), "changed")]
        for expected, label in controls:
            with self.subTest(label=label), patch.object(c, "_build", return_value=self.build):
                with self.assertRaisesRegex(CheckError, rf"lock mismatch: .*{label} \['"):
                    c.replay(SCHEMA, LIBRARY, self.out / label, expected=expected)

    def test_changed_inputs(self):
        modified = dict(self.build, dependencies={"lean-toolchain": "0" * 64})
        with patch.object(c, "_build", return_value=modified), self.assertRaisesRegex(CheckError, "inputs"):
            c.replay(SCHEMA, LIBRARY, self.out)

    def test_module_and_theorem_audit_required(self):
        for directive in ("#assert_module_standard_axioms", "#audit_local_soroban_theorem",
                          "#emit_soroban_theorem_type"):
            with self.subTest(directive=directive), self.assertRaisesRegex(CheckError, "audit"):
                c._check_audits(self.plan["source"].replace(directive, ""), self.plan["theorems"])

    def test_no_changed_generation(self):
        changed = dict(self.plan, source=self.plan["source"] + "-- changed")
        with patch.object(c, "_build", return_value=self.build), patch.object(c, "_plan",
                side_effect=[self.plan, changed]), self.assertRaisesRegex(CheckError, "generation changed"):
            c.replay(SCHEMA, LIBRARY, self.out)

    @unittest.skipUnless(os.environ.get("SRBL_E2E") == "1", "requires installed Lean")
    def test_clean_build_and_replay(self):
        with c.session(), patch.dict(os.environ, {"LEAN_PATH": "/unusable", "LEAN_SRC_PATH": "/unusable"}):
            result = c.replay(SCHEMA, LIBRARY, self.out)
            again = self.out.parent / "another"
            repeated = c.replay(SCHEMA, LIBRARY, again, expected=result["statements"])
            self.assertEqual(result, repeated)
            self.assertFalse((again / "initial" / "build").exists())
            self.assertFalse((again / "replay" / "build").exists())
            self.assertFalse((self.out / result["log"]).samefile(again / repeated["log"]))
        self.assertEqual(result["status"], "replayed")
        self.assertEqual(set(result["statements"]), set(self.plan["theorems"]))
        for typ in ("Book", "Position", "DataKey"):
            for law in ("roundtrip", "injective", "decode_valid", "normalize_error", "word_export", "word_error"):
                self.assertIn(f"SrblTypes.T_{typ}.codec_{law}", result["statements"])
        self.assertRegex(result["theorem_dependencies_sha256"], r"^[a-f0-9]{64}$")
        self.assertIn("SorobanLean/ProofAudit.lean", result["dependencies"])
        self.assertIn("SorobanLean/SDK/CollectionCodecs.lean", result["dependencies"])
        self.assertEqual(digest(self.out / result["source"]), digest(self.out / result["replay_source"]))

    @unittest.skipUnless(os.environ.get("SRBL_E2E") == "1", "requires installed Lean")
    def test_dependency_graph_and_clean_session_invalidation(self):
        from srbl_core.theorem_registry import dependency_commands
        names = ["Example.first", "Example.second"]
        source = ("import SorobanLean.ProofAudit\ntheorem Example.first : True := trivial\n"
                  "theorem Example.second : True := Example.first\n"
                  + theorem_commands(names, True) + "\n" + dependency_commands(names)
                  + "\n#assert_module_standard_axioms\n")
        plan = dict(source=source, theorems=names)
        tree = (self.out.parent / "tree", {})
        result = c._build(LIBRARY, self.out, plan, tree)
        log = (self.out / "CodecProof.log").read_text()
        uses = c.theorem_uses(log, result["statements"])
        self.assertEqual(uses["Example.second"]["edges"], ["Example.first"])
        self.assertEqual(result["theorem_dependencies_sha256"], c.fingerprint(uses))
        (tree[0] / "SorobanLean/ProofAudit.olean").write_bytes(b"stale")
        with self.assertRaisesRegex(CheckError, "changed codec dependency"):
            c._build(LIBRARY, self.out.parent / "changed", plan, tree)

    @unittest.skipUnless(os.environ.get("SRBL_E2E") == "1", "requires installed Lean")
    def test_reject_unapproved_axiom(self):
        names = ["Example.unsound"]
        source = ("import SorobanLean.ProofAudit\naxiom unapproved : False\n"
                  "theorem Example.unsound : False := unapproved\n"
                  + theorem_commands(names, True) + "\n#assert_module_standard_axioms\n")
        with self.assertRaises(CheckError):
            c._build(LIBRARY, self.out, dict(source=source, theorems=names))
        self.assertIn("unsupported axioms", (self.out / "CodecProof.log").read_text())


if __name__ == "__main__":
    unittest.main()
