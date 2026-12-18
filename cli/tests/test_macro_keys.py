"""Controls for the extraction-only soroban-sdk-macros field-name table override."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import macro_keys as mk, scan
from srbl_core.execution import CheckError, digest

STRUCT = """fn derive() -> TokenStream {
    quote! {
        const KEYS: [&'static str; #field_count_usize] = [#(#field_names),*];
        env.map_unpack_to_slice(map, &KEYS, &mut vals)?;
    }
}
fn into() -> TokenStream {
    quote! { const KEYS: [&'static str; #field_count_usize] = [#(#field_names),*]; }
}
"""
EVENT = "quote! { const KEYS: [&'static str; #data_params_count] = [#(#data_strs_sorted),*]; }\n"
CONTRACT = 'const USER: [&\'static str; 2] = ["a", "b"];\n#[contracttype] pub struct S { pub a: u32 }\n'


class MacroKeys(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.registry = self.root / "registry" / "soroban-sdk-macros-28.0.0"
        (self.registry / "src").mkdir(parents=True)
        (self.registry / "Cargo.toml").write_text("[package]\n")
        (self.registry / "src/derive_struct.rs").write_text(STRUCT)
        (self.registry / "src/derive_event.rs").write_text(EVENT)
        self.ws = self.root / "ws"
        (self.ws / "src").mkdir(parents=True)
        (self.ws / "src/lib.rs").write_text(CONTRACT)
        self.version = "28.0.0"
        self.source = mk.REGISTRY

    def metadata(self, argv, cwd, timeout=None):
        return json.dumps(dict(packages=[dict(name="soroban-sdk-macros", version=self.version, source=self.source,
                                              manifest_path=str(self.registry / "Cargo.toml"))]))

    def prepare(self, out="keys"):
        with patch.object(mk, "run", side_effect=self.metadata):
            return mk.prepare(self.ws, 30, cache=self.root / out)

    def test_only_the_generated_tables_change(self):
        before = digest(self.ws / "src/lib.rs")
        args, record = self.prepare()
        crate = Path(record["path"])
        self.assertEqual(crate.parent, (self.root / "keys").resolve())
        self.assertEqual(crate.name, "28.0.0-" + record["tree_sha256"][:16])
        self.assertEqual(args, ("--config", "paths=" + json.dumps([str(crate)])))
        self.assertIn("differs from the code compiled to the deployed Wasm", mk.ASSUMPTION)
        struct = (crate / "src/derive_struct.rs").read_text()
        self.assertEqual(struct.count("#[allow(non_snake_case)] let KEYS: [&str; #field_count_usize]"), 2)
        self.assertNotIn("const KEYS", struct)
        self.assertEqual(struct.replace("#[allow(non_snake_case)] let KEYS: [&str;",
                                        "const KEYS: [&'static str;"), STRUCT)
        self.assertIn("let KEYS: [&str; #data_params_count]", (crate / "src/derive_event.rs").read_text())
        self.assertEqual([(f["file"], f["replaced"]) for f in record["files"]],
                         [("src/derive_struct.rs", 2), ("src/derive_event.rs", 1)])
        # Negative control: user-written constant tables and the registry copy are untouched.
        self.assertEqual(digest(self.ws / "src/lib.rs"), before)
        self.assertEqual((self.registry / "src/derive_struct.rs").read_text(), STRUCT)
        self.assertEqual(mk.recorded(crate), record)

    def test_unknown_or_changed_macros_fail_closed(self):
        self.version = "27.0.0"
        _, record = self.prepare("a")
        self.assertEqual(record["version"], "27.0.0")
        self.version = "19.0.0"
        with self.assertRaisesRegex(CheckError, "unsupported"):
            self.prepare("a-old")
        self.version, self.source = "28.0.0", "git+https://example.invalid/sdk"
        with self.assertRaisesRegex(CheckError, "unsupported"):
            self.prepare("b")
        self.source = mk.REGISTRY
        (self.registry / "src/derive_struct.rs").write_text(STRUCT + STRUCT)
        with self.assertRaisesRegex(CheckError, "does not match the known table"):
            self.prepare("c")

    def test_record_is_verified_and_stated(self):
        _, record = self.prepare()
        crate = Path(record["path"])
        self.assertEqual(self.prepare()[1], record, "a second patch reuses the verified cached crate")
        merged = mk.merge(dict(assumptions=["other"]), crate)
        self.assertEqual(merged["assumptions"], ["other", mk.ASSUMPTION])
        self.assertEqual(merged["macro_override"], mk.summary(record))
        evidence = scan.annotate_rewrite(dict(rust="p::f", reachable_ids=[]), dict(macro_crate=str(crate)))
        self.assertEqual(evidence["assumptions"], [mk.ASSUMPTION])
        self.assertIsNone(mk.recorded(self.root))
        (crate / "src/extra.rs").write_text("// added\n")
        with self.assertRaisesRegex(CheckError, "tree digest"):
            mk.recorded(crate)
        (crate / "src/extra.rs").unlink()
        patched = crate / "src/derive_struct.rs"
        patched.write_text(patched.read_text() + "\n")
        with self.assertRaisesRegex(CheckError, "differs from its record"):
            mk.recorded(crate)

    def test_cache_stays_outside_workspace_and_cargo_home(self):
        with patch.object(mk, "run", side_effect=self.metadata):
            with self.assertRaisesRegex(CheckError, "outside the workspace"):
                mk.prepare(self.ws, 30, cache=self.ws / ".srbl" / "macros")
            with patch.dict("os.environ", {"CARGO_HOME": str(self.root / "cargo")}):
                with self.assertRaisesRegex(CheckError, "outside the workspace"):
                    mk.prepare(self.ws, 30, cache=self.root / "cargo" / "registry" / "x")

    def test_scan_retry_reuses_one_override_per_package(self):
        calls = []

        def extract(mode, cwd, out, timeout, cargo_args=(), **kw):
            calls.append((out.name, list(cargo_args), kw))
            return dict(status="generated", mode=mode, stages=[]), []
        failed = dict(flags=dict(charon=["cargo", "--start-from", "p::f", "--opaque", "p::g"]))
        cache = {}
        with patch.object(mk, "run", side_effect=self.metadata), patch.object(scan, "scan_extract", side_effect=extract), \
                patch.object(mk, "cache_root", return_value=self.root / "cache"):
            first, _ = scan._retry_keys(self.ws, self.root / "pkg", cache, failed, 30, ["--locked"], self.root / "k1")
            scan._retry_keys(self.ws, self.root / "pkg", cache, failed, 30, ["--locked"], self.root / "k2")
        self.assertEqual([c[0] for c in calls], ["k1", "k2"])
        self.assertEqual(calls[0][1][:1], ["--locked"])
        self.assertEqual(calls[0][1][1], "--config")
        self.assertEqual(calls[0][2], dict(start_from=["p::f"], opaque=["p::g"], includes=[]))
        self.assertEqual(first["macro_override"]["version"], "28.0.0")
        self.version = "19.0.0"
        broken = {}
        with patch.object(mk, "run", side_effect=self.metadata), \
                patch.object(mk, "cache_root", return_value=self.root / "cache"):
            self.assertIsNone(scan._retry_keys(self.ws, self.root / "other", broken, failed, 30, [], self.root / "k3"))
        self.assertIn("unsupported", failed["keys_error"])

    def test_registry_mirror_path_reuses_cached_override(self):
        import shutil
        _, first = self.prepare("shared")
        mirror = self.root / "mirror" / "soroban-sdk-macros-28.0.0"
        shutil.copytree(self.registry, mirror)
        self.registry = mirror
        args, second = self.prepare("shared")
        self.assertEqual(second["path"], first["path"])
        self.assertEqual(second["tree_sha256"], first["tree_sha256"])
        self.assertEqual(second["files"], first["files"])
        self.assertNotEqual(second["source"], first["source"])
        self.assertEqual(args, ("--config", "paths=" + json.dumps([first["path"]])))

    def test_deleted_mirror_switches_to_new_registry(self):
        import shutil
        mirror1 = self.root / "mirror1" / "soroban-sdk-macros-28.0.0"
        mirror2 = self.root / "mirror2" / "soroban-sdk-macros-28.0.0"
        shutil.copytree(self.registry, mirror1)
        shutil.copytree(self.registry, mirror2)
        self.registry = mirror1
        _, first = self.prepare("shared_deleted")
        shutil.rmtree(mirror1)
        self.registry = mirror2
        args, second = self.prepare("shared_deleted")
        self.assertEqual(second["path"], first["path"])
        self.assertEqual(second["source"], str(mirror2))
        self.assertEqual(args, ("--config", "paths=" + json.dumps([first["path"]])))


if __name__ == "__main__":
    unittest.main()
