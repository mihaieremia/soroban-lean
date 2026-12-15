"""Portable replay checks, using a toy archive for fast policy coverage."""
import json
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
from zipfile import ZipFile

from srbl_core import __version__, bundle, provenance
from srbl_core.execution import CheckError, write_json


class BundleTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = self.root = Path(tmp.name)
        self.args = SimpleNamespace(run=root, out=root / "fee.srbl")
        self.replay = SimpleNamespace(bundle=self.args.out, out=root / "replay", soroban_lean=root,
                                      technical=False, require=[])
        self.example = {"fee/goals.json": b'{}', "fee/additional/theorems.lock.json": b'{"sha256":{}}'}
        inputs = {}
        for name, path in [("manifest", "exact-fee.json"), ("proof", "additional/ExactFee.lean"),
                           ("signatures", "additional/Signatures.lean"), ("contract", "contract/Cargo.toml"),
                           ("audit", "aeneas/Cargo.toml"), ("rust/contract/src/lib.rs", "contract/src/lib.rs"),
                           ("audit/Cargo.lock", "aeneas/Cargo.lock"), ("contract/Cargo.lock", "contract/Cargo.lock"),
                           ("lean/lakefile.toml", "lean/lakefile.toml")]:
            self.example["fee/" + path] = path.encode()
            inputs[name] = bundle._sha(path.encode())
        self.enter_patch(patch.object(bundle, "_example", return_value=self.example))
        self.enter_patch(patch.dict(os.environ))
        (root / "implementation").mkdir()
        (root / "implementation/contract.wasm").write_bytes(b"fixture")
        inputs["wasm"] = bundle._sha(b"fixture")
        write_json(root / "review-draft.json", {"inputs": inputs, "subject": {"goals": {}, "additional_scopes": []}})
        write_json(root / "evidence.json", {"statement_lock": {}})
        for name in ("report.json", "provenance.json"):
            write_json(root / name, {})
        write_json(root / "result.json", {"format": "srbl-result-v2", "version": __version__, "run": str(root),
                   "technical": True, "exit_code": 0, "tools": {},
                   "artifacts": {name: bundle._sha((root / name).read_bytes()) for name in bundle.REPORTS}})

    def enter_patch(self, context):
        context.start()
        self.addCleanup(context.stop)

    def test_exact_members_repeatability_and_no_overwrite(self):
        (self.root / "private.txt").write_text("never copy")
        first = bundle.bundle(self.args)
        with self.assertRaises(FileExistsError):
            bundle.bundle(self.args)
        second = bundle.bundle(SimpleNamespace(run=self.root, out=self.root / "other.srbl"))
        self.assertEqual(first["sha256"], second["sha256"])
        files, record, _ = bundle._read(self.args.out, self.example)
        self.assertNotIn("run", record)
        self.assertEqual(set(files), {*self.example, *bundle.REPORTS, "result.json"})

    def test_extra_member_or_changed_run_is_rejected(self):
        bundle.bundle(self.args)
        with ZipFile(self.args.out, "a") as archive:
            archive.writestr("extra", b"unrelated")
        with self.assertRaisesRegex(CheckError, "bundle member"):
            bundle._read(self.args.out, self.example)
        (self.root / "implementation/contract.wasm").write_bytes(b"different")
        with self.assertRaisesRegex(CheckError, "changed run artifact"):
            bundle.bundle(self.args)

    def test_changed_proof_rejected_even_with_new_digest_index(self):
        bundle.bundle(self.args)
        with ZipFile(self.args.out) as archive:
            data = {n: archive.read(n) for n in archive.namelist()}
        idx = json.loads(data.pop("bundle.json"))
        name = "fee/additional/ExactFee.lean"
        data[name] = b"changed"
        idx["sha256"][name] = bundle._sha(data[name])
        with ZipFile(self.args.out, "w") as archive:
            for n, value in data.items():
                archive.writestr(n, value)
            archive.writestr("bundle.json", json.dumps(idx))
        with self.assertRaisesRegex(CheckError, "installed wheel"):
            bundle._read(self.args.out, self.example)

    def test_missing_cache_is_actionable(self):
        bundle.bundle(self.args)
        with self.assertRaisesRegex(CheckError, "lake exe cache get"):
            bundle.recheck(self.replay)
        failure = json.loads((self.replay.out / "result.json").read_bytes())
        self.assertEqual((failure["stage"], failure["exit_code"], failure["claims"]), ("prepare", 2, []))
        self.assertIn("lake exe cache get", failure["diagnostics"][0])

    def test_saved_success_never_replaces_fresh_failure(self):
        bundle.bundle(self.args)
        with patch.object(bundle, "_project", return_value=self.root), patch.object(bundle, "check") as check:
            check.return_value = {"claims": [], "exit_code": 2, "diagnostics": ["missing tool"]}
            data = bundle.recheck(self.replay)
            check.assert_called_once()
            self.assertFalse(check.call_args.args[0].technical)
            self.assertEqual(data["exit_code"], 2)
            self.assertIn("missing tool", data["diagnostics"])

    def test_llbc_relocation_preserves_import_identity_and_body(self):
        alias = self.root / "checkout"
        alias.symlink_to(self.root.resolve(), target_is_directory=True)
        path = self.root / "contract.llbc"
        (self.root / "lib.rs").write_text("source")

        def identity(prefix, body):
            files = [{"id": 0, "crate_name": "audit", "name": {"Local": "lib.rs"}, "contents": "source"},
                     {"id": 1, "crate_name": "shim", "contents": body,
                      "name": {"Local": prefix + "/aeneas-bridge/rust/shim/src/lib.rs"}}]
            write_json(path, {"has_errors": False, "translated": {"crate_name": "audit", "options": {},
                       "target_information": [], "trait_decls": [], "trait_impls": [], "fun_decls": [], "files": files}})
            package = {"crate": "audit", "source": "lib.rs"}
            issues = []
            provenance._llbc(path, alias, alias, package, issues)
            self.assertFalse(issues)
            return package["llbc_fingerprint"]

        self.assertEqual(identity("/a", "import"), identity("/b", "import"))
        self.assertNotEqual(identity("/a", "import"), identity("/a", "new body"))


if __name__ == "__main__":
    unittest.main()
