"""No conditional wrapper can become proof-usable native scan evidence."""
from copy import deepcopy
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.boundary_translation import _identify, _verified, _without_failures
from srbl_core.execution import CheckError, digest, run
from srbl_core.scan import scan_extract
from srbl_core.translation_recovery import recover_scan


def fn(number, path, line, calls, *, local=True):
    return dict(id=number, name=path.split("::")[-1], local=local, public=True,
                file="src/lib.rs" if local else "sdk.rs", line=line, body_available=local, path=path,
                calls=calls, unresolved_calls=0, lean_candidates=[path.replace("::", ".")],
                span=dict(beg=dict(line=line, col=0), end=dict(line=line, col=20)))


def scan_for(root, attempt, target):
    generated = {k: target[k] for k in ("path", "file", "line", "local", "body_available")}
    row = dict(name="double", abi=dict(name="double"), status="adapter_required", evidence=[],
               blockers=[dict(kind="aeneas")], diagnostics=[], generated_roots=[generated])
    project = dict(endpoints=[row], attempts=[attempt], project=dict(feature_flags=[]))
    pin = digest(root / "Cargo.lock")
    return dict(workspace=str(root), status="completed", counts=dict(translated=0, adapter_required=1),
                lockfile=dict(before_sha256=pin, after_sha256=pin), packages={"sample": project})


class Boundaries(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "Cargo.lock").write_text("locked")
        self.raw = fn(1, "sample::__Sample__double__invoke_raw", 4, [2])
        self.target = fn(2, "sample::double", 1, [3, 4])
        self.local = fn(3, "sample::amount", 2, [])
        self.sdk = fn(4, "soroban_sdk::storage", 8, [], local=False)
        self.original = [self.raw, self.target, self.local, self.sdk]
        self.scan = scan_for(self.root, dict(mode="native", status="failed", stages=[]), self.target)
        self.row = self.scan["packages"]["sample"]["endpoints"][0]
        self.identity, _ = _identify(self.row, self.original, {f["id"]: f for f in self.original})
        self.scoped = [dict(self.raw, id=22, calls=[30]), dict(self.target, id=30, calls=[31, 32]),
                       dict(self.local, id=31, body_available=False), dict(self.sdk, id=32)]
        self.declarations = {self.identity["span"]: [("sample.double", "a" * 64)]}

    def verify(self, rows):
        return _verified(self.row, self.identity, rows, {f["id"]: f for f in rows}, self.declarations, None)

    def test_scoped_identity_with_opaque_helpers(self):
        item = self.verify(self.scoped)
        self.assertEqual(item["status"], "conditional")
        self.assertEqual(item["local_helpers"], ["sample::amount"])
        self.assertEqual(item["external_calls"], ["soroban_sdk::storage"])
        self.assertEqual((item["proof"], item["correspondence"]), ("open", "open"))

    def test_rejects_root_dispatcher_and_dependency_drift(self):
        for index, replacement in [(0, dict(calls=[])), (1, dict(calls=[31])),
                                   (1, dict(lean_candidates=["sample.another"])),
                                   (1, dict(body_available=False)), (1, dict(unresolved_calls=1)),
                                   (2, dict(path="sample::other")), (3, dict(file="changed.rs"))]:
            methods = deepcopy(self.scoped)
            methods[index].update(replacement)
            with self.subTest(replacement=replacement), self.assertRaises(CheckError):
                self.verify(methods)
        self.declarations[self.identity["span"]].append(("sample.double", "b" * 64))
        with self.assertRaises(CheckError):
            self.verify(self.scoped)

    def test_conditionals_leave_native_counts_and_blockers(self):
        def attempt(workspace, package, project, rows, out):
            rows[0]["boundary_translation"] = self.verify(self.scoped)

        with patch("srbl_core.translation_recovery.recover_boundaries", side_effect=attempt):
            result = recover_scan(self.scan, self.root, self.root / "repair", None, 2)
        self.assertEqual(result["counts"], self.scan["counts"])
        row = result["packages"]["sample"]["endpoints"][0]
        self.assertEqual(result["boundary_translations"], 1)
        self.assertFalse(row["evidence"])
        self.assertNotIn("boundary_translation", self.row)
        self.assertEqual(row["blockers"][0]["kind"], "aeneas")

    def test_skip_codec_and_lock_changes(self):
        for codec in (True, False):
            with patch("srbl_core.translation_recovery.recover_boundaries") as retry:
                if codec:
                    self.row["codec_translation"] = dict(status="conditional")
                else:
                    del self.row["codec_translation"]
                    (self.root / "Cargo.lock").write_text("changed")
                recover_scan(self.scan, self.root, self.root / "repair", None, 2)
                retry.assert_not_called()

    def test_failed_span_filter(self):
        path = self.root / "aeneas.log"
        path.write_text("Source: 'src/lib.rs', lines 1:4-1:20\n")
        rows = [(self.row, self.identity)]
        self.assertEqual(_without_failures(rows, path), [])
        path.write_text("Source: 'src/another.rs', lines 1:4-1:20\n")
        self.assertEqual(_without_failures(rows, path), rows)


if os.getenv("SRBL_REPAIR_E2E") == "1":
    class Toolchain(unittest.TestCase):
        def test_preserve_original_root_with_unsupported_helper(self):
            with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, {"CARGO_NET_OFFLINE": "true"}):
                os.environ.pop("CARGO_TARGET_DIR", None)
                base = Path(tmp)
                root = base / "workspace"
                (root / "src").mkdir(parents=True)
                (root / "Cargo.toml").write_text(
                    '[package]\nname="sample"\nversion="0.1.0"\nedition="2021"\n[workspace]\n')
                (root / "src/lib.rs").write_text(
                    "pub fn double(x: u32) -> u32 { amount(x) }\n"
                    "fn amount(x: u32) -> u32 { ((x as f64) * 2.0) as u32 }\n"
                    "#[allow(non_snake_case)]\n"
                    "pub fn __Sample__double__invoke_raw(x: u32) -> u32 { double(x) }\n")
                run(["cargo", "generate-lockfile", "--offline"], root)
                attempt, methods = scan_extract("native", root, base / "full", 90, ["--locked", "--lib"])
                self.assertEqual(attempt["status"], "failed")
                target, = [f for f in methods if f["path"] == "sample::double"]
                scan = scan_for(root, attempt, target)
                fixed = recover_scan(scan, root, base / "repair", None, 2)
                self.assertEqual(fixed["counts"], scan["counts"])
                row = fixed["packages"]["sample"]["endpoints"][0]
                self.assertEqual(fixed["boundary_translations"], 1, row)
                self.assertEqual(row["boundary_translation"]["local_helpers"], ["sample::amount"])
                self.assertEqual(row["boundary_translation"]["root"], "sample.double")
                self.assertFalse(row["evidence"])


class TranslationReceipt(unittest.TestCase):
    def test_modified_conditional_artifact_rejected(self):
        from srbl_core import hybrid
        from srbl_core.evidence import fingerprint
        from srbl_core.execution import write_json
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp).resolve()
            lean = out / "translation-repair/p/boundary/batch-1/EndpointScan/Funs.lean"
            lean.parent.mkdir(parents=True)
            lean.write_text("def f := 0")
            scan = out / "scan/p/codec-2/contract.llbc"
            scan.parent.mkdir(parents=True)
            scan.write_text("{}")
            pins = {str(f.relative_to(out)): digest(f) for f in hybrid._translation_artifacts(out)}
            self.assertEqual(len(pins), 2)
            receipt = dict(format=hybrid.FORMAT, artifacts=pins)
            write_json(out / "hybrid.json", dict(receipt, sha256=fingerprint(receipt)))
            hybrid._receipt(out)
            lean.write_text("def f := 1")
            with self.assertRaisesRegex(CheckError, "changed evidence"):
                hybrid._receipt(out)
