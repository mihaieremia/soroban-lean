"""One retry preserves the dispatcher and reachable-method evidence."""
from copy import deepcopy
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.execution import CheckError, digest, run
from srbl_core.native_extract import isolate
from srbl_core.scan import scan_extract
from srbl_core.translation_recovery import recover_scan, _identity
from srbl_core.translation_review import _declarations


def fn(number, path, line, calls):
    return dict(id=number, name=path.split("::")[-1], local=True, public=True,
                file="src/lib.rs", line=line, body_available=True, path=path, calls=calls,
                unresolved_calls=0, lean_candidates=[path.replace("::", ".")],
                span=dict(beg=dict(line=line, col=0), end=dict(line=line, col=20)))


def scan_for(root, attempt, target):
    generated = {k: target[k] for k in ("path", "file", "line", "local", "body_available")}
    row = dict(name="double", abi=dict(name="double"), status="adapter_required", evidence=[],
               blockers=[dict(kind="aeneas")], diagnostics=[], generated_roots=[generated])
    project = dict(endpoints=[row], attempts=[attempt], project=dict(feature_flags=[]))
    pin = digest(root / "Cargo.lock")
    return dict(workspace=str(root), status="completed", counts=dict(translated=0, adapter_required=1),
                lockfile=dict(before_sha256=pin, after_sha256=pin), packages={"sample": project})


class Recovery(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.root = self.base / "workspace"
        self.root.mkdir()
        (self.root / "Cargo.lock").write_text("locked")
        self.raw = fn(1, "sample::__Sample__double__invoke_raw", 4, [2])
        self.target = fn(2, "sample::double", 1, [3])
        self.helper = fn(3, "sample::add", 2, [])
        self.methods = [self.raw, self.target, self.helper]
        self.scan = scan_for(self.root, dict(mode="native", status="failed", stages=[]), self.target)
        self.row = self.scan["packages"]["sample"]["endpoints"][0]

    def test_graph_renumbering_and_changes(self):
        before = _identity(self.methods, self.row)
        client = fn(8, "sample::double", 6, [])
        self.assertEqual(before, _identity([*self.methods, client], self.row))
        scoped = [dict(self.raw, id=22, calls=[30]), dict(self.target, id=30, calls=[31]),
                  dict(self.helper, id=31)]
        self.assertEqual(before, _identity(scoped, self.row, True))
        scoped[1]["calls"] = []
        self.assertNotEqual(before, _identity(scoped, self.row, True))
        with self.assertRaises(CheckError):
            _identity([self.raw, self.target, dict(self.helper, body_available=False)], self.row)
        with self.assertRaises(CheckError):
            _identity([self.raw, self.target, dict(self.helper, lean_candidates=[])], self.row, True)
        with self.assertRaises(CheckError):
            _identity([self.raw, self.target, self.raw], self.row)

    def test_missing_inventory_preserves_blocker(self):
        before = deepcopy(self.scan)
        result = recover_scan(self.scan, self.root, self.base / "repair", None, 2)
        self.assertEqual(self.scan, before)
        row = result["packages"]["sample"]["endpoints"][0]
        self.assertEqual(row["status"], "adapter_required")
        self.assertEqual(row["blockers"][0]["kind"], "aeneas")
        self.assertIn("Charon", row["blockers"][-1]["detail"])

    def test_skip_resolved_and_reject_changed_lock(self):
        with patch("srbl_core.translation_recovery._retry_package") as retry:
            self.row["status"] = "translated"
            recover_scan(self.scan, self.root, self.base / "repair", None, 1)
            self.row["status"] = "adapter_required"
            (self.root / "Cargo.lock").write_text("changed")
            result = recover_scan(self.scan, self.root, self.base / "repair", None, 1)
            self.assertIn("lockfile", result["packages"]["sample"]["endpoints"][0]["blockers"][-1]["detail"])
            retry.assert_not_called()

    def test_private_helper_source_link(self):
        path = self.base / "Funs.lean"
        path.write_text("namespace sample\n/-- [sample::add]:\n"
                        "    Source: 'src/lib.rs', lines 2:0-2:39 -/\n"
                        "def add : Nat := 5\nend sample\n")
        self.assertEqual(_declarations(path)[("src/lib.rs", 2, 0, 2, 39)][0][0], "sample.add")


if os.getenv("SRBL_REPAIR_E2E") == "1":
    class Toolchain(unittest.TestCase):
        def test_dispatcher_recovery_then_normal_review(self):
            with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, {"CARGO_NET_OFFLINE": "true"}):
                os.environ.pop("CARGO_TARGET_DIR", None)
                base = Path(tmp)
                root = base / "workspace"
                (root / "src").mkdir(parents=True)
                (root / "Cargo.toml").write_text(
                    '[package]\nname="sample"\nversion="0.1.0"\nedition="2021"\n[workspace]\n')
                (root / "src/lib.rs").write_text(
                    "pub fn double(x: u32) -> u32 { add(x, x) }\n"
                    "fn add(x: u32, y: u32) -> u32 { x + y }\n"
                    "#[allow(non_snake_case)]\n"
                    "pub fn __Sample__double__invoke_raw(x: u32) -> u32 { double(x) }\n"
                    "pub fn display(x: f64) -> f64 { x * x }\n")
                run(["cargo", "generate-lockfile", "--offline"], root)
                attempt, methods = scan_extract("native", root, base / "full", 90, ["--locked", "--lib"])
                self.assertEqual(attempt["status"], "failed")
                target, = [f for f in methods if f["path"] == "sample::double"]
                scan = scan_for(root, attempt, target)
                fixed = recover_scan(scan, root, base / "repair", None, 3)
                row = fixed["packages"]["sample"]["endpoints"][0]
                self.assertEqual(row["status"], "translated", row)
                self.assertEqual(fixed["counts"], dict(translated=1, adapter_required=0))
                self.assertEqual(len(fixed["packages"]["sample"]["attempts"]), 2)
                name, origin = isolate(root, "sample", row, base / "independent")
                self.assertEqual(name, "sample.double")
                self.assertEqual(origin["translation_review"]["status"], "matched")
                self.assertEqual(len(origin["translation_review"]["declarations"]), 2)


if __name__ == "__main__":
    unittest.main()
