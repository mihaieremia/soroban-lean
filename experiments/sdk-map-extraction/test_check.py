"""Structural controls for the pinned SDK extraction. Full replay uses check.py --controls."""
import json
from pathlib import Path
import tempfile
import unittest

import check
from srbl_core.execution import CheckError


class BodyTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "contract.llbc"
        self.files = [
            {"id": i, "crate_name": "soroban_sdk",
             "name": {"Local": f"/registry/soroban-sdk-30.0.0/src/{module}.rs"}}
            for i, module in enumerate(("map", "unwrap"))]
        self.methods = {}
        for name, line in dict(check.METHODS, unwrap_infallible=69, unwrap_optimized=39,
                               checked=20, read=12, write=4).items():
            span = dict(file_id=int(name.startswith("unwrap")), beg=dict(line=line))
            meta = dict(is_local=name in ("write", "read", "checked"), name=[dict(Ident=[name])],
                        span=dict(Untagged=dict(data=span)))
            self.methods[name] = dict(item_meta=meta, body=dict(Structured=[]))
        self.options = dict(opaque=[], dest_dir="output", dest_file="example")
        self.target = "native"
        self.base = self.evaluate()

    def evaluate(self, wasm=False):
        data = dict(has_errors=False, translated=dict(
            files=self.files, options=self.options, fun_decls=list(self.methods.values()),
            target_information=[dict(key=check.TARGETS[self.target])]))
        self.path.write_text(json.dumps(data))
        return check.check_body(self.path, wasm)

    def test_digest_binds_body_not_destination(self):
        self.options.update(dest_dir="other", dest_file="other")
        self.assertEqual(self.base, self.evaluate())
        self.methods["try_get"]["body"]["Structured"].append("different lookup")
        self.assertNotEqual(self.base, self.evaluate())

    def test_missing_conversion_closure(self):
        self.methods["call_once"]["body"] = "Opaque"
        with self.assertRaisesRegex(CheckError, "missing SDK"):
            self.evaluate()

    def test_local_copy_does_not_count(self):
        self.methods["set"]["item_meta"]["is_local"] = True
        with self.assertRaisesRegex(CheckError, "missing SDK"):
            self.evaluate()

    def test_target_drift(self):
        self.target = "wasm"
        with self.assertRaisesRegex(CheckError, "unexpected compiler target"):
            self.evaluate()

    def test_control_requires_the_expected_claim(self):
        log = "unsolved goals MapRefinement.set_exact depends on unsupported axioms [sorryAx]"
        self.assertTrue(check.rejected_control(log, 1, "native-negative"))
        self.assertFalse(check.rejected_control(log, 0, "native-negative"))
        self.assertFalse(check.rejected_control(log, 1, "wasm-negative"))

    def test_wrong_version(self):
        self.files[0]["name"]["Local"] = "/registry/soroban-sdk-29.0.1/src/map.rs"
        with self.assertRaisesRegex(CheckError, "unexpected body"):
            self.evaluate()

    def test_only_wasm_allows_modeled_unwrap(self):
        self.methods["unwrap_optimized"]["body"] = "Opaque"
        self.options["opaque"] = [check.OPAQUE]
        self.target = "wasm"
        self.assertNotEqual(self.base, self.evaluate(wasm=True))
        self.target = "native"
        with self.assertRaisesRegex(CheckError, "missing SDK"):
            self.evaluate()
        self.target = "wasm"
        self.options["opaque"].append("soroban_sdk::map")
        with self.assertRaisesRegex(CheckError, "changed opaque boundary"):
            self.evaluate(wasm=True)


if __name__ == "__main__":
    unittest.main()
