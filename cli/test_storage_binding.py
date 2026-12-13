"""Controls for automatically binding native Aeneas bodies to typed ledger actions."""
import copy
import json
import os
import shutil
from pathlib import Path
import tempfile
import unittest

from srbl_core import storage_binding as sb
from srbl_core import storage_records
from srbl_core.execution import CheckError
from srbl_core.evidence import fingerprint

ROOT = Path(__file__).resolve().parents[1]
ADDR = "soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvAddressConversionErrorNever"
ROW = "Position.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever"
KEY = "soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvKeyConversionErrorNever"
EXT = "soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever"
SCHEMA = dict(types=[dict(name="Position", kind="struct", fields=[dict(name="amount", type="i128")]),
                     dict(name="Key", kind="enum", variants=[
                         dict(name=tag, args=[]) for tag in ("Balances", "Count")])], diagnostics=[])
POSITION = dict(udt=dict(name="Position"))
MAP = dict(map=dict(key_type="address", value_type=POSITION))
ABI = dict(name="save", inputs=[dict(name="k", type="address"), dict(name="v", type=MAP)], outputs=[])
SOURCE = f"""namespace vault
def Store.save (env : soroban_sdk.env.Env) (k : soroban_sdk.address.Address)
  (v : soroban_sdk.map.Map soroban_sdk.address.Address Position) : Result Unit := do
  let s ← soroban_sdk.env.Env.storage env
  let p ← soroban_sdk.storage.Storage.temporary s
  soroban_sdk.storage.Temporary.set {ADDR} {ROW} p k v
"""
INIT = f"""namespace vault
def Store.start (env : soroban_sdk.env.Env) : Result Unit := do
  let xs ← soroban_sdk.map.Map.new {ADDR} {EXT} {ADDR} {ROW} env
  let s ← soroban_sdk.env.Env.storage env
  let store ← soroban_sdk.storage.Storage.persistent s
  soroban_sdk.storage.Persistent.set {KEY} {ROW} store Key.Balances xs
  soroban_sdk.storage.Persistent.set {KEY} {EXT} store Key.Count 0#i128
"""


class StorageBinding(unittest.TestCase):
    def test_map_projection(self):
        for d in ("persistent", "instance", "temporary"):
            src = SOURCE.replace("temporary", d).replace("Temporary", d.title())
            code, names, binding = sb.generate(src, "vault.Store.save", ABI, SCHEMA)
            self.assertIn(src.split("\n", 1)[1].strip(), code)
            self.assertIn("ValCodec.sdkMap ValCodec.address T_Position.codec", code)
            self.assertEqual(binding["durability"], d)
            self.assertIn("StorageBinding.effect", names)
            self.assertIn("StorageBinding.rollback", names)
            self.assertIn("SrblTypes.T_Position.codec_roundtrip", names)

    def test_mismatch_and_missing_inputs(self):
        for src in [SOURCE + SOURCE, SOURCE.replace(" p k v", " p v k"),
                    SOURCE.replace("Temporary.set", "Persistent.set"),
                    SOURCE.replace(ADDR, "unresolved"), SOURCE.replace("Store.save", "Store.other"),
                    SOURCE.replace("Position) :", "Amount) :"),
                    SOURCE.replace("let p", "secret.call s\n  let p")]:
            with self.assertRaises(CheckError):
                sb.generate(src, "vault.Store.save", ABI, SCHEMA)
        with self.assertRaises(CheckError):
            sb.generate(SOURCE, "vault.Store.save", ABI)
        with self.assertRaises(CheckError):
            sb.generate(SOURCE, "vault.Store.save", ABI, dict(SCHEMA, diagnostics=["missing type"]))

    def test_forwarded_value_and_key(self):
        leaf = SOURCE.replace("Store.save", "save_impl").replace("(k :", "(key :").replace(
            "(v :", "(value :").replace("p k v", "p key value")
        wrapper = SOURCE.split(":= do")[0].split("\n", 1)[1] + ":= do\n  save_impl env k v\n"
        code, _, binding = sb.generate(leaf + wrapper, "vault.Store.save", ABI, SCHEMA)
        self.assertIn(wrapper.strip(), code)
        self.assertIn("def save_impl", code)
        self.assertEqual(binding["helpers"], ["save_impl"])
        self.assertEqual((binding["key"], binding["value"]), ("k", "v"))
        for bad in ["save_impl env v k", "Store.save env k v", "unknown env k v"]:
            with self.assertRaises(CheckError):
                sb.generate(leaf + wrapper.replace("save_impl env k v", bad), "vault.Store.save", ABI, SCHEMA)

    def test_captured_dictionary_body_and_layout(self):
        name = "Vault.fill"
        stem = name + ".closure"
        fn = stem + ".Insts.CoreOpsFunctionFnOnceTupleOptionU32U32"
        types = f"@[reducible]\ndef {stem} := Std.U32"
        text = f"""def {fn}.call_once
  (c : {stem}) (tupled_args : Option Std.U32) : Result Std.U32 := do
  ok (core.option.Option.unwrap_or tupled_args c)

@[reducible]
def {fn} : core.ops.function.FnOnce {stem} (Option Std.U32) Std.U32 := {{
  call_once := {fn}.call_once
}}
"""
        body, policy = sb._callback(text, types, name, "update")
        self.assertEqual(policy, "default")
        self.assertIn("unwrap_or", body[1])
        for bad, ty in [(text, types.replace("U32", "I32")),
                        (text.replace("call_once := Vault", "call_once := Other"), types),
                        (text.replace("tupled_args c)", "tupled_args 0)"), types),
                        (text + text, types)]:
            with self.assertRaises(CheckError):
                sb._callback(bad, ty, name, "update")

    def test_ttl_order_and_durability(self):
        abi = dict(inputs=[dict(name="k", type="address"), dict(name="t", type="u32"),
                           dict(name="lo", type="u32"), dict(name="hi", type="u32")], outputs=[])
        src = f"""namespace vault
def Store.bump (env : soroban_sdk.env.Env) (k : soroban_sdk.address.Address)
  (t : Std.U32) (lo : Std.U32) (hi : Std.U32) : Result Unit := do
  let s ← soroban_sdk.env.Env.storage env
  let p ← soroban_sdk.storage.Storage.persistent s
  soroban_sdk.storage.Persistent.extend_ttl_with_limits {ADDR} p k t lo hi
"""
        code, names, binding = sb.generate(src, "vault.Store.bump", abi)
        self.assertIn("StorageBinding.deadline", names)
        self.assertEqual(binding["maximum"], "hi")
        self.assertIn("extend_preserves_reads", code)
        for bad in (src.replace(" k t lo hi", " k t hi lo"), src.replace(
                "persistent", "temporary").replace("Persistent", "Temporary")):
            with self.assertRaises(CheckError):
                sb.generate(bad, "vault.Store.bump", abi)

    def test_registry_layout(self):
        abi = dict(name="start", inputs=[], outputs=[])
        code, names, binding = storage_records.generate(INIT, "vault.Store.start", abi, SCHEMA)
        self.assertIn("RecordBinding.distinct", names)
        self.assertIn("RecordBinding.effect", names)
        self.assertIn("(book ctx Key.Balances).set emptyBook", code)
        self.assertEqual(binding["total"], "Count")
        for src in [INIT.replace("Key.Count", "Key.Missing"), INIT.replace("Key.Count", "Key.Balances"),
                    INIT.replace("0#i128", "10#i128"), INIT.replace("Key.Balances xs", "Key.Balances ys")]:
            with self.assertRaises(CheckError):
                storage_records.generate(src, "vault.Store.start", abi, SCHEMA)

    def test_missing_extraction_is_retained(self):
        scan = dict(packages={"vault": dict(endpoints=[dict(name="save")])})
        with tempfile.TemporaryDirectory() as work:
            out = Path(work) / "bindings"
            report = sb.bind(scan, ROOT, out)
            self.assertEqual(report, json.loads((out / "report.json").read_text()))
            self.assertEqual(report.pop("sha256"), fingerprint(report))
            self.assertEqual(report["status"], "open")
            self.assertTrue(report["endpoints"]["vault::save"]["dependency_graph"]["unresolved"])

    @unittest.skipUnless(os.environ.get("SRBL_STORAGE_SCAN"), "set SRBL_STORAGE_SCAN to a fresh registry scan")
    def test_native_registry_replay(self):
        scan = json.loads(Path(os.environ["SRBL_STORAGE_SCAN"]).read_text())
        with tempfile.TemporaryDirectory() as work:
            out = Path(work) / "bindings"
            report = sb.bind(scan, ROOT, out)
            self.assertEqual(report["status"], "checked_under_model")
            self.assertEqual(report["correspondence"], "open")
            self.assertEqual(len(report["endpoints"]), 2)
            for row in report["endpoints"].values():
                self.assertEqual(row["level"], "L2")
                self.assertEqual(row["replay"], "passed")
                self.assertEqual(row["dependency_graph"]["status"], "open")
                self.assertIn("RecordBinding.rollback", row["statements"])
                self.assertIn("SrblTypes.T_Position.codec_roundtrip", row["statements"])
                proof = out / row["directory"] / "Proof/StorageProof.lean"
                self.assertEqual(sb.digest(proof), row["proof_sha256"])
                self.assertEqual(proof.read_bytes(),
                                 (out / row["directory"] / "Replay/StorageProof.lean").read_bytes())
            # Same span, different source. Both LLBC snapshots must bind the live bytes.
            moved = copy.deepcopy(scan)
            crate = Path(work) / "changed"
            crate.mkdir()
            src = Path(scan["workspace"])
            shutil.copyfile(src / "Cargo.lock", crate / "Cargo.lock")
            shutil.copytree(src / "src", crate / "src")
            rust = crate / "src/lib.rs"
            rust.write_text(rust.read_text().replace("0i128", "1i128"))
            moved["workspace"] = str(crate)
            stale = sb.bind(moved, ROOT, Path(work) / "stale")
            self.assertTrue(all("method source differs from Charon input" in row["diagnostics"]
                                for row in stale["endpoints"].values()))
            # Keep the interpreted method fixed, change its expected initialized value.
            init, = [r for r in report["endpoints"].values() if "RecordBinding.effect" in r["statements"]]
            source = (out / init["directory"] / "Proof/StorageProof.lean").read_text()
            negative = Path(work) / "Negative.lean"
            negative.write_text(source.replace(".set 0) := by rfl", ".set 1) := by rfl"))
            self.assertNotEqual(source, negative.read_text())
            log = negative.with_suffix(".log")
            with self.assertRaises(CheckError):
                sb.run(["lake", "env", "lean", negative], ROOT, log, timeout=180)
            self.assertIn("error:", log.read_text())
            altered = copy.deepcopy(scan)
            for project in altered["packages"].values():
                project["wasm"]["sha256"] = "0" * 64
            bad = sb.bind(altered, ROOT, Path(work) / "bad")
            self.assertEqual(bad["status"], "open")
            self.assertTrue(all(row["status"] == "open" for row in bad["endpoints"].values()))


if __name__ == "__main__":
    unittest.main()
