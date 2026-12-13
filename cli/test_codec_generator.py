"""Contract codec controls. Run directly for Lean replay and negative witnesses."""
import json
import os
from pathlib import Path
import tempfile
import unittest

from srbl_core import codec_generator as generator
from srbl_core.execution import CheckError, run
from srbl_core.lean import statement_hashes
from srbl_core.type_compiler import parse_type


def record(name, **fields):
    return dict(name=name, kind="struct",
                fields=[dict(name=k, type=parse_type(t)) for k, t in sorted(fields.items())])


def example_types():
    return [
        record("Position", amount="i128", active="bool", epoch="Option<u32>"),
        dict(name="DataKey", kind="enum", variants=[
            dict(name="Position", args=["Address"]), dict(name="TotalSupply", args=[]),
            dict(name="Asset", args=["u32", "Position"])]),
        dict(name="Fault", kind="error_enum", variants=[dict(name="Denied", args=[], value=401)]),
        dict(name="Role", kind="int_enum", variants=[
            dict(name="Admin", args=[], value=0), dict(name="Member", args=[], value=2**32-1)]),
        dict(name="Pair", kind="tuple_struct", fields=[
            dict(name="0", type="Address"), dict(name="1", type="Role")]),
        record("Accounts", basic="Map<Address, i128>", book="Map<Address, Position>",
               events="Map<Address, Vec<Position>>", nested="Map<Address, Map<Symbol, Position>>",
               archived="Vec<Map<Address, Position>>", by_key="Map<DataKey, Option<Position>>"),
        record("Record", fixed="[u8; 16]", variable="BytesN<32>", pair="(Role, u64, Pair)",
               maybe="Option<Result<MuxedAddress, soroban_sdk::Error>>", checked="Result<Option<Position>, Fault>"),
    ]


def schema(*decls):
    return dict(types=list(decls), diagnostics=[])


def interface():
    return [
        dict(name="put", inputs=[dict(name="id", type="Address"),
                                 dict(name="profile", type="Position")], outputs=[]),
        dict(name="get", inputs=[dict(name="id", type="Address")],
             outputs=[parse_type("Result<Option<Position>, Fault>")]),
        dict(name="all", inputs=[], outputs=[parse_type("Map<Address, Vec<Position>>")]),
    ]


class CodecPlan(unittest.TestCase):
    def test_composition(self):
        ir = schema(*example_types())
        result = generator.plan(ir)
        self.assertEqual(result["diagnostics"], [])
        self.assertEqual(generator.generate(json.loads(json.dumps(ir))), result["source"])
        self.assertEqual(len(result["theorems"]), 6 * len(ir["types"]) + 6 * 3 + 5)
        for law in ("codec_optional_capacity", "fields_words_export", "fields_words_scan"):
            self.assertIn(f"SrblTypes.T_Position.{law}", result["theorems"])
        self.assertNotIn("SrblTypes.T_DataKey.codec_optional_capacity", result["theorems"])
        self.assertEqual(result["codecs"]["Position"], "SrblTypes.T_Position.codec")
        for name in ("roundtrip", "known", "unknown", "index", "guest"):
            self.assertIn("SrblTypes.T_DataKey.boundary_" + name, result["theorems"])
        self.assertIn("Value.MissingValue", " ".join(result["assumptions"]))
        self.assertIn("Value.InvalidInput", " ".join(result["assumptions"]))
        for value in ("ValCodec.sdkMap", "ValCodec.sdkOption", "ValCodec.sdkResult",
                      "ValCodec.taggedEnum", "ValCodec.fixedArray 16", "ValCodec.bytesN 32"):
            self.assertIn(value, result["source"])
        self.assertNotIn("ValCodec.option ", result["source"])
        self.assertTrue(result["source"].endswith("#assert_module_standard_axioms\n"))

    def test_interface_bindings(self):
        ir = dict(schema(*example_types()), functions=interface())
        report = generator.plan(ir)
        self.assertEqual(report["diagnostics"], [])
        self.assertEqual(report["abi_codecs"], {
            "put::input:0": "SrblTypes.F_put.input_0",
            "put::input:1": "SrblTypes.T_Position.codec",
            "put::output:0": "SrblTypes.F_put.output_0",
            "get::input:0": "SrblTypes.F_put.input_0",
            "get::output:0": "SrblTypes.F_get.output_0",
            "all::output:0": "SrblTypes.F_all.output_0",
        })
        ir["functions"][1]["inputs"][0]["type"] = "Unknown"
        report = generator.plan(ir)
        self.assertEqual(report["abi_diagnostics"], report["diagnostics"])
        self.assertIn("get::input:0", report["abi_diagnostics"][0])
        self.assertNotIn("get::input:0", report["abi_codecs"])
        ir["functions"].append(ir["functions"][2])
        self.assertNotIn("all::output:0", generator.plan(ir)["abi_codecs"])

    def test_scalar_only_and_local_error(self):
        report = generator.plan(dict(schema(), functions=[
            dict(name="count", inputs=[], outputs=["u32"])]))
        self.assertEqual(len(report["theorems"]), 6)
        self.assertIn("def F_count.output_0 := ValCodec.u32", report["source"])
        local = dict(name="Error", kind="error_enum", variants=[dict(name="Missing", args=[], value=1)])
        ir = dict(schema(local), functions=[dict(name="read", inputs=[dict(name="err", type="Error")],
                                                 outputs=["soroban_sdk::Error"])])
        self.assertIn("def F_read.output_0 := ValCodec.sdkError", generator.generate(ir))
        self.assertNotIn("read::input:0", generator.plan(dict(ir, types=[]))["abi_codecs"])
        self.assertEqual(generator.plan(ir)["abi_codecs"]["read::input:0"], "SrblTypes.T_Error.codec")

    def test_reject_ambiguous_or_unavailable_laws(self):
        for ty in ("Option<()>", "Option<Option<u32>>", "Option<Val>",
                   "Result<soroban_sdk::Error,soroban_sdk::Error>", "Result<Val,soroban_sdk::Error>", "Result<u32,u32>",
                   "Result<Option<soroban_sdk::Error>,soroban_sdk::Error>", "Option<Result<(),soroban_sdk::Error>>",
                   "[u32; 3]", "Unknown", "ScVal", "(" + "u32," * 14 + ")"):
            with self.subTest(ty=ty), self.assertRaises(CheckError):
                generator.generate(schema(record("Data", value=ty)))

    def test_unsupported_declarations_remain_visible(self):
        ir = schema(record("Position", amount="i128"), record("Broken", x="Unknown"),
                    record("Dependent", position="Broken"))
        ir["diagnostics"].append("ambiguous macro")
        report = generator.plan(ir)
        self.assertEqual(["Position"], list(report["codecs"]))
        self.assertEqual(3, len(report["diagnostics"]))
        self.assertIn("Dependent", report["diagnostics"][-1])
        with self.assertRaises(CheckError):
            generator.generate(ir)

    def test_reject_malformed_schemas(self):
        for tweak in ("name", "symbol", "order", "duplicate", "discriminant", "tag", "size"):
            ir = schema(*example_types())
            rows = ir["types"]
            if tweak == "name":
                rows[0]["name"] = "Unsafe\naxiom"
            if tweak == "symbol":
                rows[0]["fields"][0]["name"] = 'a"'
            if tweak == "order":
                rows[0]["fields"].reverse()
            if tweak == "duplicate":
                rows.append(rows[0])
            if tweak == "discriminant":
                rows[3]["variants"][1]["value"] = 0
            if tweak == "tag":
                rows[1]["variants"][0]["name"] = "Asset"
            if tweak == "size":
                rows[-1]["fields"][-1]["type"]["size"] = -1
            with self.subTest(tweak=tweak), self.assertRaises(CheckError):
                generator.generate(ir)


if __name__ == "__main__":
    class Replay(unittest.TestCase):
        def test_audit_and_concrete_layout(self):
            scalars = ["bool", "u32", "i32", "u64", "i64", "i128", "u128", "I256", "U256",
                       "Timepoint", "Duration", "Address", "MuxedAddress", "String", "Symbol",
                       "Bytes", "BytesN<32>", "[u8; 32]", "soroban_sdk::Error"]
            rows = example_types()
            for i in range(0, len(scalars), 5):
                rows.append(record(f"Scalars{i}", **{
                    f"f{j}": f"Option<{t}>" for j, t in enumerate(scalars[i:i+5])}))
            rows.append(record("More", unit="()", raw="Val", single="(u32,)", big="("+"i32,"*13+")"))
            report = generator.plan(dict(schema(*rows), functions=interface()))
            self.assertEqual(report["diagnostics"], [])
            witnesses = """
open SrblTypes SorobanLean.Host
example (f : GuestAbi.Frame) (v : Option T_Position) :
    (∃ w g, GuestAbi.encode f ((T_Position.codec.sdkOption (by intro x h; cases h)).encode v) = .ok (w, g) ∧
      GuestAbi.Extends f g ∧ ∀ h, GuestAbi.Extends g h →
        (T_Position.codec.sdkOption (by intro x bad; cases bad)).fromGuest h w = .ok v) ↔
      v = none ∨ (f.objects.length < 2^31 ∧ f.relative.length < 2^31) :=
  T_Position.codec_optional_capacity f v
def position : T_Position := { f_active := true, f_amount := 17, f_epoch := some 42 }
example : T_Position.codec.encode position = .map [
  (.symbol "active".toUTF8, .bool true),
  (.symbol "amount".toUTF8, .int128 .signed 17),
  (.symbol "epoch".toUTF8, .u32 42)] := rfl
example : T_DataKey.codec.encode (.v_Asset 4 position) =
    .vector [.symbol "Asset".toUTF8, .u32 4, T_Position.codec.encode position] := rfl
example : T_DataKey.codec.encode .v_TotalSupply =
    .vector [.symbol "TotalSupply".toUTF8] := rfl
example : T_DataKey.decodeBoundary .native (.vector [.symbol "Other".toUTF8]) =
    .error (.hostError 8 2) := rfl
example : T_DataKey.decodeBoundary .wasm (.vector [.symbol "Other".toUTF8]) =
    .error (.hostError 8 3) := rfl
example (t) : T_DataKey.decodeBoundary t (.vector [.symbol "Asset".toUTF8]) =
    .ok none := rfl
example : T_Fault.codec.encode .v_Denied = .error ⟨0, 401⟩ := rfl
example : T_Role.codec.encode .v_Member = .u32 4294967295 := rfl
#guard (T_Role.codec.decode (.u32 42)).toOption.isNone
#guard (T_DataKey.codec.decode (.vector [.symbol "Asset".toUTF8])).toOption.isNone
#guard (T_Position.codec.decode (.map [])).toOption.isNone
#assert_module_standard_axioms
"""
            with tempfile.TemporaryDirectory() as work:
                source, log = Path(work) / "Generated.lean", Path(work) / "Generated.log"
                root = Path(__file__).resolve().parents[1]
                env = dict(os.environ, LEAN_NUM_THREADS="1")
                source.write_text(report["source"] + witnesses)
                try:
                    run(["lake", "env", "lean", source], root, log, env=env, timeout=180)
                except CheckError:
                    self.fail("\n".join(line for line in log.read_text().splitlines() if "error" in line)[:1200])
                count = 6 * (len(rows) + 4) + 6 * sum(row["kind"] == "struct" for row in rows)
                count += 5 * sum(row["kind"] == "enum" for row in rows)
                self.assertEqual(len(statement_hashes(log, report["theorems"])), count)
                source.write_text(report["source"] + witnesses.replace(".signed 17", ".unsigned 17"))
                with self.assertRaises(CheckError):
                    run(["lake", "env", "lean", source], root, log, env=env, timeout=180)
                self.assertIn("error:", log.read_text())

    unittest.main()
