import SorobanLean.ProofAudit
import SorobanLean.Host.XdrReader
import SorobanLean.SDK.Crypto
import SorobanLean.SDK.Storage

open SorobanLean SorobanLean.Host SorobanLean.Host.ScValEncode

namespace Reference

/-- XDR ScVal discriminant 3 followed by an unsigned big-endian word. -/
theorem u32_layout (n : BitVec 32) :
    encode (.u32 n) = writeU32 3 ++ writeU32 n.toNat := by
  simp [encode, appendValue, ValueOrder.typeRank]

theorem u32_payload (n : BitVec 32) (suffix : ByteArray) :
    let bytes := encode (.u32 n) ++ suffix
    XdrReader.readU32.run ⟨bytes, 4⟩ = .ok (n.toNat, ⟨bytes, 8⟩) := by
  have bound : n.toNat < 256^4 := n.isLt
  simpa only [u32_layout, writeU32, XdrReader.readU32, write_be_size, Nat.mod_eq_of_lt bound]
    using XdrReader.readBE_written (writeU32 3) suffix 4 n.toNat

/-- The SDK model's successful write fixes the encoded value at the selected slot. -/
theorem stored_u32_xdr {C K Key V E : Type} [DecidableEq C] [DecidableEq K]
    (ctx : Storage.Context C K) (state next : Storage.State C K RuntimeVal)
    (durability : Storage.Durability) (codec : SDK.Storage.Codec Key K V RuntimeVal E)
    (key : Key) (value : V) (n : BitVec 32)
    (hencode : codec.encodeValue value = .u32 n)
    (hwrite : SDK.Storage.set ctx state durability codec key value = .ok next) :
    (Storage.valueAt next (ctx.slot durability (codec.encodeKey key))).map encode =
      some (writeU32 3 ++ writeU32 n.toNat) := by
  rw [(Storage.put_contract_data_effect _ _ _ _ _ _ hwrite).1, hencode, Option.map_some, u32_layout]

end Reference

#assert_module_standard_axioms

/-- Each pair describes the same value independently for stellar-xdr and Lean. -/
def main : IO Unit := do
  let cases : List (String × RuntimeVal) := [
    (r#""void""#, .void),
    (r#"{"bool":true}"#, .bool true),
    (r#"{"u32":0}"#, .u32 0),
    (r#"{"u32":4294967295}"#, .u32 (-1)),
    (r#"{"i32":-2147483648}"#, .i32 (2^31)),
    (r#"{"u64":"18446744073709551615"}"#, .u64 (-1)),
    (r#"{"i64":"-123"}"#, .i64 (-123)),
    (r#"{"timepoint":"5"}"#, .timepoint 5),
    (r#"{"duration":"88"}"#, .duration 88),
    (r#"{"u128":"18446744073709551616"}"#, .int128 .unsigned (2^64)),
    (r#"{"i128":"-125"}"#, .int128 .signed (-125)),
    (r#"{"u256":"340282366920938463463374607431768211456"}"#, .int256 .unsigned (2^128)),
    (r#"{"i256":"-10"}"#, .int256 .signed (-10)),
    (r#"{"bytes":""}"#, .bytes .empty),
    (r#"{"bytes":"00ff1a"}"#, .bytes ⟨#[0,255,26]⟩),
    (r#"{"string":"é"}"#, .string "é".toUTF8),
    (r#"{"symbol":"LIMIT"}"#, .symbol "LIMIT".toUTF8),
    (r#"{"vec":[{"u32":42},{"symbol":"LIMIT"}]}"#, .vector [.u32 42, .symbol "LIMIT".toUTF8]),
    (r#"{"map":[{"key":{"u32":0},"val":{"bool":true}}]}"#, .map [(.u32 0, .bool true)])]
  for (input, value) in cases do
    let bytes := encode value
    let hash := (SDK.Crypto.sha256 bytes).bytes
    IO.println s!"SCVAL\t{input}\t{bytes.data.toList}\t{hash.data.toList}"
