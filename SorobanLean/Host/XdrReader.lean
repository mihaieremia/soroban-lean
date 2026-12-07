import SorobanLean.Host.Int256Codec
import SorobanLean.Host.ScValEncode

namespace SorobanLean.Host.XdrReader

inductive Error where
  | invalidInput
  | exceededLimit
  | unexpectedType
  | unexpectedAddressType
  | unsupportedType
  deriving DecidableEq, Repr

/-- A cursor reports where the next XDR field starts. Each successful read
advances monotonically, while a failed read discards the cursor. -/
structure Cursor where
  bytes : ByteArray
  offset : Nat

abbrev Reader (α : Type) := StateT Cursor (Except Error) α

def takeBytes (count : Nat) : Reader ByteArray := fun cursor =>
  if cursor.offset + count ≤ cursor.bytes.size then
    .ok (cursor.bytes.extract cursor.offset (cursor.offset + count),
      { cursor with offset := cursor.offset + count })
  else .error .exceededLimit

def readBE (count : Nat) : Reader Nat :=
  (takeBytes count).map Int256Codec.bigEndianNat

def readU32 : Reader Nat := readBE 4

theorem takeBytes_slice (cursor : Cursor) (count : Nat)
    (available : cursor.offset + count ≤ cursor.bytes.size) :
    (takeBytes count).run cursor =
      .ok (cursor.bytes.extract cursor.offset (cursor.offset + count),
        { cursor with offset := cursor.offset + count }) := by
  simp [takeBytes, StateT.run, available]

theorem readBE_slice (cursor : Cursor) (count : Nat)
    (available : cursor.offset + count ≤ cursor.bytes.size) :
    (readBE count).run cursor =
      .ok (Int256Codec.bigEndianNat (cursor.bytes.extract cursor.offset (cursor.offset + count)),
        { cursor with offset := cursor.offset + count }) := by
  simp [readBE, StateT.run, StateT.map, takeBytes, available,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem readBE_written (before after : ByteArray) (width value : Nat) :
    let bytes := before ++ ScValEncode.writeBE width value ++ after
    (readBE width).run ⟨bytes, before.size⟩ =
      .ok (value % 256^width, ⟨bytes, before.size + width⟩) := by
  dsimp only
  rw [readBE_slice _ _ (by simp)]
  rw [show before.size + width = (before ++ ScValEncode.writeBE width value).size by simp]
  rw [ByteArray.extract_append_size_left, ByteArray.extract_append_eq_right rfl ByteArray.size_append,
    ScValEncode.write_be_nat]

end SorobanLean.Host.XdrReader
