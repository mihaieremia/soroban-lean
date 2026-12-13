import SorobanLean.SDK.ConversionTheorems

namespace ConversionTests
open SorobanLean.Host SorobanLean.SDK.StorageCodecs

def fields := StructFields.field "value" ValCodec.u32 .empty
def record := fields.codec (by decide)
derive_soroban_codec record

def nested := ValCodec.list record
derive_soroban_codec nested

example (xs : List (UInt32 × Unit)) : nested.decode (nested.encode xs) = .ok xs :=
  nested_roundtrip xs

example (a b : UInt32 × Unit) (h : record.encode a = record.encode b) : a = b :=
  record_injective h

example : record.normalize (.map []) = .error HostError.unexpectedType :=
  (record_normalize_error _ _).mpr rfl

def extra : RuntimeVal :=
  .map [(.symbol "extra".toUTF8, .void), (.symbol "value".toUTF8, .u32 42)]

theorem decode_extra : record.decode extra = .ok (42, ()) := by
  have beq (a b : ByteArray) :
      (RuntimeVal.symbol a == RuntimeVal.symbol b) = decide (a = b) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp +decide [record, fields, StructFields.codec, ValCodec.mkOfRoundtrip,
    StructFields.decode, StructFields.read, List.lookup, extra, beq,
    ValCodec.u32, Bind.bind, Except.bind, Pure.pure, Except.pure]

example : record.ValidRepresentation extra (42, ()) :=
  record_decode_valid _ _ decode_extra

example : record.normalize extra ≠ .ok extra := by
  intro h
  have v : record.ValidRepresentation extra (42, ()) :=
    record_decode_valid _ _ decode_extra
  have he : record.encode (42, ()) = extra := Except.ok.inj (v.symm.trans h)
  have bad : 1 = 2 := congrArg List.length (RuntimeVal.map.inj he)
  contradiction

example (p q : UInt32 × Unit) (h : record.decode extra = .ok p)
    (k : record.ValidRepresentation extra q) : p = q :=
  record.valid_unique (record_decode_valid _ _ h) k

def sdkEncode (x : UInt32) := RuntimeVal.u32 x.toBitVec

def sdkDecode : RuntimeVal → Except HostError UInt32
  | .u32 bits => .ok (UInt32.ofBitVec bits)
  | _ => .error HostError.unexpectedType

theorem decoded : ValCodec.u32.SDKCorrespondence sdkEncode sdkDecode :=
  ⟨fun _ => rfl, fun v => by cases v <;> rfl⟩

example (x : Option UInt32) :
    (let raw := x.elim .void sdkEncode
     if raw = .void then .ok none else (sdkDecode raw).map some) = .ok x :=
  (decoded.sdkOption (by intro x; simp [ValCodec.u32, ValCodec.mkOfRoundtrip])).roundtrip x

example : ¬ ValCodec.u32.SDKCorrespondence (fun _ => .bool false) sdkDecode := by
  intro h
  have e : RuntimeVal.bool false = .u32 0 := h.encode_eq 0
  cases e

example : ¬ ValCodec.u32.SDKCorrespondence sdkEncode (fun _ => .ok 0) := by
  intro h
  have e : (Except.ok 0 : Except HostError UInt32) = .error HostError.unexpectedType :=
    h.decode_eq .void
  cases e

def position := StructFields.field "amount" ValCodec.u32
  (.field "frozen" ValCodec.bool .empty)

derive_soroban_struct position

example (x : UInt32 × Bool × Unit) :
    (Guest.makeFields false (position.keys.map String.toUTF8) (position.values x)).bind
      position.sparseDecode = .ok x :=
  position_dense_sparse_roundtrip x

example : position.sparseDecode [] = .error HostError.unexpectedType := by
  rw [position_sparse_decode]
  rfl

end ConversionTests
#audit_local_soroban_theorem ConversionTests.record_roundtrip
#audit_local_soroban_theorem ConversionTests.record_injective
#audit_local_soroban_theorem ConversionTests.record_decode_valid
#audit_local_soroban_theorem ConversionTests.record_normalize_error
#audit_local_soroban_theorem ConversionTests.position_dense_encode
#audit_local_soroban_theorem ConversionTests.position_sparse_decode
#audit_local_soroban_theorem ConversionTests.position_dense_sparse_roundtrip
#assert_module_standard_axioms
