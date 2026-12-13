import SorobanLean.SDK.ScalarCodec
import SorobanLean.SDK.ConversionTheorems
import SorobanLean.Host.ScValDecode
import SorobanLean.SDK.StructCodec
import SorobanLean.SDK.AddressBindings

/-!
Protocol 30 primitive and Result conversions, on decoded RuntimeVal.
References: soroban-sdk 30 muxed_address.rs, soroban-env-common 30
result.rs, val.rs. Host object admission, budget and guest marshalling
are separate from conversion. Val is the identity on this decoded domain.
A ValCodec is total only on its typed input domain. Errors from a
fallible Rust encoder must be handled before using such a codec.
-/

namespace SorobanLean.SDK.StorageCodecs.ValCodec
open SorobanLean.Host

def val : ValCodec RuntimeVal := mkOfRoundtrip id Except.ok (fun _ => rfl)

/-- MuxedAddress accepts either a regular address or an address with an ID.
The former is distinct from an address with ID zero. -/
def muxedAddress : ValCodec (Sum StrKey.Address MuxedStrKey.Address) :=
  mkOfRoundtrip (Sum.elim AddressBindings.addressValue AddressBindings.muxedValue)
    (fun
      | .address k => .ok (.inl (.account k))
      | .contractAddress k => .ok (.inl (.contract k))
      | .muxedAccount k n => .ok (.inr (.account k n))
      | .muxedContract k n => .ok (.inr (.contract k n))
      | _ => .error .unexpectedType)
    (fun a => by cases a with
      | inl a => cases a <;> rfl
      | inr a => cases a <;> rfl)

theorem muxedAddress_nonvoid : ∀ a, muxedAddress.encode a ≠ .void := by
  intro a
  cases a with
  | inl a => cases a <;> intro h <;> cases h
  | inr a => cases a <;> intro h <;> cases h

theorem muxedAddress_nonerror : ∀ a e, muxedAddress.encode a ≠ .error e := by
  intro a e
  cases a with
  | inl a => cases a <;> intro h <;> cases h
  | inr a => cases a <;> intro h <;> cases h

/-- Preserve the decoder's original errors and separately check the
domain of the successfully decoded value. -/
def restrictTo (c : ValCodec α) (p : α → Prop) [DecidablePred p]
    (reject : HostError := .unexpectedType) : ValCodec {a // p a} :=
  mkOfRoundtrip (fun x => c.encode x.1)
    (fun raw => do
      let x ← c.decode raw
      if h : p x then return ⟨x, h⟩ else throw reject)
    (fun x => by simp [c.roundtrip, Bind.bind, Except.bind, x.property, pure, Except.pure])

theorem restrictTo_exact (c : ValCodec α) (exactC : c.Exact)
    (p : α → Prop) [DecidablePred p] (e : HostError) : (c.restrictTo p e).Exact := by
  intro raw x
  refine ⟨?_, fun eq => eq.symm ▸ (c.restrictTo p e).roundtrip x⟩
  intro h
  obtain ⟨a, ha, hp⟩ := successfulBind h
  split at hp
  · cases hp
    exact (exactC _ _).mp ha
  · cases hp

def ValidSymbol (b : ByteArray) : Prop :=
  b.size ≤ SymbolCodec.maxObjectLength ∧
    ∀ byte ∈ b.data.toList, (SymbolCodec.byteCode byte).isSome = true

instance : DecidablePred ValidSymbol := fun b => by unfold ValidSymbol; infer_instance

theorem validSymbol_iff (b : ByteArray) :
    ValidSymbol b ↔ SymbolCodec.validateObject b = .ok b := by
  simp [ValidSymbol, SymbolCodec.validate_object_spec]

def sdkSymbol : ValCodec {b : ByteArray // ValidSymbol b} :=
  symbol.restrictTo ValidSymbol .invalidValue

def rawError : ValCodec ScError :=
  mkOfRoundtrip RuntimeVal.error
    (fun | .error e => .ok e | _ => .error .unexpectedType)
    (fun _ => rfl)

def sdkError : ValCodec {e : ScError // GuestAbi.validError e.kind e.code = true} :=
  rawError.restrictTo (fun e => GuestAbi.validError e.kind e.code = true) .invalidValue

def contractError : ValCodec UInt32 :=
  mkOfRoundtrip (fun code => .error ⟨0, code⟩)
    (fun | .error e => if e.kind = 0 then .ok e.code else .error .unexpectedType
         | _ => .error .unexpectedType)
    (fun _ => rfl)

/-- Error tags take priority over the success decoder. A result type
whose successful representation can itself be an error cannot use this
total round-trip codec. Each failure must encode as an error tag. -/
def sdkResult (success : ValCodec α) (failure : ValCodec β)
    (noError : ∀ a e, success.encode a ≠ .error e)
    (isError : ∀ b, ∃ e, failure.encode b = .error e) : ValCodec (Except β α) :=
  mkOfRoundtrip
    (fun | .ok a => success.encode a | .error b => failure.encode b)
    (fun raw => match raw with
      | .error e => (failure.decode (.error e)).map Except.error
      | _ => (success.decode raw).map Except.ok)
    (fun
      | .ok a => by
        have h := success.roundtrip a
        cases eq : success.encode a <;> rw [eq] at h
        all_goals first | exact (noError _ _ eq).elim | simp [eq, h, Except.map]
      | .error b => by
        obtain ⟨e, he⟩ := isError b
        have h := failure.roundtrip b
        rw [he] at h
        simp [he, h, Except.map])

/-- Correspondence for Result follows from correspondence of both
underlying conversions when the SDK dispatches on the error tag. -/
theorem SDKCorrespondence.sdkResult {c : ValCodec α} {d : ValCodec β}
    {enc : α → RuntimeVal} {dec : RuntimeVal → Except HostError α}
    {encErr : β → RuntimeVal} {decErr : RuntimeVal → Except HostError β}
    (hc : c.SDKCorrespondence enc dec) (hd : d.SDKCorrespondence encErr decErr)
    (noError : ∀ a e, c.encode a ≠ .error e)
    (isError : ∀ b, ∃ e, d.encode b = .error e) :
    (c.sdkResult d noError isError).SDKCorrespondence
      (fun | .ok a => enc a | .error b => encErr b)
      (fun raw => match raw with
        | .error e => (decErr (.error e)).map Except.error
        | _ => (dec raw).map Except.ok) := by
  constructor
  · intro x
    cases x with
    | ok a => exact hc.encode_eq a
    | error b => exact hd.encode_eq b
  · intro raw
    rw [funext hc.decode_eq, funext hd.decode_eq]
    cases raw <;> rfl

theorem sdkResult_error (success : ValCodec α) (failure : ValCodec β)
    (noError : ∀ a e, success.encode a ≠ .error e)
    (isError : ∀ b, ∃ e, failure.encode b = .error e) (e : ScError) :
    (sdkResult success failure noError isError).decode (.error e) =
      (failure.decode (.error e)).map Except.error := rfl

theorem sdkError_isError (x) : ∃ e, sdkError.encode x = .error e := ⟨x.val, rfl⟩
theorem contractError_isError (x) : ∃ e, contractError.encode x = .error e := ⟨⟨0,x⟩, rfl⟩


private theorem exactByDecode (c : ValCodec α)
    (sound : ∀ raw x, c.decode raw = .ok x → raw = c.encode x) : c.Exact :=
  fun raw x => ⟨sound raw x, fun eq => eq.symm ▸ c.roundtrip x⟩

theorem val_exact : val.Exact :=
  exactByDecode val (fun _ _ h => Except.ok.inj h)

theorem unit_exact : unit.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> cases ok <;> rfl

theorem bool_exact : bool.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> cases ok <;> rfl

theorem u32_exact : u32.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> cases ok <;> rfl

theorem u64_exact : u64.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> cases ok <;> rfl

theorem bytes_exact : bytes.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> cases ok <;> rfl

theorem string_exact : string.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> cases ok <;> rfl

theorem symbol_exact : symbol.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> cases ok <;> rfl

theorem contractId_exact : contractId.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> cases ok <;> rfl

theorem address_exact : address.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> cases ok <;> rfl

theorem timepoint_exact : timepoint.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> cases ok <;> rfl

theorem duration_exact : duration.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> cases ok <;> rfl

theorem muxedAddress_exact : muxedAddress.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> cases ok <;> rfl

theorem rawError_exact : rawError.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> cases ok <;> rfl

theorem i128Bits_exact : i128Bits.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> try contradiction
  case int128 sign bits =>
    cases sign <;> cases ok
    rfl

theorem u128Bits_exact : u128Bits.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> try contradiction
  case int128 sign bits =>
    cases sign <;> cases ok
    rfl

theorem i128Bounded_exact : i128Bounded.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> try contradiction
  case int128 sign bits =>
    cases sign <;> cases ok
    simp [i128Bounded, mkOfRoundtrip]

theorem sdkSymbol_exact : sdkSymbol.Exact :=
  restrictTo_exact _ symbol_exact _ _

theorem sdkError_exact : sdkError.Exact :=
  restrictTo_exact _ rawError_exact _ _

theorem contractError_exact : contractError.Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> try contradiction
  case error e =>
    obtain ⟨k,c⟩ := e
    simp [contractError, mkOfRoundtrip] at ok
    split at ok
    · cases ok; subst k; rfl
    · contradiction

theorem sdkOption_exact (c : ValCodec α) (nonvoid : ∀ a, c.encode a ≠ .void)
    (exactC : c.Exact) : (c.sdkOption nonvoid).Exact := by
  apply exactByDecode
  intro raw x ok
  by_cases hv : raw = .void
  · subst raw
    simp [sdkOption, mkOfRoundtrip] at ok
    subst x
    rfl
  · simp only [sdkOption, mkOfRoundtrip, hv, ↓reduceIte] at ok
    obtain ⟨y, hy, rfl⟩ := map_eq_ok ok
    exact (exactC _ _).mp hy

theorem sdkResult_exact (success : ValCodec α) (failure : ValCodec β)
    (noError : ∀ a e, success.encode a ≠ .error e)
    (isError : ∀ b, ∃ e, failure.encode b = .error e)
    (exactS : success.Exact) (exactF : failure.Exact) :
    (sdkResult success failure noError isError).Exact := by
  apply exactByDecode
  intro raw x ok
  simp only [sdkResult, mkOfRoundtrip] at ok
  split at ok
  · obtain ⟨y, hy, rfl⟩ := map_eq_ok ok
    exact (exactF _ _).mp hy
  · obtain ⟨y, hy, rfl⟩ := map_eq_ok ok
    exact (exactS _ _).mp hy

/-- env-common bytes.rs converts a [u8; N] through a BytesObject.
Its length mismatch is Value/UnexpectedSize, distinct from BytesN's
ConversionError. Both typed carriers store an array of exactly n bytes. -/
def fixedArray (n : Nat) : ValCodec (BytesN n) :=
  mkOfRoundtrip (fun x => .bytes x.bytes)
    (fun
      | .bytes b =>
        if h : b.size = n ∧ n < 2^32 then .ok ⟨b, h.1, h.2⟩
        else .error (.hostError 8 9)
      | _ => .error .unexpectedType)
    (fun x => by simp [x.size_eq, x.size_fits])

theorem fixedArray_exact (n : Nat) : (fixedArray n).Exact := by
  apply exactByDecode
  intro raw x ok
  cases raw <;> try contradiction
  case bytes b =>
    simp only [fixedArray, mkOfRoundtrip] at ok
    split at ok
    · cases ok; rfl
    · contradiction

theorem fixedArray_mismatch (n : Nat) (b : ByteArray) (bound : b.size < 2^32) :
    (fixedArray n).decode (.bytes b) = .error (.hostError 8 9) ↔ b.size ≠ n := by
  simp only [fixedArray, mkOfRoundtrip]
  split <;> simp <;> omega

theorem fixedArray_matches_BytesN (n : Nat) (raw : RuntimeVal) (x : BytesN n) :
    (fixedArray n).decode raw = .ok x ↔ (bytesN n).decode raw = .ok x := by
  rw [fixedArray_exact, bytesN_exact]; rfl

/-- U32 host lengths for Bytes and String. -/
def sdkBytes := bytes.restrictTo (fun b => b.size < 2^32) .invalidValue
def sdkString := string.restrictTo (fun b => b.size < 2^32) .invalidValue
theorem sdkBytes_exact : sdkBytes.Exact := restrictTo_exact _ bytes_exact _ _
theorem sdkString_exact : sdkString.Exact := restrictTo_exact _ string_exact _ _

/-- Preserve parse errors separately from SDK conversion errors. No
projection of parser failures onto unverified production error codes. -/
def fromXdr (c : ValCodec α) (depth : Nat) (wire : ByteArray) :
    Except (Sum XdrReader.Error HostError) α := do
  let v ← (ScValDecode.decode depth wire).mapError Sum.inl
  (c.decode v).mapError Sum.inr

theorem fromXdr_exact (c : ValCodec α) (hc : c.Exact) (depth : Nat)
    (wire : ByteArray) (x : α) :
    c.fromXdr depth wire = .ok x ↔ ScValDecode.decode depth wire = .ok (c.encode x) := by
  unfold fromXdr
  cases ScValDecode.decode depth wire with
  | error _ => simp [Except.mapError, Bind.bind, Except.bind]
  | ok v =>
    simp only [Except.mapError, Bind.bind, Except.bind, Except.ok.injEq]
    rw [← hc]
    cases c.decode v <;> simp

theorem fromXdr_canonical (c : ValCodec α) (hc : c.Exact) {depth : Nat}
    {wire : ByteArray} {x : α} (ok : c.fromXdr depth wire = .ok x) :
    ScValEncode.encode (c.encode x) = wire :=
  ScValDecode.canonical ((fromXdr_exact c hc depth wire x).mp ok)

theorem fromXdr_u32 (fuel : Nat) (v : UInt32) :
    u32.fromXdr (fuel + 1) (ScValEncode.encode (u32.encode v)) = .ok v :=
  (fromXdr_exact _ u32_exact _ _ _).mpr (ScValDecode.u32_roundtrip _ v.toBitVec)

/- ScVal discriminant followed by exactly one big-endian scalar
of the indicated byte width. Each use fixes the width and tag and
discharges the value bound for every bit pattern. -/
section
open XdrReader

local macro "proveScalarXdr " discriminant:num width:num x:ident value:term : tactic =>
  `(tactic| (
    let tag := ScValEncode.writeU32 $discriminant
    let bytes := tag ++ ScValEncode.writeBE $width ($x).toNat
    have wire : ScValEncode.encode $value = bytes := by
      simp [ScValEncode.encode, ScValEncode.appendValue, ValueOrder.typeRank, bytes, tag,
        ScValEncode.writeU32]
    have first : (readU32.run ⟨bytes, 0⟩) = .ok ($discriminant, ⟨bytes, 4⟩) := by
      simpa [bytes, tag, ScValEncode.writeU32, readU32] using
        readBE_written ByteArray.empty (ScValEncode.writeBE $width ($x).toNat) 4 $discriminant
    have second : ((readBE $width).run ⟨bytes, 4⟩) = .ok (($x).toNat, ⟨bytes, 4 + $width⟩) := by
      have fits : ($x).toNat < 256^$width := ($x).isLt
      simpa [bytes, tag, ScValEncode.writeU32, Nat.mod_eq_of_lt fits] using
        readBE_written tag ByteArray.empty $width ($x).toNat
    have size : bytes.size = 4 + $width := by simp [bytes, tag]
    unfold StateT.run readU32 at first
    unfold StateT.run at second
    simp [ScValDecode.decode, wire, ScValDecode.parse, StateT.run, StateT.bind, readU32,
      first, second, Bind.bind, Except.bind, size, Pure.pure, StateT.pure, Except.pure]
  ))

theorem i32_xdr (fuel : Nat) (x : BitVec 32) :
    ScValDecode.decode (fuel + 1) (ScValEncode.encode (.i32 x)) = .ok (.i32 x) := by
  proveScalarXdr 4 4 x (.i32 x)

theorem fromXdr_i32 (fuel : Nat) (v : Int32) :
    i32.fromXdr (fuel + 1) (ScValEncode.encode (i32.encode v)) = .ok v :=
  (fromXdr_exact _ i32_exact _ _ _).mpr (i32_xdr _ v.toBitVec)

theorem u64_xdr (fuel : Nat) (x : BitVec 64) :
    ScValDecode.decode (fuel + 1) (ScValEncode.encode (.u64 x)) = .ok (.u64 x) := by
  proveScalarXdr 5 8 x (.u64 x)

theorem fromXdr_u64 (fuel : Nat) (v : UInt64) :
    u64.fromXdr (fuel + 1) (ScValEncode.encode (u64.encode v)) = .ok v :=
  (fromXdr_exact _ u64_exact _ _ _).mpr (u64_xdr _ v.toBitVec)

theorem i64_xdr (fuel : Nat) (x : BitVec 64) :
    ScValDecode.decode (fuel + 1) (ScValEncode.encode (.i64 x)) = .ok (.i64 x) := by
  proveScalarXdr 6 8 x (.i64 x)

theorem fromXdr_i64 (fuel : Nat) (v : Int64) :
    i64.fromXdr (fuel + 1) (ScValEncode.encode (i64.encode v)) = .ok v :=
  (fromXdr_exact _ i64_exact _ _ _).mpr (i64_xdr _ v.toBitVec)

theorem timepoint_xdr (fuel : Nat) (x : BitVec 64) :
    ScValDecode.decode (fuel + 1) (ScValEncode.encode (.timepoint x)) = .ok (.timepoint x) := by
  proveScalarXdr 7 8 x (.timepoint x)

theorem fromXdr_timepoint (fuel : Nat) (v : UInt64) :
    timepoint.fromXdr (fuel + 1) (ScValEncode.encode (timepoint.encode v)) = .ok v :=
  (fromXdr_exact _ timepoint_exact _ _ _).mpr (timepoint_xdr _ v.toBitVec)

theorem duration_xdr (fuel : Nat) (x : BitVec 64) :
    ScValDecode.decode (fuel + 1) (ScValEncode.encode (.duration x)) = .ok (.duration x) := by
  proveScalarXdr 8 8 x (.duration x)

theorem fromXdr_duration (fuel : Nat) (v : UInt64) :
    duration.fromXdr (fuel + 1) (ScValEncode.encode (duration.encode v)) = .ok v :=
  (fromXdr_exact _ duration_exact _ _ _).mpr (duration_xdr _ v.toBitVec)

theorem u128Bits_xdr (fuel : Nat) (x : BitVec 128) :
    ScValDecode.decode (fuel + 1) (ScValEncode.encode (.int128 .unsigned x)) = .ok (.int128 .unsigned x) := by
  proveScalarXdr 9 16 x (.int128 .unsigned x)

theorem fromXdr_u128Bits (fuel : Nat) (v : BitVec 128) :
    u128Bits.fromXdr (fuel + 1) (ScValEncode.encode (u128Bits.encode v)) = .ok v :=
  (fromXdr_exact _ u128Bits_exact _ _ _).mpr (u128Bits_xdr _ v)

theorem i128Bits_xdr (fuel : Nat) (x : BitVec 128) :
    ScValDecode.decode (fuel + 1) (ScValEncode.encode (.int128 .signed x)) = .ok (.int128 .signed x) := by
  proveScalarXdr 10 16 x (.int128 .signed x)

theorem fromXdr_i128Bits (fuel : Nat) (v : BitVec 128) :
    i128Bits.fromXdr (fuel + 1) (ScValEncode.encode (i128Bits.encode v)) = .ok v :=
  (fromXdr_exact _ i128Bits_exact _ _ _).mpr (i128Bits_xdr _ v)

theorem u256Bits_xdr (fuel : Nat) (x : BitVec 256) :
    ScValDecode.decode (fuel + 1) (ScValEncode.encode (.int256 .unsigned x)) = .ok (.int256 .unsigned x) := by
  proveScalarXdr 11 32 x (.int256 .unsigned x)

theorem fromXdr_u256Bits (fuel : Nat) (v : BitVec 256) :
    u256Bits.fromXdr (fuel + 1) (ScValEncode.encode (u256Bits.encode v)) = .ok v :=
  (fromXdr_exact _ (int256Bits_exact .unsigned) _ _ _).mpr (u256Bits_xdr _ v)

theorem i256Bits_xdr (fuel : Nat) (x : BitVec 256) :
    ScValDecode.decode (fuel + 1) (ScValEncode.encode (.int256 .signed x)) = .ok (.int256 .signed x) := by
  proveScalarXdr 12 32 x (.int256 .signed x)

theorem fromXdr_i256Bits (fuel : Nat) (v : BitVec 256) :
    i256Bits.fromXdr (fuel + 1) (ScValEncode.encode (i256Bits.encode v)) = .ok v :=
  (fromXdr_exact _ (int256Bits_exact .signed) _ _ _).mpr (i256Bits_xdr _ v)

theorem fromXdr_i128Bounded (fuel : Nat) (v : { x : Int // SacContractBalance.Fits x }) :
    i128Bounded.fromXdr (fuel + 1) (ScValEncode.encode (i128Bounded.encode v)) = .ok v :=
  (fromXdr_exact _ i128Bounded_exact _ _ _).mpr (i128Bits_xdr _ (BitVec.ofInt 128 v.val))

end
end SorobanLean.SDK.StorageCodecs.ValCodec
#assert_module_standard_axioms
