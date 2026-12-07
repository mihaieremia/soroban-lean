import SorobanLean.Host.Error
import SorobanLean.Host.Value

namespace SorobanLean.Host.SymbolCodec

abbrev Word := Value.Word

def smallTag : Value.Tag := 14

def objectTag : Value.Tag := 74

def maxSmallLength : Nat := 9

def maxObjectLength : Nat := 32

def invalidInput : HostError := .hostError 8 2

def missingValue : HostError := .hostError 8 3

/-- The pinned host admits exactly ASCII digits, letters, and underscores. -/
def byteCode (byte : UInt8) : Option Nat :=
  let n := byte.toNat
  if n = 95 then some 1
  else if 48 ≤ n ∧ n ≤ 57 then some (n - 46)
  else if 65 ≤ n ∧ n ≤ 90 then some (n - 53)
  else if 97 ≤ n ∧ n ≤ 122 then some (n - 59)
  else none

def decodeCode (code : Nat) : Option UInt8 :=
  if code = 1 then some 95
  else if 2 ≤ code ∧ code ≤ 11 then some (UInt8.ofNat (code + 46))
  else if 12 ≤ code ∧ code ≤ 37 then some (UInt8.ofNat (code + 53))
  else if 38 ≤ code ∧ code ≤ 63 then some (UInt8.ofNat (code + 59))
  else none

private def encodeCodes : List UInt8 → Option (List Nat)
  | [] => some []
  | byte :: rest => do
    let code ← byteCode byte
    let codes ← encodeCodes rest
    pure (code :: codes)

/-- The least significant character appears first in this list of digits. -/
private def packCodes : List Nat → Nat
  | [] => 0
  | code :: rest => code + 64 * packCodes rest

private def unpackCodes : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, body => body % 64 :: unpackCodes count (body / 64)

def encodeSmall (bytes : ByteArray) : Except HostError Word :=
  if bytes.size ≤ maxSmallLength then
    match encodeCodes bytes.data.toList with
    | some codes => .ok (Value.pack (BitVec.ofNat 56 (packCodes codes.reverse)) smallTag)
    | none => .error invalidInput
  else .error invalidInput

/-- The host checks the upper two bits of the body. Its iterator skips every
    zero code and emits nonzero codes from most to least significant. -/
def decodeSmall (word : Word) : Except HostError ByteArray :=
  let body := (Value.body word).toNat
  if Value.rawTag word = smallTag ∧ body < 2 ^ 54 then
    .ok ⟨((unpackCodes maxSmallLength body).reverse.filterMap decodeCode).toArray⟩
  else .error invalidInput

/-- The object constructor also accepts short names. The caller allocates the
    object even if those bytes have a small representation. -/
def validateObject (bytes : ByteArray) : Except HostError ByteArray :=
  if bytes.size ≤ maxObjectLength then
    match encodeCodes bytes.data.toList with
    | some _ => .ok bytes
    | none => .error invalidInput
  else .error invalidInput

inductive Representation where
  | small (word : Word)
  | object (bytes : ByteArray)

def encode (bytes : ByteArray) : Except HostError Representation :=
  if bytes.size ≤ maxSmallLength then (encodeSmall bytes).map .small
  else (validateObject bytes).map .object

/-- Generic Val comparison uses the decoded unsigned bytes for a Symbol, even
    when the inputs have different wire representations. -/
def compareBytes (lhs rhs : ByteArray) : Ordering := compare lhs rhs

def symbolLen (bytes : ByteArray) : Nat := bytes.size

def firstIndex (symbol : ByteArray) (slices : List ByteArray) : Option Nat :=
  slices.findIdx? (fun bytes => bytes == symbol)

theorem byte_code_repertoire (byte : UInt8) :
    (byteCode byte).isSome = true ↔
      byte.toNat = 95 ∨ (48 ≤ byte.toNat ∧ byte.toNat ≤ 57) ∨
      (65 ≤ byte.toNat ∧ byte.toNat ≤ 90) ∨ (97 ≤ byte.toNat ∧ byte.toNat ≤ 122) := by
  dsimp only [byteCode]
  repeat' (split <;> try simp_all)
  all_goals omega

theorem byte_code_info {byte : UInt8} {code : Nat} (encoded : byteCode byte = some code) :
    0 < code ∧ code < 64 ∧ decodeCode code = some byte := by
  dsimp only [byteCode] at encoded
  repeat' (split at encoded <;> try contradiction)
  all_goals
    cases encoded
    refine ⟨by omega, by omega, ?_⟩
    dsimp only [decodeCode]
    repeat' (split <;> try (exfalso; omega))
    exact congrArg some (UInt8.toNat_inj.mp (by simp; omega))

private theorem encode_codes_info {bytes : List UInt8} {codes : List Nat}
    (encoded : encodeCodes bytes = some codes) :
    codes.length = bytes.length ∧
      (∀ code ∈ codes, code < 64) ∧ codes.filterMap decodeCode = bytes := by
  induction bytes generalizing codes with
  | nil => cases encoded; simp
  | cons byte bytes ih =>
    cases headResult : byteCode byte <;> cases tailResult : encodeCodes bytes <;>
      simp [encodeCodes, headResult, tailResult] at encoded
    subst codes
    obtain ⟨tailLength, tailBounds, tailDecoded⟩ := ih tailResult
    obtain ⟨_, headBound, headDecoded⟩ := byte_code_info headResult
    exact ⟨by simp [tailLength], fun c h => by rcases List.mem_cons.mp h with rfl | h <;> simp_all,
      by simp [headDecoded, tailDecoded]⟩

private theorem pack_codes_bound (codes : List Nat) (fits : ∀ code ∈ codes, code < 64) :
    packCodes codes < 64 ^ codes.length := by
  induction codes with
  | nil => decide
  | cons head tail ih =>
    have := fits head (by simp)
    have := ih fun c m => fits c (by simp [m])
    simp only [packCodes, List.length_cons, Nat.pow_succ]; omega

private theorem unpack_codes_zero (count : Nat) :
    unpackCodes count 0 = List.replicate count 0 := by
  induction count with | zero => rfl | succ _ ih => simp [unpackCodes, List.replicate_succ, ih]

private theorem unpack_pack_codes (codes : List Nat) (count : Nat)
    (bounds : ∀ code ∈ codes, code < 64) (length : codes.length ≤ count) :
    unpackCodes count (packCodes codes) = codes ++ List.replicate (count - codes.length) 0 := by
  induction codes generalizing count with
  | nil => simp [packCodes, unpack_codes_zero]
  | cons head tail ih =>
    cases count with
    | zero => simp at length
    | succ count =>
      have small : head < 64 := bounds head (by simp)
      have tailBounds : ∀ c ∈ tail, c < 64 := fun c m => bounds c (by simp [m])
      have low : (head + 64 * packCodes tail) % 64 = head := by omega
      have high : (head + 64 * packCodes tail) / 64 = packCodes tail := by omega
      simp [packCodes, unpackCodes, low, high, ih count tailBounds (by simpa using length),
        Nat.succ_sub_succ]

private theorem zero_codes_ignored (count : Nat) :
    (List.replicate count 0).filterMap decodeCode = [] := by
  induction count with | zero => rfl | succ _ ih => simp [List.replicate_succ, decodeCode, ih]

private theorem small_encoding_details {bytes : ByteArray} {word : Word}
    (encoded : encodeSmall bytes = .ok word) :
    ∃ codes : List Nat, codes.length ≤ maxSmallLength ∧
      (∀ code ∈ codes, code < 64) ∧ codes.filterMap decodeCode = bytes.data.toList ∧
      word = Value.pack (BitVec.ofNat 56 (packCodes codes.reverse)) smallTag := by
  unfold encodeSmall at encoded; split at encoded <;> try contradiction
  cases result : encodeCodes bytes.data.toList <;> simp [result] at encoded
  obtain ⟨length, bounds, decoded⟩ := encode_codes_info result
  exact ⟨_, length ▸ Array.length_toList ▸ ‹_›, bounds, decoded, encoded.symm⟩

private theorem pack_small_bound (codes : List Nat) (length : codes.length ≤ maxSmallLength)
    (bounds : ∀ code ∈ codes, code < 64) :
    packCodes codes.reverse < 2 ^ 54 := by
  have digits := pack_codes_bound codes.reverse (by simpa using bounds)
  rw [List.length_reverse] at digits
  exact Nat.lt_of_lt_of_le digits (Nat.pow_le_pow_right (by decide : 0 < 64) length)

/-- Packed symbols round-trip to their exact input bytes, including an empty name. -/
theorem decode_encode_small {bytes : ByteArray} {word : Word} (encoded : encodeSmall bytes = .ok word) :
    decodeSmall word = .ok bytes := by
  obtain ⟨codes, length, bounds, decoded, wire⟩ := small_encoding_details encoded
  have fits54 := pack_small_bound codes length bounds
  have fits56 : packCodes codes.reverse < 2 ^ 56 := by omega
  rw [wire]
  simp [decodeSmall, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits56, fits54,
    unpack_pack_codes codes.reverse maxSmallLength (by simpa using bounds) (by simpa using length),
    List.reverse_append, List.filterMap_append, List.reverse_replicate, zero_codes_ignored, decoded]

theorem encode_small_wire {bytes : ByteArray} {word : Word} (encoded : encodeSmall bytes = .ok word) :
    Value.rawTag word = smallTag ∧ (Value.body word).toNat < 2 ^ 54 := by
  obtain ⟨codes, length, bounds, _, wire⟩ := small_encoding_details encoded
  have fits54 := pack_small_bound codes length bounds
  have fits56 : packCodes codes.reverse < 2 ^ 56 := by omega
  simp [wire, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits56, fits54]

theorem compare_bytes_lexicographic (lhs rhs : ByteArray) :
    compareBytes lhs rhs = compare lhs.data.toList rhs.data.toList := by
  rw [compareBytes, ← ByteArray.compare_data_data, Array.compare_eq_compare_toList]

@[simp] theorem compare_bytes_eq_iff (lhs rhs : ByteArray) :
    compareBytes lhs rhs = .eq ↔ lhs = rhs := by simp [compareBytes]

private theorem encode_codes_is_some (bytes : List UInt8) :
    (encodeCodes bytes).isSome = true ↔ ∀ byte ∈ bytes, (byteCode byte).isSome = true := by
  induction bytes with
  | nil => simp [encodeCodes]
  | cons byte rest ih =>
    cases head : byteCode byte <;> cases tail : encodeCodes rest <;>
      simp [encodeCodes, head, tail] <;> simp_all

theorem validate_object_spec (bytes result : ByteArray) :
    validateObject bytes = .ok result ↔
      result = bytes ∧ bytes.size ≤ maxObjectLength ∧
        (∀ byte ∈ bytes.data.toList, (byteCode byte).isSome = true) := by
  by_cases fits : bytes.size ≤ maxObjectLength
  · rw [← encode_codes_is_some]
    cases coded : encodeCodes bytes.data.toList <;> simp [validateObject, fits, coded, eq_comm]
  · simp [validateObject, fits]

theorem validate_object_ok {bytes result : ByteArray} (checked : validateObject bytes = .ok result) :
    result = bytes ∧ result.size ≤ maxObjectLength := by
  rw [validate_object_spec] at checked; exact ⟨checked.1, checked.1 ▸ checked.2.1⟩

theorem validate_object_too_long {bytes : ByteArray} (outside : maxObjectLength < bytes.size) :
    validateObject bytes = .error invalidInput := by simp [validateObject, Nat.not_le_of_lt outside]

theorem encode_small_branch {bytes : ByteArray} {word : Word}
    (fits : bytes.size ≤ maxSmallLength) (encoded : encodeSmall bytes = .ok word) :
    encode bytes = .ok (.small word) := by simp [encode, fits, encoded, Except.map]

theorem encode_object_branch {bytes : ByteArray}
    (outside : maxSmallLength < bytes.size) (checked : validateObject bytes = .ok bytes) :
    encode bytes = .ok (.object bytes) := by simp [encode, Nat.not_le_of_lt outside, checked, Except.map]

theorem decode_small_bad_tag {word : Word} (wrongTag : Value.rawTag word ≠ smallTag) :
    decodeSmall word = .error invalidInput := by simp [decodeSmall, wrongTag]

theorem decode_small_malformed_body {word : Word} (outside : 2 ^ 54 ≤ (Value.body word).toNat) :
    decodeSmall word = .error invalidInput := by simp [decodeSmall, Nat.not_lt_of_ge outside]

theorem symbol_len_valid {bytes result : ByteArray} (checked : validateObject bytes = .ok result) :
    symbolLen result = bytes.size ∧ symbolLen result ≤ maxObjectLength := by
  obtain ⟨rfl, fits⟩ := validate_object_ok checked; exact ⟨rfl, fits⟩

theorem first_index_found {symbol : ByteArray} {slices : List ByteArray} {index : Nat} :
    firstIndex symbol slices = some index ↔
      ∃ bound : index < slices.length,
        slices[index] = symbol ∧ ∀ i, (before : i < index) → slices[i] ≠ symbol := by
  simp [firstIndex, List.findIdx?_eq_some_iff_getElem]

theorem first_index_missing {symbol : ByteArray} {slices : List ByteArray} :
    firstIndex symbol slices = none ↔ symbol ∉ slices := by
  simp only [firstIndex, List.findIdx?_eq_none_iff, beq_eq_false_iff_ne]
  exact ⟨fun h m => h _ m rfl, fun h _ m e => h (e ▸ m)⟩

end SorobanLean.Host.SymbolCodec
