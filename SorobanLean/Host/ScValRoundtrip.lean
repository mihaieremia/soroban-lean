import SorobanLean.Host.GuestError
import SorobanLean.Host.ScValDecode
import SorobanLean.Host.ScValEncode

namespace SorobanLean.Host.ScValRoundtrip

open ScValDecode ScValEncode

private theorem read_be_written (before after : ByteArray) (width value : Nat)
    (fits : value < 256 ^ width) :
    (readBE width).run ⟨before ++ writeBE width value ++ after, before.size⟩ =
      .ok (value, ⟨before ++ writeBE width value ++ after, before.size + width⟩) := by
  simpa [Nat.mod_eq_of_lt fits] using readBE_written before after width value

private theorem read_u32_first (tag : Nat) (after : ByteArray) (fits : tag < 256 ^ 4) :
    readU32.run ⟨writeU32 tag ++ after, 0⟩ = .ok (tag, ⟨writeU32 tag ++ after, 4⟩) := by
  simpa [writeU32, readU32] using read_be_written ByteArray.empty after 4 tag fits

private theorem read_be_last (before : ByteArray) (width value : Nat) (fits : value < 256 ^ width) :
    (readBE width).run ⟨before ++ writeBE width value, before.size⟩ =
      .ok (value, ⟨before ++ writeBE width value, before.size + width⟩) := by
  simpa using read_be_written before ByteArray.empty width value fits

private theorem run_bind_ok {α β : Type} {reader : Reader α} {f : α → Reader β}
    {state next : Cursor} {value : α} (read : reader.run state = .ok (value, next)) :
    ((reader >>= f).run state) = (f value).run next := by
  change (reader.run state >>= _) = _
  rw [read]
  rfl

/-- Decoding a canonical signed 32-bit ScVal preserves its entire bit pattern. -/
theorem decode_encode_i32 (bits : BitVec 32) : decode (encode (.i32 bits)) = .ok (.i32 bits) := by
  rw [encode_i32]
  let bytes := writeU32 4 ++ writeU32 bits.toNat
  apply decode_consumed_input bytes (.ok (.i32 bits)) ⟨bytes, 8⟩
  · unfold parsePrefix xdrDepthLimit
    rw [readValue]
    rw [run_bind_ok (next := ⟨bytes, 0⟩) (value := ()) (by rfl)]
    rw [run_bind_ok (read_u32_first 4 (writeU32 bits.toNat) (by decide))]
    have fits : bits.toNat < 256 ^ 4 := bits.isLt
    have payload : readU32.run ⟨bytes, 4⟩ = .ok (bits.toNat, ⟨bytes, 8⟩) := by
      simpa [bytes, readU32, writeU32] using read_be_last (writeU32 4) 4 bits.toNat fits
    erw [run_bind_ok payload]
    change Except.ok (Except.ok (RuntimeVal.i32 (BitVec.ofNat 32 bits.toNat)), _) = _
    simp
  · simp [bytes]

/-- The boolean encoder writes the exact XDR words that the decoder accepts as false and true. -/
theorem decode_encode_bool (flag : Bool) : decode (encode (.bool flag)) = .ok (.bool flag) := by
  have encoded : encode (.bool flag) = writeU32 0 ++ writeU32 (if flag then 1 else 0) := by
    simp [encode, appendValue, ValueOrder.typeRank]
  rw [encoded]
  let word := if flag then 1 else 0
  let bytes := writeU32 0 ++ writeU32 word
  apply decode_consumed_input bytes (.ok (.bool flag)) ⟨bytes, 8⟩
  · unfold parsePrefix xdrDepthLimit
    rw [readValue]
    rw [run_bind_ok (next := ⟨bytes, 0⟩) (value := ()) (by rfl)]
    rw [run_bind_ok (read_u32_first 0 (writeU32 word) (by decide))]
    have fits : word < 256 ^ 4 := by cases flag <;> decide
    have payload : readU32.run ⟨bytes, 4⟩ = .ok (word, ⟨bytes, 8⟩) := by
      simpa [bytes, readU32, writeU32] using read_be_last (writeU32 0) 4 word fits
    erw [run_bind_ok payload]
    have flagWord : (word == 1) = flag := by cases flag <;> rfl
    change Except.ok (Except.ok (RuntimeVal.bool (word == 1)), _) = _
    rw [flagWord]
  · simp [bytes]

/-- Canonical U256 and I256 XDR encodings preserve the sign tag and all 256 payload bits. -/
theorem decode_encode_int256 (sign : IntSign) (bits : BitVec 256) :
    decode (encode (.int256 sign bits)) = .ok (.int256 sign bits) := by
  let tag := match sign with | .unsigned => 11 | .signed => 12
  have encoded : encode (.int256 sign bits) = writeU32 tag ++ writeBE 32 bits.toNat := by
    cases sign <;> simp [tag, encode, appendValue, ValueOrder.typeRank]
  rw [encoded]
  let bytes := writeU32 tag ++ writeBE 32 bits.toNat
  apply decode_consumed_input bytes (.ok (.int256 sign bits)) ⟨bytes, 36⟩
  · unfold parsePrefix xdrDepthLimit
    rw [readValue]
    rw [run_bind_ok (next := ⟨bytes, 0⟩) (value := ()) (by rfl)]
    have tagFits : tag < 256 ^ 4 := by cases sign <;> decide
    rw [run_bind_ok (read_u32_first tag (writeBE 32 bits.toNat) tagFits)]
    have fits : bits.toNat < 256 ^ 32 := bits.isLt
    have payload : (readBE 32).run ⟨bytes, 4⟩ = .ok (bits.toNat, ⟨bytes, 36⟩) := by
      simpa [bytes] using read_be_last (writeU32 tag) 32 bits.toNat fits
    cases sign
    all_goals
      erw [run_bind_ok payload]
      change Except.ok (Except.ok (RuntimeVal.int256 _ (BitVec.ofNat 256 bits.toNat)), _) = _
      simp
  · simp [bytes]

/-- Canonical error XDR preserves both fields of any guest-representable error. -/
theorem decode_encode_error (error : ScError) (valid : GuestError.IsValid error) :
    decode (encode (.error error)) = .ok (.error error) := by
  rw [encode_error]
  let kind := error.kind.toNat
  let code := error.code.toNat
  let header := writeU32 2 ++ writeU32 kind
  let bytes := header ++ writeU32 code
  apply decode_consumed_input bytes (.ok (.error error)) ⟨bytes, 12⟩
  · unfold parsePrefix xdrDepthLimit
    rw [readValue]
    rw [run_bind_ok (next := ⟨bytes, 0⟩) (value := ()) (by rfl)]
    have tagRead : readU32.run ⟨bytes, 0⟩ = .ok (2, ⟨bytes, 4⟩) := by
      simpa [bytes, header, ByteArray.append_assoc] using
        read_u32_first 2 (writeU32 kind ++ writeU32 code) (by decide)
    rw [run_bind_ok tagRead]
    have kindFits : kind < 256 ^ 4 := UInt32.toNat_lt error.kind
    have codeFits : code < 256 ^ 4 := UInt32.toNat_lt error.code
    have kindRead : readU32.run ⟨bytes, 4⟩ = .ok (kind, ⟨bytes, 8⟩) := by
      simpa [bytes, header, readU32, writeU32] using
        read_be_written (writeU32 2) (writeU32 code) 4 kind kindFits
    have codeRead : readU32.run ⟨bytes, 8⟩ = .ok (code, ⟨bytes, 12⟩) := by
      simpa [bytes, header, readU32, writeU32] using read_be_last header 4 code codeFits
    let readFields : Reader ScError := do
      let k ← readU32
      if 10 ≤ k then throw .invalidInput
      let c ← readU32
      if k ≠ 0 && 10 ≤ c then throw .invalidInput
      return ⟨UInt32.ofNat k, UInt32.ofNat c⟩
    have fieldsRead : readFields.run ⟨bytes, 4⟩ = .ok (error, ⟨bytes, 12⟩) := by
      unfold readFields
      rw [run_bind_ok kindRead]
      have allowedKind : ¬ 10 ≤ kind := Nat.not_le_of_lt valid.1
      simp only [ite_eq_right allowedKind]
      rw [run_bind_ok codeRead]
      have fieldRoundtrip : ScError.mk (UInt32.ofNat kind) (UInt32.ofNat code) = error := by
        simp [kind, code]
      have allowedCode : (decide (kind ≠ 0) && decide (10 ≤ code)) = false := by
        rcases valid.2 with contract | codeBound
        · simp [kind, contract]
        · simp [code, codeBound]
      simp only [allowedCode, Bool.false_eq_true, ite_false, fieldRoundtrip]
      rfl
    change ((readFields >>= fun result => pure (.ok (.error result))) : Reader (Parsed RuntimeVal)).run
        ⟨bytes, 4⟩ = _
    rw [run_bind_ok fieldsRead]
    rfl
  · simp [bytes, header]

/-- Canonical executable-tag XDR preserves the raw bytes of any representable ScString. -/
theorem decode_encode_executableTag (payload : ByteArray) (fits : payload.size < 2^32) :
    decode (encode (.executableTag payload)) = .ok (.executableTag payload) := by
  rw [encode_executableTag]
  let bytes := writeU32 22 ++ encodeOpaque payload
  let last := 4 + (encodeOpaque payload).size
  have sizeEq : bytes.size = last := by simp [bytes, last, ByteArray.size_append]
  apply decode_consumed_input bytes (.ok (.executableTag payload)) ⟨bytes, last⟩
  · unfold parsePrefix xdrDepthLimit
    apply readExecutableTag_payload 499 _ ⟨bytes, 4⟩ _ payload (by decide)
    · exact read_u32_first 22 (encodeOpaque payload) (by decide)
    have lengthRead : readU32.run ⟨bytes, 4⟩ = .ok (payload.size, ⟨bytes, 8⟩) := by
      simpa [bytes, encodeOpaque, readU32, writeU32, ByteArray.append_assoc] using
        read_be_written (writeU32 22) (payload ++ ⟨Array.replicate (paddingLength payload.size) 0⟩)
          4 payload.size fits
    have endOfPadding : 8 + payload.size + paddingLength payload.size = last := by
      simp only [last, opaque_size]
      omega
    have slice (start stop : Nat) :
        bytes.extract (4 + start) (4 + stop) = (encodeOpaque payload).extract start stop := by
      exact ByteArray.extract_append_size_add' (write_u32_size 22).symm
    have body := readOpaque_slice ⟨bytes, 4⟩ ⟨bytes, 8⟩ 499 (2^32 - 1) payload.size
      (by decide) (by omega) lengthRead (by
        change 8 + payload.size + paddingLength payload.size ≤ bytes.size
        rw [endOfPadding, sizeEq]
        exact Nat.le_refl _)
    have dataSlice : bytes.extract 8 (8 + payload.size) = payload := by
      rw [show 8 + payload.size = 4 + (4 + payload.size) by omega]
      exact (slice 4 (4 + payload.size)).trans (opaque_payload payload)
    have padSlice :
        bytes.extract (8 + payload.size) (8 + payload.size + paddingLength payload.size) =
          ⟨Array.replicate (paddingLength payload.size) 0⟩ := by
      rw [show 8 + payload.size = 4 + (4 + payload.size) by omega, Nat.add_assoc]
      exact (slice (4 + payload.size) (4 + payload.size + paddingLength payload.size)).trans
        (opaque_zero_padding payload)
    change (readOpaque 499).run ⟨bytes, 4⟩ = (if (bytes.extract (8 + payload.size)
      (8 + payload.size + paddingLength payload.size)).data.all (· == 0) then
        .ok (bytes.extract 8 (8 + payload.size),
          ⟨bytes, 8 + payload.size + paddingLength payload.size⟩)
      else .error .invalidInput) at body
    rw [dataSlice, padSlice, endOfPadding] at body
    have zeroPadding : (Array.replicate (paddingLength payload.size) (0 : UInt8)).all
        (· == 0) = true := by
      rw [Array.all_replicate]
      split <;> rfl
    simpa only [zeroPadding, ite_true] using body
  · exact sizeEq.symm

/-- Canonical muxed account XDR preserves the key and all 64 bits of the muxed ID. -/
theorem decode_encode_muxed_account (key : BitVec 256) (id : BitVec 64) :
    decode (encode (.muxedAccount key id)) = .ok (.muxedAccount key id) := by
  rw [encode_muxed_account]
  let addressTag := writeU32 2
  let header := writeU32 18 ++ addressTag
  let idField := writeBE 8 id.toNat
  let keyField := writeBE 32 key.toNat
  let bytes := header ++ idField ++ keyField
  apply decode_consumed_input bytes (.ok (.muxedAccount key id)) ⟨bytes, 48⟩
  · have parsed : (readValue (499 + 1)).run ⟨bytes, 0⟩ =
        .ok (.ok (.muxedAccount (BitVec.ofNat 256 key.toNat) (BitVec.ofNat 64 id.toNat)),
          ⟨bytes, 48⟩) := by
      apply readMuxedAccount_payload _ _ ⟨bytes, 4⟩ ⟨bytes, 8⟩ ⟨bytes, 16⟩ _ _ _ (by decide)
      · simpa [bytes, header, ByteArray.append_assoc] using
          read_u32_first 18 (addressTag ++ idField ++ keyField) (by decide)
      · simpa [bytes, header, addressTag, readU32, writeU32, ByteArray.append_assoc] using
          read_be_written (writeU32 18) (idField ++ keyField) 4 2 (by decide)
      · simpa [bytes, header, addressTag, idField] using
          read_be_written header keyField 8 id.toNat id.isLt
      · simpa [bytes, header, addressTag, idField, keyField] using
          read_be_last (header ++ idField) 32 key.toNat key.isLt
    simpa [parsePrefix, xdrDepthLimit] using parsed
  · simp [bytes, header, addressTag, idField, keyField]

/-- Canonical muxed contract XDR preserves the hash and all 64 bits of the muxed ID. -/
theorem decode_encode_muxed_contract (hash : BitVec 256) (id : BitVec 64) :
    decode (encode (.muxedContract hash id)) = .ok (.muxedContract hash id) := by
  rw [encode_muxed_contract]
  let addressTag := writeU32 5
  let header := writeU32 18 ++ addressTag
  let idField := writeBE 8 id.toNat
  let hashField := writeBE 32 hash.toNat
  let bytes := header ++ idField ++ hashField
  apply decode_consumed_input bytes (.ok (.muxedContract hash id)) ⟨bytes, 48⟩
  · have parsed : (readValue (499 + 1)).run ⟨bytes, 0⟩ =
        .ok (.ok (.muxedContract (BitVec.ofNat 256 hash.toNat) (BitVec.ofNat 64 id.toNat)),
          ⟨bytes, 48⟩) := by
      apply readMuxedContract_payload _ _ ⟨bytes, 4⟩ ⟨bytes, 8⟩ ⟨bytes, 16⟩ _ _ _ (by decide)
      · simpa [bytes, header, ByteArray.append_assoc] using
          read_u32_first 18 (addressTag ++ idField ++ hashField) (by decide)
      · simpa [bytes, header, addressTag, readU32, writeU32, ByteArray.append_assoc] using
          read_be_written (writeU32 18) (idField ++ hashField) 4 5 (by decide)
      · simpa [bytes, header, addressTag, idField] using
          read_be_written header hashField 8 id.toNat id.isLt
      · simpa [bytes, header, addressTag, idField, hashField] using
          read_be_last (header ++ idField) 32 hash.toNat hash.isLt
    simpa [parsePrefix, xdrDepthLimit] using parsed
  · simp [bytes, header, addressTag, idField, hashField]

end SorobanLean.Host.ScValRoundtrip
