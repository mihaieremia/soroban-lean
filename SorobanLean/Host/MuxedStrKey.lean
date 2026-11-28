import SorobanLean.Host.StrKey

namespace SorobanLean.Host.MuxedStrKey

inductive Address where
  | account (key : BitVec 256) (id : BitVec 64)
  | contract (hash : BitVec 256) (id : BitVec 64)
  deriving DecidableEq, Repr

def Address.base : Address → StrKey.Address
  | .account key _ => .account key
  | .contract hash _ => .contract hash

def Address.id : Address → BitVec 64
  | .account _ id | .contract _ id => id

def Address.version : Address → Nat
  | .account .. => 96
  | .contract .. => 176

private def content (address : Address) : Nat :=
  address.version * 2^320 + address.base.payload.toNat * 2^64 + address.id.toNat

private def packet (address : Address) : Nat :=
  let data := content address
  data * 65536 + StrKey.checksumNat 41 data

/-- Encode version, key or hash, big-endian mux ID, and little-endian CRC.
    The 344-bit packet has one trailing zero bit in the final Base32 digit. -/
def encode (address : Address) : ByteArray :=
  ⟨(StrKey.writeDigits 69 (packet address * 2)).toArray⟩

private def addressOfDigits (digits : Nat) : Option Address :=
  let data := digits / (2 * 65536)
  let version := data / 2^320
  let base := BitVec.ofNat 256 (data / 2^64)
  let id := BitVec.ofNat 64 data
  if version = 96 then some (.account base id)
  else if version = 176 then some (.contract base id)
  else none

/-- Accept canonical muxed StrKeys. Re-encoding checks CRC and the unused bit. -/
def decode (input : ByteArray) : Option Address := do
  if input.size ≠ 69 then none
  else
    let digits ← StrKey.readDigits input.data.toList
    let address ← addressOfDigits digits
    if encode address = input then some address else none

@[simp] theorem encode_size (address : Address) : (encode address).size = 69 := by
  simp [encode, ← ByteArray.size_data]

private theorem padded_packet_lt (address : Address) : packet address * 2 < 32^69 := by
  have baseFits := address.base.payload.isLt
  have idFits := address.id.isLt
  have checksumFits := StrKey.checksum_lt 41 (content address)
  have versionFits : address.version ≤ 176 := by cases address <;> simp [Address.version]
  dsimp only [packet]
  simp only [content] at *
  omega

private theorem address_of_packet (address : Address) :
    addressOfDigits (packet address * 2) = some address := by
  have checksumFits := StrKey.checksum_lt 41 (content address)
  have data : packet address * 2 / (2 * 65536) = content address := by
    dsimp only [packet]
    omega
  have baseFits := address.base.payload.isLt
  have idFits := address.id.isLt
  have base : BitVec.ofNat 256 (content address / 2^64) = address.base.payload := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    unfold content
    omega
  have id : BitVec.ofNat 64 (content address) = address.id := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    unfold content
    omega
  have version : content address / 2^320 = address.version := by
    unfold content
    omega
  simp only [addressOfDigits, data, base, id, version]
  cases address <;> rfl

private theorem decode_of (input : ByteArray) (digits : Nat) (address : Address)
    (size : input.size = 69) (read : StrKey.readDigits input.data.toList = some digits)
    (parsed : addressOfDigits digits = some address) (canonical : encode address = input) :
    decode input = some address := by
  rw [decode, size, ite_eq_right (by decide : ¬(69 : Nat) ≠ 69), read]
  change (addressOfDigits digits).bind _ = _
  rw [parsed]
  change (if encode address = input then some address else none) = _
  exact ite_eq_left canonical

private theorem read_encode_digits (address : Address) :
    StrKey.readDigits (encode address).data.toList = some (packet address * 2) := by
  change StrKey.readDigits (StrKey.writeDigits 69 (packet address * 2)).toArray.toList = _
  rw [List.toList_toArray, StrKey.read_write_digits, Nat.mod_eq_of_lt (padded_packet_lt address)]

theorem decode_encode (address : Address) : decode (encode address) = some address :=
  decode_of _ _ _ (encode_size address) (read_encode_digits address) (address_of_packet address) rfl

theorem decode_iff (input : ByteArray) (address : Address) :
    decode input = some address ↔ encode address = input := by
  constructor
  · intro result
    unfold decode at result
    split at result
    · contradiction
    · cases read : StrKey.readDigits input.data.toList with
      | none => simp [read, Option.bind] at result
      | some digits =>
        rw [read] at result
        change (addressOfDigits digits).bind _ = _ at result
        cases parsed : addressOfDigits digits with
        | none => simp [parsed, Option.bind] at result
        | some candidate =>
          rw [parsed] at result
          change (if encode candidate = input then some candidate else none) = _ at result
          split at result
          next canonical =>
            cases Option.some.inj result
            exact canonical
          next => contradiction
  · rintro rfl
    exact decode_encode address

theorem encode_injective {first second : Address} (same : encode first = encode second) :
    first = second := by
  exact Option.some.inj ((decode_encode first).symm.trans
    ((congrArg decode same).trans (decode_encode second)))

theorem nonzero_padding_rejected (input : ByteArray) (digits : Nat)
    (read : StrKey.readDigits input.data.toList = some digits) (odd : digits % 2 = 1) :
    decode input = none := by
  cases parsed : decode input with
  | none => rfl
  | some address =>
    have canonical := (decode_iff input address).mp parsed
    rw [← canonical, read_encode_digits] at read
    have same := Option.some.inj read
    omega

end SorobanLean.Host.MuxedStrKey
