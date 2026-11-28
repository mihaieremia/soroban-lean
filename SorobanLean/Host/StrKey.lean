import SorobanLean.Host.ScValEncode

namespace SorobanLean.Host.StrKey

inductive Address where
  | account (key : BitVec 256)
  | contract (hash : BitVec 256)
  deriving DecidableEq, Repr

def Address.payload : Address → BitVec 256
  | .account key => key
  | .contract hash => hash

def Address.version : Address → Nat
  | .account _ => 48
  | .contract _ => 16

private def crcBit (crc : UInt16) : UInt16 :=
  if crc &&& 0x8000 != 0 then (crc <<< 1) ^^^ 0x1021 else crc <<< 1

private def crcBits : Nat → UInt16 → UInt16
  | 0, crc => crc
  | n + 1, crc => crcBits n (crcBit crc)

/-- CRC-16/XMODEM with a zero initial register. -/
def crc16 (bytes : ByteArray) : UInt16 :=
  bytes.data.foldl
    (fun crc byte => crcBits 8 (crc ^^^ (byte.toUInt16 <<< (8 : UInt16)))) 0

private def payloadNat (address : Address) : Nat :=
  address.version * 2^256 + address.payload.toNat

/-- The CRC is appended low byte first. -/
private def checksumNat (content : Nat) : Nat :=
  let crc := crc16 (ScValEncode.writeBE 33 content)
  crc.toNat % 256 * 256 + crc.toNat / 256

private def packet (address : Address) : Nat :=
  let content := payloadNat address
  content * 65536 + checksumNat content

private def digitByte (digit : Nat) : UInt8 :=
  UInt8.ofNat (if digit < 26 then 65 + digit else 50 + (digit - 26))

private def byteDigit (byte : UInt8) : Option Nat :=
  let code := byte.toNat
  if 65 ≤ code ∧ code ≤ 90 then some (code - 65)
  else if 50 ≤ code ∧ code ≤ 55 then some (code - 50 + 26)
  else none

private def writeDigits : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, value => digitByte (value / 32^n % 32) :: writeDigits n value

private def readDigits : List UInt8 → Option Nat
  | [] => some 0
  | byte :: rest => do
    let digit ← byteDigit byte
    return digit * 32^rest.length + (← readDigits rest)

/-- Encode the 35-byte packet as 56 RFC 4648 Base32 characters without padding. -/
def encode (address : Address) : ByteArray :=
  ⟨(writeDigits 56 (packet address)).toArray⟩

private def addressOfPacket (value : Nat) : Option Address :=
  let content := value / 65536
  let payload := BitVec.ofNat 256 content
  let version := content / 2^256
  if version = 48 then some (.account payload)
  else if version = 16 then some (.contract payload)
  else none

/-- Accept the canonical representation of a regular account or contract address.
    Re-encoding checks the CRC as well as the canonical spelling. -/
def decode (input : ByteArray) : Option Address := do
  if input.size ≠ 56 then none
  else
    let value ← readDigits input.data.toList
    let address ← addressOfPacket value
    if encode address = input then some address else none

private theorem byte_digit (digit : Nat) (inside : digit < 32) :
    byteDigit (digitByte digit) = some digit := by
  by_cases lower : digit < 26
  · have fits : 65 + digit < 256 := by omega
    have valid : 65 ≤ 65 + digit ∧ 65 + digit ≤ 90 := by omega
    simp [byteDigit, digitByte, lower, UInt8.toNat_ofNat, Nat.mod_eq_of_lt fits, valid]
  · have fits : 50 + (digit - 26) < 256 := by omega
    have invalid : ¬(65 ≤ 50 + (digit - 26) ∧ 50 + (digit - 26) ≤ 90) := by omega
    have valid : 50 ≤ 50 + (digit - 26) ∧ 50 + (digit - 26) ≤ 55 := by omega
    simp [byteDigit, digitByte, lower, UInt8.toNat_ofNat, Nat.mod_eq_of_lt fits, invalid, valid]
    omega

@[simp] private theorem write_digits_length (n value : Nat) :
    (writeDigits n value).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [writeDigits, ih]

private theorem read_write_digits (n value : Nat) :
    readDigits (writeDigits n value) = some (value % 32^n) := by
  induction n with
  | zero => simp [readDigits, writeDigits, Nat.mod_one]
  | succ n ih =>
    simp only [writeDigits, readDigits, byte_digit _ (Nat.mod_lt _ (by decide)),
      write_digits_length, ih, Bind.bind, Option.bind, Pure.pure]
    congr 1
    rw [Nat.pow_succ, Nat.mod_mul]
    ac_rfl

@[simp] theorem encode_size (address : Address) : (encode address).size = 56 := by
  simp [encode, ← ByteArray.size_data]

private theorem checksum_lt (content : Nat) : checksumNat content < 65536 := by
  dsimp only [checksumNat]
  have fits := (crc16 (ScValEncode.writeBE 33 content)).toBitVec.isLt
  have remainder := Nat.mod_lt (crc16 (ScValEncode.writeBE 33 content)).toNat (by decide : 0 < 256)
  change (crc16 (ScValEncode.writeBE 33 content)).toNat < 65536 at fits
  omega

private theorem packet_lt (address : Address) : packet address < 32^56 := by
  have payloadFits := address.payload.isLt
  have checksumFits := checksum_lt (payloadNat address)
  have versionFits : address.version ≤ 48 := by cases address <;> simp [Address.version]
  dsimp only [packet]
  simp only [payloadNat] at *
  omega

private theorem address_of_packet (address : Address) :
    addressOfPacket (packet address) = some address := by
  have checksumFits := checksum_lt (payloadNat address)
  have content : packet address / 65536 = payloadNat address := by
    dsimp only [packet]
    omega
  have fits := address.payload.isLt
  have key : BitVec.ofNat 256 (payloadNat address) = address.payload := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    unfold payloadNat
    omega
  have version : payloadNat address / 2^256 = address.version := by
    unfold payloadNat
    omega
  simp only [addressOfPacket, content, key, version]
  cases address <;> rfl

private theorem decode_of (input : ByteArray) (value : Nat) (address : Address)
    (size : input.size = 56) (digits : readDigits input.data.toList = some value)
    (parsed : addressOfPacket value = some address) (canonical : encode address = input) :
    decode input = some address := by
  rw [decode, size, ite_eq_right (by decide : ¬(56 : Nat) ≠ 56), digits]
  change (addressOfPacket value).bind _ = _
  rw [parsed]
  change (if encode address = input then some address else none) = _
  exact ite_eq_left canonical

theorem decode_encode (address : Address) : decode (encode address) = some address := by
  have digits : readDigits (encode address).data.toList = some (packet address) := by
    change readDigits (writeDigits 56 (packet address)).toArray.toList = _
    rw [List.toList_toArray, read_write_digits, Nat.mod_eq_of_lt (packet_lt address)]
  exact decode_of _ _ _ (encode_size address) digits (address_of_packet address) rfl

theorem decode_iff (input : ByteArray) (address : Address) :
    decode input = some address ↔ encode address = input := by
  constructor
  · intro result
    unfold decode at result
    split at result
    · contradiction
    · cases digits : readDigits input.data.toList with
      | none => simp [digits, Option.bind] at result
      | some value =>
        rw [digits] at result
        change (addressOfPacket value).bind _ = _ at result
        cases parsed : addressOfPacket value with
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

end SorobanLean.Host.StrKey
