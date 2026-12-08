import SorobanLean.Host.LedgerState
import SorobanLean.Host.SacAllowance
import SorobanLean.Host.SacContractBalance
import SorobanLean.Host.SacMetadata
import SorobanLean.Host.StellarAsset
import SorobanLean.ProofAudit
import SorobanLean.SDK.Storage

namespace SorobanLean.SDK.StorageCodecs

open SorobanLean.Host

/-- Verified bidirectional value codec between a Lean type `α` and Soroban `RuntimeVal`. -/
structure ValCodec (α : Type) where
  encode : α → RuntimeVal
  decode : RuntimeVal → Except HostError α
  roundtrip : ∀ x, decode (encode x) = .ok x
  injective : Function.Injective encode

/-- Build a `ValCodec` by deriving `injective` automatically from `roundtrip`. -/
def ValCodec.mkOfRoundtrip {α : Type} (encode : α → RuntimeVal)
    (decode : RuntimeVal → Except HostError α)
    (roundtrip : ∀ x, decode (encode x) = .ok x) : ValCodec α where
  encode := encode
  decode := decode
  roundtrip := roundtrip
  injective := fun ⦃a b⦄ h => by
    have ha := roundtrip a
    have hb := roundtrip b
    rw [h] at ha
    exact Except.ok.inj (ha.symm.trans hb)

/-- Transport a `ValCodec` across a left-invertible mapping `ofBeta : β → α`, `toBeta : α → β`. -/
def ValCodec.iso {α β : Type} (c : ValCodec α) (toBeta : α → β) (ofBeta : β → α)
    (leftInv : ∀ b, toBeta (ofBeta b) = b) : ValCodec β :=
  ValCodec.mkOfRoundtrip
    (fun b => c.encode (ofBeta b))
    (fun raw => (c.decode raw).map toBeta)
    (fun b => by simp [c.roundtrip, Except.map, leftInv])

/-- Verified injective storage-key codec from a Lean key type `κ` into Soroban `RuntimeVal`. -/
structure KeyCodec (κ : Type) where
  encode : κ → RuntimeVal
  injective : Function.Injective encode

/-- Every `ValCodec` induces a `KeyCodec` via its injective encoder. -/
def ValCodec.toKeyCodec {α : Type} (vc : ValCodec α) : KeyCodec α where
  encode := vc.encode
  injective := vc.injective

/-- Pull back a `KeyCodec` along an injective function. -/
def KeyCodec.contramap {α β : Type} (c : KeyCodec α) (f : β → α)
    (hf : Function.Injective f) : KeyCodec β where
  encode := fun b => c.encode (f b)
  injective := fun ⦃_ _⦄ h => hf (c.injective h)

/-! ## Built-in `ValCodec` Instances -/

namespace ValCodec

def unit : ValCodec Unit :=
  mkOfRoundtrip
    (fun _ => .void)
    (fun
      | .void => .ok ()
      | _ => .error HostError.unexpectedType)
    (fun | () => rfl)

def bool : ValCodec Bool :=
  mkOfRoundtrip
    RuntimeVal.bool
    (fun
      | .bool b => .ok b
      | _ => .error HostError.unexpectedType)
    (fun _ => rfl)

def u32 : ValCodec UInt32 :=
  mkOfRoundtrip
    (fun n => .u32 n.toBitVec)
    (fun
      | .u32 bits => .ok (UInt32.ofBitVec bits)
      | _ => .error HostError.unexpectedType)
    (fun n => by cases n; rfl)

def u64 : ValCodec UInt64 :=
  mkOfRoundtrip
    (fun n => .u64 n.toBitVec)
    (fun
      | .u64 bits => .ok (UInt64.ofBitVec bits)
      | _ => .error HostError.unexpectedType)
    (fun n => by cases n; rfl)

def i128Bits : ValCodec (BitVec 128) :=
  mkOfRoundtrip
    (RuntimeVal.int128 .signed)
    (fun
      | .int128 .signed bits => .ok bits
      | _ => .error HostError.unexpectedType)
    (fun _ => rfl)

def i128Bounded : ValCodec { v : Int // SacContractBalance.Fits v } :=
  mkOfRoundtrip
    (fun x => .int128 .signed (BitVec.ofInt 128 x.1))
    (fun
      | .int128 .signed bits => .ok ⟨bits.toInt, ⟨BitVec.le_toInt bits, BitVec.toInt_lt⟩⟩
      | _ => .error HostError.unexpectedType)
    (fun ⟨v, hFits⟩ => by
      have hEq : (BitVec.ofInt 128 v).toInt = v :=
        BitVec.toInt_ofInt_eq_self (by decide) hFits.1 hFits.2
      simp only [Except.ok.injEq]
      exact Subtype.ext hEq)

def u128Bits : ValCodec (BitVec 128) :=
  mkOfRoundtrip
    (RuntimeVal.int128 .unsigned)
    (fun
      | .int128 .unsigned bits => .ok bits
      | _ => .error HostError.unexpectedType)
    (fun _ => rfl)

def bytes : ValCodec ByteArray :=
  mkOfRoundtrip
    RuntimeVal.bytes
    (fun
      | .bytes b => .ok b
      | _ => .error HostError.unexpectedType)
    (fun _ => rfl)

def string : ValCodec ByteArray :=
  mkOfRoundtrip
    RuntimeVal.string
    (fun
      | .string s => .ok s
      | _ => .error HostError.unexpectedType)
    (fun _ => rfl)

def symbol : ValCodec ByteArray :=
  mkOfRoundtrip
    RuntimeVal.symbol
    (fun
      | .symbol s => .ok s
      | _ => .error HostError.unexpectedType)
    (fun _ => rfl)

def contractId : ValCodec Auth.ContractId :=
  mkOfRoundtrip
    RuntimeVal.contractAddress
    (fun
      | .contractAddress id => .ok id
      | _ => .error HostError.unexpectedType)
    (fun _ => rfl)

def address : ValCodec StellarAsset.Address :=
  mkOfRoundtrip
    StellarAsset.Address.value
    StellarAsset.address
    (fun a => by cases a <;> rfl)

def timepoint : ValCodec UInt64 :=
  mkOfRoundtrip
    (fun t => .timepoint t.toBitVec)
    (fun
      | .timepoint bits => .ok (UInt64.ofBitVec bits)
      | _ => .error HostError.unexpectedType)
    (fun t => by cases t; rfl)

def duration : ValCodec UInt64 :=
  mkOfRoundtrip
    (fun d => .duration d.toBitVec)
    (fun
      | .duration bits => .ok (UInt64.ofBitVec bits)
      | _ => .error HostError.unexpectedType)
    (fun d => by cases d; rfl)

def option {α : Type} (c : ValCodec α) : ValCodec (Option α) :=
  mkOfRoundtrip
    (fun
      | none => .vector []
      | some x => .vector [c.encode x])
    (fun
      | .vector [] => .ok none
      | .vector [v] => (c.decode v).map some
      | _ => .error HostError.unexpectedType)
    (fun
      | none => rfl
      | some x => by simp [c.roundtrip, Except.map])

def pair {α β : Type} (c1 : ValCodec α) (c2 : ValCodec β) : ValCodec (α × β) :=
  mkOfRoundtrip
    (fun p => .vector [c1.encode p.1, c2.encode p.2])
    (fun
      | .vector [v1, v2] => do
        let a ← c1.decode v1
        let b ← c2.decode v2
        return (a, b)
      | _ => .error HostError.unexpectedType)
    (fun ⟨a, b⟩ => by simp [c1.roundtrip, c2.roundtrip, Bind.bind, Except.bind, Pure.pure, Except.pure])

def triple {α β γ : Type} (c1 : ValCodec α) (c2 : ValCodec β) (c3 : ValCodec γ) :
    ValCodec (α × β × γ) :=
  mkOfRoundtrip
    (fun t => .vector [c1.encode t.1, c2.encode t.2.1, c3.encode t.2.2])
    (fun
      | .vector [v1, v2, v3] => do
        let a ← c1.decode v1
        let b ← c2.decode v2
        let g ← c3.decode v3
        return (a, b, g)
      | _ => .error HostError.unexpectedType)
    (fun ⟨a, b, g⟩ => by
      simp [c1.roundtrip, c2.roundtrip, c3.roundtrip, Bind.bind, Except.bind, Pure.pure, Except.pure])

private def decodeListAux {α : Type} (c : ValCodec α) : List RuntimeVal → Except HostError (List α)
  | [] => .ok []
  | v :: vs => do
    let x ← c.decode v
    let xs ← decodeListAux c vs
    return x :: xs

private theorem decodeListAux_map {α : Type} (c : ValCodec α) (xs : List α) :
    decodeListAux c (xs.map c.encode) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [decodeListAux, c.roundtrip, ih, Bind.bind, Except.bind, Pure.pure, Except.pure]

def list {α : Type} (c : ValCodec α) : ValCodec (List α) :=
  mkOfRoundtrip
    (fun xs => .vector (xs.map c.encode))
    (fun
      | .vector vs => decodeListAux c vs
      | _ => .error HostError.unexpectedType)
    (decodeListAux_map c)

/-- `#[contracttype]` two-field struct map codec:
`[(.symbol f1.toUTF8, c1.encode p.1), (.symbol f2.toUTF8, c2.encode p.2)]`. -/
def map2 {α β : Type} (f1 f2 : String) (_hNe : f1 ≠ f2) (c1 : ValCodec α) (c2 : ValCodec β) :
    ValCodec (α × β) :=
  mkOfRoundtrip
    (fun p => .map [(.symbol f1.toUTF8, c1.encode p.1), (.symbol f2.toUTF8, c2.encode p.2)])
    (fun
      | .map [(k1, v1), (k2, v2)] => do
        SacContractBalance.checkField f1 k1
        SacContractBalance.checkField f2 k2
        let a ← c1.decode v1
        let b ← c2.decode v2
        return (a, b)
      | _ => .error HostError.unexpectedType)
    (fun ⟨a, b⟩ => by
      simp [SacContractBalance.checkField, c1.roundtrip, c2.roundtrip,
        Bind.bind, Except.bind, Pure.pure, Except.pure])

end ValCodec

/-! ## Built-in `KeyCodec` Instances and `#[contracttype]` Tagged Key Builders -/

/-- Canonical `#[contracttype]` enum variant vector `.vector (.symbol tag.toUTF8 :: args)`. -/
def taggedKey (tag : String) (args : List RuntimeVal) : RuntimeVal :=
  .vector (.symbol tag.toUTF8 :: args)

namespace KeyCodec

def unit : KeyCodec Unit := ValCodec.unit.toKeyCodec
def bool : KeyCodec Bool := ValCodec.bool.toKeyCodec
def u32 : KeyCodec UInt32 := ValCodec.u32.toKeyCodec
def u64 : KeyCodec UInt64 := ValCodec.u64.toKeyCodec
def i128Bits : KeyCodec (BitVec 128) := ValCodec.i128Bits.toKeyCodec
def i128Bounded : KeyCodec { v : Int // SacContractBalance.Fits v } := ValCodec.i128Bounded.toKeyCodec
def u128Bits : KeyCodec (BitVec 128) := ValCodec.u128Bits.toKeyCodec
def bytes : KeyCodec ByteArray := ValCodec.bytes.toKeyCodec
def string : KeyCodec ByteArray := ValCodec.string.toKeyCodec
def symbol : KeyCodec ByteArray := ValCodec.symbol.toKeyCodec
def contractId : KeyCodec Auth.ContractId := ValCodec.contractId.toKeyCodec
def address : KeyCodec StellarAsset.Address := ValCodec.address.toKeyCodec
def timepoint : KeyCodec UInt64 := ValCodec.timepoint.toKeyCodec
def duration : KeyCodec UInt64 := ValCodec.duration.toKeyCodec

def option {α : Type} (c : KeyCodec α) : KeyCodec (Option α) where
  encode
    | none => .vector []
    | some x => .vector [c.encode x]
  injective := fun ⦃x y⦄ h => by
    cases x <;> cases y <;> simp at h
    · rfl
    · exact congrArg some (c.injective h)

def pair {α β : Type} (c1 : KeyCodec α) (c2 : KeyCodec β) : KeyCodec (α × β) where
  encode p := .vector [c1.encode p.1, c2.encode p.2]
  injective := fun ⦃p1 p2⦄ h => by
    rcases p1 with ⟨a1, b1⟩
    rcases p2 with ⟨a2, b2⟩
    simp at h
    exact Prod.ext (c1.injective h.1) (c2.injective h.2)

def triple {α β γ : Type} (c1 : KeyCodec α) (c2 : KeyCodec β) (c3 : KeyCodec γ) :
    KeyCodec (α × β × γ) where
  encode t := .vector [c1.encode t.1, c2.encode t.2.1, c3.encode t.2.2]
  injective := fun ⦃t1 t2⦄ h => by
    rcases t1 with ⟨a1, b1, g1⟩
    rcases t2 with ⟨a2, b2, g2⟩
    simp at h
    exact Prod.ext (c1.injective h.1) (Prod.ext (c2.injective h.2.1) (c3.injective h.2.2))

private theorem map_injective {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys <;> simp at h
    rfl
  | cons x rest ih =>
    intro ys h
    cases ys with
    | nil => simp at h
    | cons y ysRest =>
      simp at h
      rw [hf h.1, ih h.2]

def list {α : Type} (c : KeyCodec α) : KeyCodec (List α) where
  encode xs := .vector (xs.map c.encode)
  injective := fun ⦃_ _⦄ h => map_injective c.injective (by simpa using h)

/-- Unit enum-variant key `#[contracttype] enum Key { Tag }` -> `.vector [.symbol tag.toUTF8]`. -/
def unitTag (tag : String) : KeyCodec Unit where
  encode _ := taggedKey tag []
  injective := fun ⦃a b⦄ _ => by cases a; cases b; rfl

/-- Single-payload enum-variant key `#[contracttype] enum Key { Tag(α) }` ->
`.vector [.symbol tag.toUTF8, c.encode x]`. -/
def tagged1 {α : Type} (tag : String) (c : KeyCodec α) : KeyCodec α where
  encode x := taggedKey tag [c.encode x]
  injective := fun ⦃_ _⦄ h => c.injective (by simpa [taggedKey] using h)

/-- Two-payload enum-variant key `#[contracttype] enum Key { Tag(α, β) }` ->
`.vector [.symbol tag.toUTF8, c1.encode p.1, c2.encode p.2]`. -/
def tagged2 {α β : Type} (tag : String) (c1 : KeyCodec α) (c2 : KeyCodec β) :
    KeyCodec (α × β) where
  encode p := taggedKey tag [c1.encode p.1, c2.encode p.2]
  injective := fun ⦃p1 p2⦄ h => by
    rcases p1 with ⟨a1, b1⟩
    rcases p2 with ⟨a2, b2⟩
    simp [taggedKey] at h
    exact Prod.ext (c1.injective h.1) (c2.injective h.2)

end KeyCodec

/-- Combine a `KeyCodec` and a `ValCodec` into an `SDK.Storage.Codec`. -/
def toStorageCodec {κ ν : Type} (kc : KeyCodec κ) (vc : ValCodec ν) :
    SDK.Storage.Codec κ RuntimeVal ν RuntimeVal HostError where
  encodeKey := kc.encode
  encodeValue := vc.encode
  decodeValue := vc.decode

/-! ## Pre-Proved Tag Collision-Freedom Theorems -/

theorem toUTF8_ne_of_ne {s1 s2 : String} (h : s1 ≠ s2) : s1.toUTF8 ≠ s2.toUTF8 := by
  simpa [String.toUTF8] using mt String.toByteArray_inj.mp h

theorem tagged_ne_of_tag_ne {tag1 tag2 : String} (args1 args2 : List RuntimeVal)
    (hNe : tag1.toUTF8 ≠ tag2.toUTF8) :
    taggedKey tag1 args1 ≠ taggedKey tag2 args2 := by
  intro h
  simp [taggedKey] at h
  exact hNe h.1

theorem tagged_ne_executableTag (tag : String) (args : List RuntimeVal) (bytes : ByteArray) :
    taggedKey tag args ≠ .executableTag bytes := by
  simp [taggedKey]

theorem tagged_ne_nonceKeyVal (tag : String) (args : List RuntimeVal) (key : AuthNonce.Key)
    (hNe : tag.toUTF8 ≠ "LedgerKeyNonce".toUTF8) :
    taggedKey tag args ≠ LedgerState.nonceKeyVal key := by
  intro h
  simp [taggedKey, LedgerState.nonceKeyVal] at h
  exact hNe h.1

theorem taggedSlot_ne_nonceSlot (contract : Auth.ContractId)
    (durability : Host.Storage.Durability) (tag : String) (args : List RuntimeVal)
    (hNe : tag.toUTF8 ≠ "LedgerKeyNonce".toUTF8) (key : AuthNonce.Key) :
    (⟨contract, durability, taggedKey tag args⟩ : Host.Storage.Slot Auth.ContractId RuntimeVal) ≠
      LedgerState.nonceSlot key := by
  intro h
  exact tagged_ne_nonceKeyVal tag args key hNe (congrArg Host.Storage.Slot.key h)

theorem tagged_ne_sacBalanceKey (tag : String) (args : List RuntimeVal) (owner : Auth.ContractId)
    (hNe : tag.toUTF8 ≠ "Balance".toUTF8) :
    taggedKey tag args ≠ SacContractBalance.key owner := by
  intro h
  simp [taggedKey, SacContractBalance.key] at h
  exact hNe h.1

theorem tagged_ne_sacAllowanceKey (tag : String) (args : List RuntimeVal)
    (owner spender : RuntimeVal) (hNe : tag.toUTF8 ≠ "Allowance".toUTF8) :
    taggedKey tag args ≠ SacAllowance.key owner spender := by
  intro h
  simp [taggedKey, SacAllowance.key] at h
  exact hNe h.1

theorem tagged_ne_sacMetadata (tag : String) (args : List RuntimeVal)
    (hAsset : tag.toUTF8 ≠ "AssetInfo".toUTF8)
    (hAdmin : tag.toUTF8 ≠ "Admin".toUTF8) :
    taggedKey tag args ≠ SacMetadata.assetKey ∧
      taggedKey tag args ≠ SacMetadata.adminKey ∧
      taggedKey tag args ≠ SacMetadata.metadataKey := by
  refine ⟨?_, ?_, by simp [taggedKey, SacMetadata.metadataKey, SacMetadata.symbolValue]⟩
  · intro h
    simp [taggedKey, SacMetadata.assetKey, SacMetadata.symbolValue] at h
    exact hAsset h.1
  · intro h
    simp [taggedKey, SacMetadata.adminKey, SacMetadata.symbolValue] at h
    exact hAdmin h.1

/-! ## `SDK.Storage` Read-After-Write and Frame Preservation Theorems -/

section SdkStorageFrames

variable {ContractId : Type} [DecidableEq ContractId]

/-- `SDK.Storage.get` after `SDK.Storage.set` on the same slot returns `some value` automatically
via `vc.roundtrip`. -/
theorem get_after_set_same {κ ν : Type}
    (ctx : Host.Storage.Context ContractId RuntimeVal)
    (state next : Host.Storage.State ContractId RuntimeVal RuntimeVal)
    (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ) (value : ν)
    (hset : SDK.Storage.set ctx state durability (toStorageCodec kc vc) key value = .ok next) :
    SDK.Storage.get ctx next durability (toStorageCodec kc vc) key = .ok (some value) :=
  SDK.Storage.get_after_set ctx state next durability (toStorageCodec kc vc) key value hset
    (vc.roundtrip value)

/-- `SDK.Storage.get` after `SDK.Storage.remove` on the same slot returns `none`. -/
theorem get_after_remove_same {κ ν : Type}
    (ctx : Host.Storage.Context ContractId RuntimeVal)
    (state next : Host.Storage.State ContractId RuntimeVal RuntimeVal)
    (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ)
    (hremove : SDK.Storage.remove ctx state durability (toStorageCodec kc vc) key = .ok next) :
    SDK.Storage.get ctx next durability (toStorageCodec kc vc) key = .ok none :=
  SDK.Storage.get_after_remove ctx state next durability (toStorageCodec kc vc) key hremove

/-- General slot-inequality frame theorem for `SDK.Storage.set`: writing `(dur1, kc1, vc1, k1)`
preserves `SDK.Storage.get` at any distinct slot `(dur2, kc2, vc2, k2)`. -/
theorem get_after_set_ne_slot {κ1 ν1 κ2 ν2 : Type}
    (ctx : Host.Storage.Context ContractId RuntimeVal)
    (state next : Host.Storage.State ContractId RuntimeVal RuntimeVal)
    (dur1 dur2 : Host.Storage.Durability)
    (kc1 : KeyCodec κ1) (vc1 : ValCodec ν1) (k1 : κ1) (v1 : ν1)
    (kc2 : KeyCodec κ2) (vc2 : ValCodec ν2) (k2 : κ2)
    (hSlotNe : ctx.slot dur2 (kc2.encode k2) ≠ ctx.slot dur1 (kc1.encode k1))
    (hset : SDK.Storage.set ctx state dur1 (toStorageCodec kc1 vc1) k1 v1 = .ok next) :
    SDK.Storage.get ctx next dur2 (toStorageCodec kc2 vc2) k2 =
      SDK.Storage.get ctx state dur2 (toStorageCodec kc2 vc2) k2 := by
  have hOther := (Host.Storage.put_contract_data_effect ctx state next dur1
    (kc1.encode k1) (vc1.encode v1) hset).2.2 _ hSlotNe
  simp only [SDK.Storage.get_spec, toStorageCodec, Host.Storage.valueAt, hOther]

/-- Writing `k1` preserves `SDK.Storage.get` at any `k2 ≠ k1` under the same `KeyCodec` (via `kc.injective`). -/
theorem get_after_set_other {κ ν1 ν2 : Type}
    (ctx : Host.Storage.Context ContractId RuntimeVal)
    (state next : Host.Storage.State ContractId RuntimeVal RuntimeVal)
    (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc1 : ValCodec ν1) (vc2 : ValCodec ν2)
    (k1 k2 : κ) (v1 : ν1) (hNe : k2 ≠ k1)
    (hset : SDK.Storage.set ctx state durability (toStorageCodec kc vc1) k1 v1 = .ok next) :
    SDK.Storage.get ctx next durability (toStorageCodec kc vc2) k2 =
      SDK.Storage.get ctx state durability (toStorageCodec kc vc2) k2 := by
  apply get_after_set_ne_slot ctx state next durability durability kc vc1 k1 v1 kc vc2 k2 _ hset
  intro hEq
  exact hNe (kc.injective (congrArg Host.Storage.Slot.key hEq))

/-- Writing in `dur1` preserves `SDK.Storage.get` in any distinct durability `dur2 ≠ dur1`. -/
theorem get_after_set_diff_durability {κ1 ν1 κ2 ν2 : Type}
    (ctx : Host.Storage.Context ContractId RuntimeVal)
    (state next : Host.Storage.State ContractId RuntimeVal RuntimeVal)
    (dur1 dur2 : Host.Storage.Durability)
    (kc1 : KeyCodec κ1) (vc1 : ValCodec ν1) (k1 : κ1) (v1 : ν1)
    (kc2 : KeyCodec κ2) (vc2 : ValCodec ν2) (k2 : κ2)
    (hDurNe : dur2 ≠ dur1)
    (hset : SDK.Storage.set ctx state dur1 (toStorageCodec kc1 vc1) k1 v1 = .ok next) :
    SDK.Storage.get ctx next dur2 (toStorageCodec kc2 vc2) k2 =
      SDK.Storage.get ctx state dur2 (toStorageCodec kc2 vc2) k2 :=
  get_after_set_ne_slot ctx state next dur1 dur2 kc1 vc1 k1 v1 kc2 vc2 k2
    (fun hEq => hDurNe (congrArg Host.Storage.Slot.durability hEq)) hset

/-- Writing at `kc1.encode k1` preserves `SDK.Storage.get` at any distinct encoded key `kc2.encode k2`. -/
theorem get_after_set_diff_encoded_key {κ1 ν1 κ2 ν2 : Type}
    (ctx : Host.Storage.Context ContractId RuntimeVal)
    (state next : Host.Storage.State ContractId RuntimeVal RuntimeVal)
    (dur1 dur2 : Host.Storage.Durability)
    (kc1 : KeyCodec κ1) (vc1 : ValCodec ν1) (k1 : κ1) (v1 : ν1)
    (kc2 : KeyCodec κ2) (vc2 : ValCodec ν2) (k2 : κ2)
    (hKeyNe : kc2.encode k2 ≠ kc1.encode k1)
    (hset : SDK.Storage.set ctx state dur1 (toStorageCodec kc1 vc1) k1 v1 = .ok next) :
    SDK.Storage.get ctx next dur2 (toStorageCodec kc2 vc2) k2 =
      SDK.Storage.get ctx state dur2 (toStorageCodec kc2 vc2) k2 :=
  get_after_set_ne_slot ctx state next dur1 dur2 kc1 vc1 k1 v1 kc2 vc2 k2
    (fun hEq => hKeyNe (congrArg Host.Storage.Slot.key hEq)) hset

/-- General slot-inequality frame theorem for `SDK.Storage.remove`. -/
theorem get_after_remove_ne_slot {κ1 ν1 κ2 ν2 : Type}
    (ctx : Host.Storage.Context ContractId RuntimeVal)
    (state next : Host.Storage.State ContractId RuntimeVal RuntimeVal)
    (dur1 dur2 : Host.Storage.Durability)
    (kc1 : KeyCodec κ1) (vc1 : ValCodec ν1) (k1 : κ1)
    (kc2 : KeyCodec κ2) (vc2 : ValCodec ν2) (k2 : κ2)
    (hSlotNe : ctx.slot dur2 (kc2.encode k2) ≠ ctx.slot dur1 (kc1.encode k1))
    (hremove : SDK.Storage.remove ctx state dur1 (toStorageCodec kc1 vc1) k1 = .ok next) :
    SDK.Storage.get ctx next dur2 (toStorageCodec kc2 vc2) k2 =
      SDK.Storage.get ctx state dur2 (toStorageCodec kc2 vc2) k2 := by
  have hOther := (Host.Storage.del_contract_data_effect ctx state next dur1
    (kc1.encode k1) hremove).2 _ hSlotNe
  simp only [SDK.Storage.get_spec, toStorageCodec, Host.Storage.valueAt, hOther]

/-- Removing `k1` preserves `SDK.Storage.get` at any `k2 ≠ k1` under the same `KeyCodec` (via `kc.injective`). -/
theorem get_after_remove_other {κ ν1 ν2 : Type}
    (ctx : Host.Storage.Context ContractId RuntimeVal)
    (state next : Host.Storage.State ContractId RuntimeVal RuntimeVal)
    (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc1 : ValCodec ν1) (vc2 : ValCodec ν2)
    (k1 k2 : κ) (hNe : k2 ≠ k1)
    (hremove : SDK.Storage.remove ctx state durability (toStorageCodec kc vc1) k1 = .ok next) :
    SDK.Storage.get ctx next durability (toStorageCodec kc vc2) k2 =
      SDK.Storage.get ctx state durability (toStorageCodec kc vc2) k2 := by
  apply get_after_remove_ne_slot ctx state next durability durability kc vc1 k1 kc vc2 k2 _ hremove
  intro hEq
  exact hNe (kc.injective (congrArg Host.Storage.Slot.key hEq))

/-- Removing in `dur1` preserves `SDK.Storage.get` in any distinct durability `dur2 ≠ dur1`. -/
theorem get_after_remove_diff_durability {κ1 ν1 κ2 ν2 : Type}
    (ctx : Host.Storage.Context ContractId RuntimeVal)
    (state next : Host.Storage.State ContractId RuntimeVal RuntimeVal)
    (dur1 dur2 : Host.Storage.Durability)
    (kc1 : KeyCodec κ1) (vc1 : ValCodec ν1) (k1 : κ1)
    (kc2 : KeyCodec κ2) (vc2 : ValCodec ν2) (k2 : κ2)
    (hDurNe : dur2 ≠ dur1)
    (hremove : SDK.Storage.remove ctx state dur1 (toStorageCodec kc1 vc1) k1 = .ok next) :
    SDK.Storage.get ctx next dur2 (toStorageCodec kc2 vc2) k2 =
      SDK.Storage.get ctx state dur2 (toStorageCodec kc2 vc2) k2 :=
  get_after_remove_ne_slot ctx state next dur1 dur2 kc1 vc1 k1 kc2 vc2 k2
    (fun hEq => hDurNe (congrArg Host.Storage.Slot.durability hEq)) hremove

/-- Removing at `kc1.encode k1` preserves `SDK.Storage.get` at any distinct encoded key `kc2.encode k2`. -/
theorem get_after_remove_diff_encoded_key {κ1 ν1 κ2 ν2 : Type}
    (ctx : Host.Storage.Context ContractId RuntimeVal)
    (state next : Host.Storage.State ContractId RuntimeVal RuntimeVal)
    (dur1 dur2 : Host.Storage.Durability)
    (kc1 : KeyCodec κ1) (vc1 : ValCodec ν1) (k1 : κ1)
    (kc2 : KeyCodec κ2) (vc2 : ValCodec ν2) (k2 : κ2)
    (hKeyNe : kc2.encode k2 ≠ kc1.encode k1)
    (hremove : SDK.Storage.remove ctx state dur1 (toStorageCodec kc1 vc1) k1 = .ok next) :
    SDK.Storage.get ctx next dur2 (toStorageCodec kc2 vc2) k2 =
      SDK.Storage.get ctx state dur2 (toStorageCodec kc2 vc2) k2 :=
  get_after_remove_ne_slot ctx state next dur1 dur2 kc1 vc1 k1 kc2 vc2 k2
    (fun hEq => hKeyNe (congrArg Host.Storage.Slot.key hEq)) hremove

/-- Extending any key's TTL preserves all `SDK.Storage.get` queries across every slot. -/
theorem get_after_extendKeyTtl {κ1 ν1 κ2 ν2 : Type}
    (ctx : Host.Storage.Context ContractId RuntimeVal)
    (state next : Host.Storage.State ContractId RuntimeVal RuntimeVal)
    (time : Host.Storage.LedgerTime)
    (dur1 dur2 : Host.Storage.Durability)
    (kc1 : KeyCodec κ1) (vc1 : ValCodec ν1) (k1 : κ1) (threshold extendTo : UInt32)
    (kc2 : KeyCodec κ2) (vc2 : ValCodec ν2) (k2 : κ2)
    (hext : SDK.Storage.extendKeyTtl ctx state time dur1 (toStorageCodec kc1 vc1) k1 threshold extendTo = .ok next) :
    SDK.Storage.get ctx next dur2 (toStorageCodec kc2 vc2) k2 =
      SDK.Storage.get ctx state dur2 (toStorageCodec kc2 vc2) k2 := by
  have hVal := Host.Storage.extend_contract_data_ttl_preserves_value ctx state next time dur1
    (kc1.encode k1) threshold extendTo hext (ctx.slot dur2 (kc2.encode k2))
  simp only [SDK.Storage.get_spec, toStorageCodec, hVal]

end SdkStorageFrames

/-! ## `LedgerState` Typed Storage Helpers and Frame Lemmas -/

def ofSdkStorageError : SDK.Storage.Error HostError → HostError
  | .host err => HostError.ofStorageError err
  | .conversion err => err

def ledgerHas {κ ν : Type} (ctx : LedgerState.Context) (state : LedgerState.State)
    (durability : Host.Storage.Durability) (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ) :
    Except HostError Bool :=
  (SDK.Storage.has ctx.storage state.store durability (toStorageCodec kc vc) key).mapError
    HostError.ofStorageError

def ledgerGet {κ ν : Type} (ctx : LedgerState.Context) (state : LedgerState.State)
    (durability : Host.Storage.Durability) (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ) :
    Except HostError (Option ν) :=
  (SDK.Storage.get ctx.storage state.store durability (toStorageCodec kc vc) key).mapError
    ofSdkStorageError

def ledgerSet {κ ν : Type} (ctx : LedgerState.Context) (state : LedgerState.State)
    (durability : Host.Storage.Durability) (kc : KeyCodec κ) (vc : ValCodec ν)
    (key : κ) (value : ν) : Except HostError LedgerState.State := do
  let store ← (SDK.Storage.set ctx.storage state.store durability (toStorageCodec kc vc)
    key value).mapError HostError.ofStorageError
  return { state with store }

def ledgerRemove {κ ν : Type} (ctx : LedgerState.Context) (state : LedgerState.State)
    (durability : Host.Storage.Durability) (kc : KeyCodec κ) (vc : ValCodec ν)
    (key : κ) : Except HostError LedgerState.State := do
  let store ← (SDK.Storage.remove ctx.storage state.store durability (toStorageCodec kc vc)
    key).mapError HostError.ofStorageError
  return { state with store }

def ledgerExtendTtl {κ ν : Type} (ctx : LedgerState.Context) (state : LedgerState.State)
    (durability : Host.Storage.Durability) (kc : KeyCodec κ) (vc : ValCodec ν)
    (key : κ) (threshold extendTo : UInt32) : Except HostError LedgerState.State := do
  let store ← (SDK.Storage.extendKeyTtl ctx.storage state.store ctx.time durability
    (toStorageCodec kc vc) key threshold extendTo).mapError HostError.ofStorageError
  return { state with store }

theorem ledgerGet_congr_slot {κ ν : Type} (ctx : LedgerState.Context)
    (s1 s2 : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ)
    (hEq : s1.store (ctx.storage.slot durability (kc.encode key)) =
      s2.store (ctx.storage.slot durability (kc.encode key))) :
    ledgerGet ctx s1 durability kc vc key = ledgerGet ctx s2 durability kc vc key := by
  simp only [ledgerGet, SDK.Storage.get_spec, toStorageCodec, Host.Storage.valueAt, hEq]

theorem ledgerHas_congr_slot {κ ν : Type} (ctx : LedgerState.Context)
    (s1 s2 : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ)
    (hEq : s1.store (ctx.storage.slot durability (kc.encode key)) =
      s2.store (ctx.storage.slot durability (kc.encode key))) :
    ledgerHas ctx s1 durability kc vc key = ledgerHas ctx s2 durability kc vc key := by
  simp only [ledgerHas, SDK.Storage.has_spec, Host.Storage.has_contract_data_spec,
    toStorageCodec, Host.Storage.valueAt, hEq]

theorem ledgerGet_eq_none_of_ledgerHas_false {κ ν : Type} (ctx : LedgerState.Context)
    (state : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ)
    (hFalse : ledgerHas ctx state durability kc vc key = .ok false) :
    ledgerGet ctx state durability kc vc key = .ok none := by
  have hSdk : SDK.Storage.has ctx.storage state.store durability (toStorageCodec kc vc) key = .ok false :=
    mapError_eq_ok hFalse
  simp [ledgerGet, SDK.Storage.get, hSdk, Except.mapError]

theorem ledgerHas_false_of_ledgerGet_none {κ ν : Type} (ctx : LedgerState.Context)
    (state : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ)
    (hNone : ledgerGet ctx state durability kc vc key = .ok none) :
    ledgerHas ctx state durability kc vc key = .ok false := by
  have hSdk : SDK.Storage.get ctx.storage state.store durability (toStorageCodec kc vc) key = .ok none :=
    mapError_eq_ok hNone
  rw [SDK.Storage.get_spec] at hSdk
  cases hEnf : Host.Storage.enforce ctx.storage (ctx.storage.slot durability (kc.encode key)) .readOnly with
  | error e => simp [toStorageCodec, hEnf] at hSdk
  | ok _ =>
    cases hVal : Host.Storage.valueAt state.store (ctx.storage.slot durability (kc.encode key)) with
    | none =>
      simp [ledgerHas, SDK.Storage.has_spec, Host.Storage.has_contract_data_spec,
        toStorageCodec, hEnf, hVal, Except.map, Except.mapError]
    | some raw =>
      simp only [toStorageCodec, hEnf, hVal] at hSdk
      cases hDec : vc.decode raw <;> simp [hDec, Except.map, Except.mapError] at hSdk

theorem ledgerHas_true_of_ledgerGet_some {κ ν : Type} (ctx : LedgerState.Context)
    (state : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ) (val : ν)
    (hSome : ledgerGet ctx state durability kc vc key = .ok (some val)) :
    ledgerHas ctx state durability kc vc key = .ok true := by
  have hSdk : SDK.Storage.get ctx.storage state.store durability (toStorageCodec kc vc) key = .ok (some val) :=
    mapError_eq_ok hSome
  rw [SDK.Storage.get_spec] at hSdk
  cases hEnf : Host.Storage.enforce ctx.storage (ctx.storage.slot durability (kc.encode key)) .readOnly with
  | error e => simp [toStorageCodec, hEnf] at hSdk
  | ok _ =>
    cases hVal : Host.Storage.valueAt state.store (ctx.storage.slot durability (kc.encode key)) with
    | none => simp [toStorageCodec, hEnf, hVal] at hSdk
    | some raw =>
      simp [ledgerHas, SDK.Storage.has_spec, Host.Storage.has_contract_data_spec,
        toStorageCodec, hEnf, hVal, Except.map, Except.mapError]

theorem ledgerSet_preserves_other_slot {κ ν : Type} (ctx : LedgerState.Context)
    (state next : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ) (value : ν)
    (hset : ledgerSet ctx state durability kc vc key value = .ok next)
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hNe : slot ≠ ctx.storage.slot durability (kc.encode key)) :
    next.store slot = state.store slot := by
  obtain ⟨store, hPut, hPure⟩ := successfulBind hset
  cases hPure
  exact (Host.Storage.put_contract_data_effect ctx.storage state.store store durability
    (kc.encode key) (vc.encode value) (mapError_eq_ok hPut)).2.2 slot hNe

theorem ledgerRemove_preserves_other_slot {κ ν : Type} (ctx : LedgerState.Context)
    (state next : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ)
    (hrem : ledgerRemove ctx state durability kc vc key = .ok next)
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hNe : slot ≠ ctx.storage.slot durability (kc.encode key)) :
    next.store slot = state.store slot := by
  obtain ⟨store, hDel, hPure⟩ := successfulBind hrem
  cases hPure
  exact (Host.Storage.del_contract_data_effect ctx.storage state.store store durability
    (kc.encode key) (mapError_eq_ok hDel)).2 slot hNe

theorem ledgerExtendTtl_preserves_other_slot {κ ν : Type} (ctx : LedgerState.Context)
    (state next : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ) (threshold extendTo : UInt32)
    (hext : ledgerExtendTtl ctx state durability kc vc key threshold extendTo = .ok next)
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hNe : slot ≠ ctx.storage.slot durability (kc.encode key)) :
    next.store slot = state.store slot := by
  obtain ⟨store, hTtl, hPure⟩ := successfulBind hext
  cases hPure
  exact Host.Storage.extend_contract_data_ttl_other_slot ctx.storage state.store store ctx.time
    durability (kc.encode key) threshold extendTo (mapError_eq_ok hTtl) slot hNe

theorem ledgerGet_after_ledgerSet_same {κ ν : Type} (ctx : LedgerState.Context)
    (state next : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ) (value : ν)
    (hset : ledgerSet ctx state durability kc vc key value = .ok next) :
    ledgerGet ctx next durability kc vc key = .ok (some value) := by
  obtain ⟨store, hPut, hPure⟩ := successfulBind hset
  cases hPure
  have hGet := get_after_set_same ctx.storage state.store store durability kc vc key value
    (mapError_eq_ok hPut)
  simp [ledgerGet, hGet, Except.mapError]

theorem ledgerGet_after_ledgerSet_ne_slot {κ1 ν1 κ2 ν2 : Type} (ctx : LedgerState.Context)
    (state next : LedgerState.State)
    (dur1 dur2 : Host.Storage.Durability)
    (kc1 : KeyCodec κ1) (vc1 : ValCodec ν1) (k1 : κ1) (v1 : ν1)
    (kc2 : KeyCodec κ2) (vc2 : ValCodec ν2) (k2 : κ2)
    (hSlotNe : ctx.storage.slot dur2 (kc2.encode k2) ≠ ctx.storage.slot dur1 (kc1.encode k1))
    (hset : ledgerSet ctx state dur1 kc1 vc1 k1 v1 = .ok next) :
    ledgerGet ctx next dur2 kc2 vc2 k2 = ledgerGet ctx state dur2 kc2 vc2 k2 :=
  ledgerGet_congr_slot ctx next state dur2 kc2 vc2 k2
    (ledgerSet_preserves_other_slot ctx state next dur1 kc1 vc1 k1 v1 hset _ hSlotNe)

theorem ledgerGet_after_ledgerSet_other {κ ν1 ν2 : Type} (ctx : LedgerState.Context)
    (state next : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc1 : ValCodec ν1) (vc2 : ValCodec ν2)
    (k1 k2 : κ) (v1 : ν1) (hNe : k2 ≠ k1)
    (hset : ledgerSet ctx state durability kc vc1 k1 v1 = .ok next) :
    ledgerGet ctx next durability kc vc2 k2 = ledgerGet ctx state durability kc vc2 k2 :=
  ledgerGet_after_ledgerSet_ne_slot ctx state next durability durability kc vc1 k1 v1 kc vc2 k2
    (fun hEq => hNe (kc.injective (congrArg Host.Storage.Slot.key hEq))) hset

theorem ledgerGet_after_ledgerRemove_same {κ ν : Type} (ctx : LedgerState.Context)
    (state next : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ)
    (hrem : ledgerRemove ctx state durability kc vc key = .ok next) :
    ledgerGet ctx next durability kc vc key = .ok none := by
  obtain ⟨store, hDel, hPure⟩ := successfulBind hrem
  cases hPure
  have hGet := get_after_remove_same ctx.storage state.store store durability kc vc key
    (mapError_eq_ok hDel)
  simp [ledgerGet, hGet, Except.mapError]

theorem ledgerGet_after_ledgerRemove_ne_slot {κ1 ν1 κ2 ν2 : Type} (ctx : LedgerState.Context)
    (state next : LedgerState.State)
    (dur1 dur2 : Host.Storage.Durability)
    (kc1 : KeyCodec κ1) (vc1 : ValCodec ν1) (k1 : κ1)
    (kc2 : KeyCodec κ2) (vc2 : ValCodec ν2) (k2 : κ2)
    (hSlotNe : ctx.storage.slot dur2 (kc2.encode k2) ≠ ctx.storage.slot dur1 (kc1.encode k1))
    (hrem : ledgerRemove ctx state dur1 kc1 vc1 k1 = .ok next) :
    ledgerGet ctx next dur2 kc2 vc2 k2 = ledgerGet ctx state dur2 kc2 vc2 k2 :=
  ledgerGet_congr_slot ctx next state dur2 kc2 vc2 k2
    (ledgerRemove_preserves_other_slot ctx state next dur1 kc1 vc1 k1 hrem _ hSlotNe)

theorem ledgerGet_after_ledgerRemove_other {κ ν1 ν2 : Type} (ctx : LedgerState.Context)
    (state next : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc1 : ValCodec ν1) (vc2 : ValCodec ν2)
    (k1 k2 : κ) (hNe : k2 ≠ k1)
    (hrem : ledgerRemove ctx state durability kc vc1 k1 = .ok next) :
    ledgerGet ctx next durability kc vc2 k2 = ledgerGet ctx state durability kc vc2 k2 :=
  ledgerGet_after_ledgerRemove_ne_slot ctx state next durability durability kc vc1 k1 kc vc2 k2
    (fun hEq => hNe (kc.injective (congrArg Host.Storage.Slot.key hEq))) hrem

theorem ledgerGet_after_ledgerExtendTtl {κ1 ν1 κ2 ν2 : Type} (ctx : LedgerState.Context)
    (state next : LedgerState.State)
    (dur1 dur2 : Host.Storage.Durability)
    (kc1 : KeyCodec κ1) (vc1 : ValCodec ν1) (k1 : κ1) (threshold extendTo : UInt32)
    (kc2 : KeyCodec κ2) (vc2 : ValCodec ν2) (k2 : κ2)
    (hext : ledgerExtendTtl ctx state dur1 kc1 vc1 k1 threshold extendTo = .ok next) :
    ledgerGet ctx next dur2 kc2 vc2 k2 = ledgerGet ctx state dur2 kc2 vc2 k2 := by
  obtain ⟨store, hTtl, hPure⟩ := successfulBind hext
  cases hPure
  have hEq := get_after_extendKeyTtl ctx.storage state.store store ctx.time dur1 dur2
    kc1 vc1 k1 threshold extendTo kc2 vc2 k2 (mapError_eq_ok hTtl)
  simp [ledgerGet, hEq]

theorem ledgerGet_after_authorizeAddress {κ ν : Type} (ctx : LedgerState.Context)
    (state next : LedgerState.State) (addr : StrKey.Address) (args : Auth.Args RuntimeVal)
    (durability : Host.Storage.Durability) (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ)
    (hNonNonce : ∀ nk, kc.encode key ≠ LedgerState.nonceKeyVal nk)
    (hAuth : LedgerState.authorizeAddress ctx state addr args none = .ok next) :
    ledgerGet ctx next durability kc vc key = ledgerGet ctx state durability kc vc key := by
  apply ledgerGet_congr_slot
  exact LedgerState.authorizeAddress_preserves_non_nonce_slots hAuth _ fun nk hEq =>
    hNonNonce nk (congrArg Host.Storage.Slot.key hEq)

theorem ledgerSet_ok_of_enforce {κ ν : Type} (ctx : LedgerState.Context)
    (state : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ) (value : ν)
    (hEnf : Host.Storage.enforce ctx.storage
      (ctx.storage.slot durability (kc.encode key)) .readWrite = .ok ()) :
    ∃ next, ledgerSet ctx state durability kc vc key value = .ok next ∧
      next.signedAuthorization = state.signedAuthorization := by
  cases hPut : SDK.Storage.set ctx.storage state.store durability (toStorageCodec kc vc) key value with
  | error _ =>
    rw [SDK.Storage.set_spec, Host.Storage.put_contract_data_spec] at hPut
    simp [toStorageCodec, hEnf] at hPut
  | ok store =>
    exact ⟨{ state with store },
      by simp [ledgerSet, hPut, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure],
      rfl⟩

theorem ledgerRemove_ok_of_enforce {κ ν : Type} (ctx : LedgerState.Context)
    (state : LedgerState.State) (durability : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ)
    (hEnf : Host.Storage.enforce ctx.storage
      (ctx.storage.slot durability (kc.encode key)) .readWrite = .ok ()) :
    ∃ next, ledgerRemove ctx state durability kc vc key = .ok next ∧
      next.signedAuthorization = state.signedAuthorization := by
  cases hDel : SDK.Storage.remove ctx.storage state.store durability (toStorageCodec kc vc) key with
  | error _ =>
    rw [SDK.Storage.remove_spec, Host.Storage.del_contract_data_spec] at hDel
    simp [toStorageCodec, hEnf, Except.map] at hDel
  | ok store =>
    exact ⟨{ state with store },
      by simp [ledgerRemove, hDel, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure],
      rfl⟩

#assert_module_standard_axioms

end SorobanLean.SDK.StorageCodecs
