import SorobanLean.SDK.SupplyLedger
import SorobanLean.SDK.StructCodec

namespace SupplyLedgerTest

open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.StorageCodecs SorobanLean.SDK.TypedStorage SorobanLean.SDK.SupplyLedger

abbrev I128 := BitVec 128
abbrev Position := I128 × UInt32 × Unit

def codec : ValCodec Position := (StructFields.field "balance" ValCodec.i128Bits
  (.field "epoch" ValCodec.u32 .empty)).codec (by decide)

def schema : Schema UInt32 Position := ⟨ValCodec.u32, codec, fun p => p.1.toInt⟩

def ctx : Context :=
  { storage := ⟨7, fun _ => some .readWrite, 105, 110⟩
    ttlContext := ⟨(), fun _ => none, 105, 110⟩
    source := 4
    time := ⟨100, 200⟩ }

def layout : Layout UInt32 I128 :=
  ⟨ctx, .persistent, ValCodec.u32.toKeyCodec, 1, 2, by decide, ValCodec.i128Bits,
    BitVec.toInt, BitVec.ofInt 128⟩

def initial : State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 4 ⟨7, "apply", []⟩ []
    contractTtl := fun _ => none
    events := #[] }

def empty : Book schema := ⟨[], by simp [OrderedMap.Valid]⟩

def seed (s : State) :=
  (totalCell layout).written ((bookCell schema layout).written s empty) 0

theorem initialized (s : State) : Conserved schema layout (seed s) := by
  have a : ((bookCell schema layout).set empty).run s =
      (.ok (), (bookCell schema layout).written s empty) :=
    (bookCell schema layout).set_exact.mpr ⟨rfl, rfl, rfl⟩
  have b : ((totalCell layout).set 0).run ((bookCell schema layout).written s empty) =
      (.ok (), seed s) := (totalCell layout).set_exact.mpr ⟨rfl, rfl, rfl⟩
  have ran : (writeBoth schema layout empty 0).run s = (.ok (), seed s) := by
    rw [writeBoth, Cell.bind_run, a]
    exact b
  have ok : runTx (writeBoth schema layout empty 0) s = (.ok (), seed s) := by
    rw [runTx, ran]
  exact ⟨empty, 0, (writeback schema layout ok).1, rfl⟩

abbrev Change := Edit UInt32 Position

theorem all_ledgers (s : State) (requests : List (List Change)) :
    Conserved schema layout (requests.foldl (attempt schema layout) (seed s)) :=
  (history schema layout (initialized s) requests).1

def install (k : UInt32) (n : Int) (epoch : UInt32) : Change :=
  ⟨k, fun _ => some (some (BitVec.ofInt 128 n, epoch, ()))⟩

def increment (k : UInt32) (n : Int) : Change :=
  ⟨k, fun before => before.map fun p => some (BitVec.ofInt 128 (p.1.toInt + n), p.2)⟩

def erase (k : UInt32) : Change := ⟨k, fun _ => some none⟩

def balance (s : State) (k : UInt32) : Option (Int × UInt32) := do
  let some rows ← ((bookCell schema layout).read s).toOption | none
  let p ← rows.val.lookup k
  return (p.1.toInt, p.2.1)

def supply (s : State) : Option Int := do
  let some n ← ((totalCell layout).read s).toOption | none
  return n.toInt

def mixed : List (List Change) :=
  [ [install 7 11 1, install 8 20 2],
    [increment 7 2, increment 7 3, increment 8 (-5)],
    [erase 8, install 7 29 3],
    [increment 7 1, increment 99 5],
    [erase 42],
    [install 9 (2^127 - 1) 3] ]

def observed : Bool :=
  let s := seed initial
  let t := mixed.foldl (attempt schema layout) s
  let log := receipts schema layout s mixed
  balance t 7 == some (29, 3) && (balance t 8).isNone && (balance t 9).isNone &&
    supply t == some 29 &&
    match log with
    | [.committed 31, .committed 0, .committed (-2), .rejected, .committed 0, .overflow] => true
    | _ => false

#guard observed

-- The first write is permitted and the second is denied. A failed
-- transaction must not publish the staged record.
def limited : Layout UInt32 I128 := {layout with
  ctx := {ctx with storage := {ctx.storage with footprint := fun slot =>
    match slot.key with
    | .u32 n => if n.toNat = 1 then some .readWrite else some .readOnly
    | _ => none}}}

def denied : Bool :=
  let s := seed initial
  match execute schema limited s [install 7 45 4] with
  | (.failed _, t) => (balance t 7).isNone && supply t == some 0
  | _ => false

#guard denied

theorem denied_second_write (s : State) (rows : Book schema) (n : I128) :
    let a := (bookCell schema limited).written s rows
    ∃ t, ((bookCell schema limited).set rows).run s = (.ok (), a) ∧
      runTx (writeBoth schema limited rows n) s = (.error (.ofStorageError .exceededLimit), t) ∧
      t.store = s.store ∧ t.contractTtl = s.contractTtl := by
  intro a
  have ok : ((bookCell schema limited).set rows).run s = (.ok (), a) :=
    (bookCell schema limited).set_exact.mpr ⟨rfl, rfl, rfl⟩
  have fail : ((totalCell limited).set n).run a = (.error (.ofStorageError .exceededLimit), a) :=
    (totalCell limited).set_failure.mpr ⟨by rw [Cell.put_spec]; rfl, rfl⟩
  have bad : (writeBoth schema limited rows n).run s = (.error (.ofStorageError .exceededLimit), a) := by
    rw [writeBoth, Cell.bind_run, ok]
    exact fail
  refine ⟨rollbackChild s a, ok, ?_, rfl, rfl⟩
  rw [runTx, bad]

end SupplyLedgerTest
#assert_module_standard_axioms
