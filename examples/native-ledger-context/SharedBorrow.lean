import NativeLedgerContext.Bridge
import NativeLedgerContext.SharedBorrowMir

namespace NativeLedgerContext.SharedBorrow

open Aeneas Aeneas.Std
open NativeLedgerContext.Code
open NativeLedgerContext.SharedBorrowMir

abbrev Counter := BitVec pointerWidth
abbrev HostError := Code.host.error.HostError

structure Cell where
  ledger : Option LedgerSnapshot
  counter : Counter

def increment (counter : Counter) : Counter := counter + BitVec.ofInt _ acquireStep

def canBorrow (counter : Counter) : Prop := readingThreshold < (increment counter).toInt

instance (counter : Counter) : Decidable (canBorrow counter) :=
  inferInstanceAs (Decidable (readingThreshold < (increment counter).toInt))

def held (cell : Cell) : Cell := { cell with counter := increment cell.counter }

def release (cell : Cell) : Cell := { cell with counter := cell.counter - BitVec.ofInt _ releaseStep }

private theorem increment_exact (counter : Counter) (below : counter.toInt < 2^63 - 1) :
    (increment counter).toInt = counter.toInt + 1 := by
  change (counter + 1).toInt = counter.toInt + 1
  rw [BitVec.toInt_add, show (1 : Counter).toInt = 1 from rfl]
  change (counter.toInt + 1).bmod (2^64) = counter.toInt + 1
  have lower : -(2^63 : Int) ≤ counter.toInt := BitVec.le_toInt counter
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem canBorrow_iff (counter : Counter) :
    canBorrow counter ↔ 0 ≤ counter.toInt ∧ counter.toInt < 2^63 - 1 := by
  change 0 < (increment counter).toInt ↔ 0 ≤ counter.toInt ∧ counter.toInt < 2^63 - 1
  have upper : counter.toInt ≤ (2^63 : Int) - 1 := BitVec.toInt_le
  by_cases edge : counter.toInt = 2^63 - 1
  · have eq : counter = (0x7fffffffffffffff : Counter) :=
      BitVec.toInt_inj.mp (edge.trans (by decide))
    subst counter
    decide
  · rw [increment_exact counter (by omega)]
    omega

theorem held_count (cell : Cell) (allowed : canBorrow cell.counter) :
    (held cell).counter.toInt = cell.counter.toInt + 1 :=
  increment_exact cell.counter ((canBorrow_iff _).mp allowed).2

theorem release_held (cell : Cell) : release (held cell) = cell := by
  cases cell with
  | mk ledger counter =>
    change Cell.mk ledger (counter + 1 - 1) = Cell.mk ledger counter
    rw [BitVec.add_sub_cancel]

structure Receipt (T : Type) where
  beforeRelease : Option Cell
  result : core.result.Result T HostError
  after : Cell

/-- Interpret a normal return of `with_ledger_info` on a live cell. The
    callback and diagnostic boundary leave this cell's payload and count intact. -/
def readWith {T : Type} (cell : Cell) (callback : LedgerSnapshot → core.result.Result T HostError) :
    Receipt T :=
  if canBorrow cell.counter then
    let guardCell := held cell
    let result := match guardCell.ledger with
      | some ledger => callback ledger
      | none => .Err ledgerError
    ⟨some guardCell, result, release guardCell⟩
  else ⟨none, .Err ledgerError, cell⟩

theorem readWith_preserves_cell {T : Type} (cell : Cell)
    (callback : LedgerSnapshot → core.result.Result T HostError) :
    (readWith cell callback).after = cell := by
  by_cases allowed : canBorrow cell.counter <;> simp [readWith, allowed, release_held]

def readVersion (cell : Cell) : Receipt U32 :=
  readWith cell (fun ledger => .Ok ledger.protocolVersion)

theorem version_available (cell : Cell) (ledger : LedgerSnapshot)
    (allowed : 0 ≤ cell.counter.toInt ∧ cell.counter.toInt < 2^63 - 1)
    (present : cell.ledger = some ledger) :
    readVersion cell = ⟨some (held cell), .Ok ledger.protocolVersion, cell⟩ := by
  simp only [readVersion, readWith, ite_eq_left ((canBorrow_iff _).mpr allowed), release_held]
  simp [held, present]

theorem version_exclusively_contended (cell : Cell) (writing : cell.counter.toInt < 0) :
    readVersion cell = ⟨none, .Err ledgerError, cell⟩ := by
  have blocked : ¬ canBorrow cell.counter := fun allowed =>
    (Int.not_le_of_gt writing) ((canBorrow_iff _).mp allowed).1
  simp [readVersion, readWith, blocked]

theorem version_reader_limit (cell : Cell) (maximum : cell.counter.toInt = 2^63 - 1) :
    readVersion cell = ⟨none, .Err ledgerError, cell⟩ := by
  have blocked : ¬ canBorrow cell.counter := fun allowed => by
    have below := ((canBorrow_iff _).mp allowed).2
    omega
  simp [readVersion, readWith, blocked]

theorem version_missing_ledger (cell : Cell) (allowed : canBorrow cell.counter)
    (missing : cell.ledger = none) :
    readVersion cell = ⟨some (held cell), .Err ledgerError, cell⟩ := by
  simp only [readVersion, readWith, ite_eq_left allowed, release_held]
  simp [held, missing]

/-- Use the concrete availability bit and payload in the extracted host projection. -/
def projectHost (cell : Cell) (host : Code.host.Host) : Code.host.Host :=
  { host with ledger := cell.ledger, borrowBlocked := decide (¬ canBorrow cell.counter) }

theorem readWith_matches_native {F T : Type} (cell : Cell) (host : Code.host.Host)
    (callback : core.ops.function.FnOnce F ledger_info.LedgerInfo (core.result.Result T HostError))
    (f : F) (run : LedgerSnapshot → core.result.Result T HostError)
    (returns : ∀ snapshot, callback.call_once f snapshot.toNative = .ok (run snapshot)) :
    Code.host.Host.with_ledger_info callback (projectHost cell host) f = .ok (readWith cell run).result := by
  rw [NativeLedgerContext.Bridge.with_ledger_info_spec]
  change (match (if decide (¬ canBorrow cell.counter) then none else cell.ledger) with
    | some snapshot => callback.call_once f snapshot.toNative
    | none => .ok (.Err ledgerError)) = _
  by_cases allowed : canBorrow cell.counter
  · cases payload : cell.ledger <;> simp [allowed, payload, readWith, held, returns]
  · simp [allowed, readWith]

theorem version_matches_native (cell : Cell) (host : Code.host.Host) :
    Code.host.Host.get_ledger_protocol_version (projectHost cell host) = .ok (readVersion cell).result := by
  unfold Code.host.Host.get_ledger_protocol_version readVersion
  apply readWith_matches_native
  intro snapshot
  rfl

theorem version_import_matches_native (cell : Cell) (host : Code.host.Host) :
    Code.native_ledger_version_entry (projectHost cell host) =
      .ok (match (readVersion cell).result with
        | .Ok version => .Ok ⟨SorobanLean.Host.Value.fromU32 version.bv⟩
        | .Err error => .Err error) := by
  unfold Code.native_ledger_version_entry Code.host.Host.native_get_ledger_version
  rw [version_matches_native, bind_ok]
  cases (readVersion cell).result <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.IntoFrom.into, NativeLedgerContext.Bridge.encode_u32, bind_ok]

end NativeLedgerContext.SharedBorrow
