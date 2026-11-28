import NativeDispatchX2.InvocationEntry

namespace NativeDispatchX2.InvocationArguments

open Aeneas.Std
open NativeBudget.Bridge (costType meter ofMeterResult schedule toWord)
open NativeBudget.Code.stellar_xdr.generated.contract_cost_type (ContractCostType)
open NativeBudget.RefCellEffects (Cell)
open SorobanLean Host Budget

abbrev NativeStatus := core.result.Result Unit NativeBudget.Code.host.error.HostError
abbrev Charge := ContractCostType × U64

/-- Protocol 30's declared sizes for the `Vec<Value>` header and its elements.
The argument count is already the `u64` input of `charge_bulk_init_cpy`. -/
def argumentCharges (count : U64) : List Charge :=
  let bytes : U64 := ⟨BitVec.ofNat 64 (min (2^64 - 1) (count.val * 16))⟩
  [(.MemCpy, 24#u64), (.MemAlloc, bytes), (.MemCpy, bytes)]

def runCharges (cell : Cell) : List Charge → NativeStatus × Cell
  | [] => (.Ok (), cell)
  | (kind, bytes) :: tail =>
    let receipt := NativeBudget.RefCellEffects.run cell kind 1#u64 (some bytes)
    match receipt.result with
    | .Err cause => (.Err cause, receipt.cell)
    | .Ok () => runCharges receipt.cell tail

def modelCharges (costs : Schedule) (initial : Meter) : List Charge → Except MeterError Unit × Meter
  | [] => (.ok (), initial)
  | (kind, bytes) :: tail =>
    let (status, next) := bulkCharge costs initial (costType kind) 1 (some (toWord bytes))
    match status with
    | .error cause => (.error cause, next)
    | .ok () => modelCharges costs next tail

/-- A sequence of budget charges stops at its first rejection, preserving all
writes from earlier charges and from the failing charge before dropping its guard. -/
theorem run_charges_matches (charges : List Charge) (cell : Cell) (idle : cell.borrowCount = 0) :
    let observed := runCharges cell charges
    let expected := modelCharges (schedule cell.contents) (meter cell.contents) charges
    observed.1 = ofMeterResult expected.1 ∧ meter observed.2.contents = expected.2 ∧
      schedule observed.2.contents = schedule cell.contents ∧ observed.2.borrowCount = 0 := by
  induction charges generalizing cell with
  | nil => exact ⟨rfl, rfl, rfl, idle⟩
  | cons head tail ih =>
    obtain ⟨kind, bytes⟩ := head
    let receipt := NativeBudget.RefCellEffects.run cell kind 1#u64 (some bytes)
    obtain ⟨status, updated, costs, released⟩ := InvocationEntry.single_charge_matches cell kind (some bytes) idle
    rcases modeled : bulkCharge (schedule cell.contents) (meter cell.contents) (costType kind) 1
      (some (toWord bytes)) with ⟨decision, next⟩
    change receipt.result = ofMeterResult (bulkCharge (schedule cell.contents) (meter cell.contents)
      (costType kind) 1 (some (toWord bytes))).1 at status
    change meter receipt.cell.contents = (bulkCharge (schedule cell.contents) (meter cell.contents)
      (costType kind) 1 (some (toWord bytes))).2 at updated
    rw [modeled] at status updated
    cases decision with
    | error cause =>
      have failed : ∃ error, (NativeBudget.RefCellEffects.run cell kind 1#u64 (some bytes)).result = .Err error ∧
          ofMeterResult (.error cause) = .Err error := by
        cases cause <;> exact ⟨_, status, rfl⟩
      obtain ⟨_, failed, mapped⟩ := failed
      simp only [runCharges, modelCharges, modeled, failed, mapped]
      exact ⟨True.intro, updated, costs, released⟩
    | ok accepted =>
      cases accepted
      have ready : (NativeBudget.RefCellEffects.run cell kind 1#u64 (some bytes)).result = .Ok () := status
      have continued := ih receipt.cell released
      dsimp only at continued
      rw [updated, costs] at continued
      simp only [runCharges, modelCharges, modeled, ready]
      simpa only [costs] using continued

theorem argument_vector_charges_match (count : U64) (cell : Cell) (idle : cell.borrowCount = 0) :
    let observed := runCharges cell (argumentCharges count)
    let expected := modelCharges (schedule cell.contents) (meter cell.contents) (argumentCharges count)
    observed.1 = ofMeterResult expected.1 ∧ meter observed.2.contents = expected.2 ∧
      schedule observed.2.contents = schedule cell.contents ∧ observed.2.borrowCount = 0 :=
  run_charges_matches (argumentCharges count) cell idle

theorem empty_argument_vector_charges :
    argumentCharges 0#u64 = [(.MemCpy, 24#u64), (.MemAlloc, 0#u64), (.MemCpy, 0#u64)] := rfl

end NativeDispatchX2.InvocationArguments

#audit_soroban_theorem NativeDispatchX2.InvocationArguments.run_charges_matches
#audit_soroban_theorem NativeDispatchX2.InvocationArguments.argument_vector_charges_match
#audit_soroban_theorem NativeDispatchX2.InvocationArguments.empty_argument_vector_charges
