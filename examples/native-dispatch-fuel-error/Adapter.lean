import NativeDispatchFuelError.Pinned
import SorobanLean.Host.GuestError
import SorobanLean.ProofAudit

namespace NativeDispatchFuelError

open SorobanLean.Host
open SorobanLean.Wasm (Trap)

inductive FuelError where
  | fuelMeteringDisabled
  | outOfFuel

def storeError : FuelError → ScError
  | .fuelMeteringDisabled => Pinned.disabled
  | .outOfFuel => Pinned.exhausted

/-- Observe the error word and whether diagnostic information is present. -/
structure HostError where
  word : Value.Word
  info : Option Unit

def toHostError (error : FuelError) : HostError :=
  let sc := storeError error
  ⟨Value.packFields sc.code.toBitVec (sc.kind.toBitVec.setWidth 24) Pinned.errorTag, none⟩

/-- Normal-path observation of Wasmi's boxed host-error trap reason. -/
structure HostTrap where
  payload : HostError

def boxHostError (error : HostError) : HostTrap := ⟨error⟩

def observe (trap : HostTrap) : Trap :=
  .hostError (UInt32.ofNat (Value.minor trap.payload.word).toNat)
    (UInt32.ofBitVec (Value.major trap.payload.word))

def dispatchTrap (error : FuelError) : Trap := observe (boxHostError (toHostError error))

/-- The type and code projection used by the metering receipts. -/
def receiptCode (error : FuelError) : Nat :=
  let word := (toHostError error).word
  (Value.minor word).toNat * 2^32 + (Value.major word).toNat

theorem boxed_preserves_host_error (error : HostError) : (boxHostError error).payload = error := rfl

theorem fuel_metering_disabled :
    (toHostError .fuelMeteringDisabled).word = GuestError.word ⟨1, 6⟩ ∧
    (toHostError .fuelMeteringDisabled).info = none ∧
    receiptCode .fuelMeteringDisabled = 2^32 + 6 ∧
    dispatchTrap .fuelMeteringDisabled = .hostError 1 6 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem out_of_fuel :
    (toHostError .outOfFuel).word = GuestError.word ⟨7, 5⟩ ∧
    (toHostError .outOfFuel).info = none ∧
    receiptCode .outOfFuel = 7 * 2^32 + 5 ∧
    dispatchTrap .outOfFuel = .hostError 7 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem fuel_error_trap_payload (error : FuelError) :
    (boxHostError (toHostError error)).payload.word = GuestError.word (storeError error) ∧
    (boxHostError (toHostError error)).payload.info = none := by
  cases error <;> exact ⟨rfl, rfl⟩

end NativeDispatchFuelError

#audit_soroban_theorem NativeDispatchFuelError.boxed_preserves_host_error
#audit_soroban_theorem NativeDispatchFuelError.fuel_metering_disabled
#audit_soroban_theorem NativeDispatchFuelError.out_of_fuel
#audit_soroban_theorem NativeDispatchFuelError.fuel_error_trap_payload
