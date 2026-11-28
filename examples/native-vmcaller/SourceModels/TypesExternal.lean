module
public import Aeneas
@[expose] public section

namespace NativeVmCaller.Code

open Aeneas.Std

inductive FuelStatus where
  | ok
  | meteringDisabled
  | outOfFuel

/-- Project the caller's observed state and the external add-fuel operation.
The third output closes the caller's longer-lived store borrow. -/
structure soroban_wasmi.func.caller.Caller (T : Type) where
  state : T
  refill : T → U64 → Result (FuelStatus × T × (T → T))

end NativeVmCaller.Code
