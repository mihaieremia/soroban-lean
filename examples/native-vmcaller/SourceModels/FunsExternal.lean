module
public import NativeVmCaller.Code.Types
@[expose] public section

namespace NativeVmCaller.Code

open Aeneas.Std
open soroban_wasmi.func.caller soroban_wasmi.store

def FuelStatus.native : FuelStatus → core.result.Result Unit FuelError
  | .ok => .Ok ()
  | .meteringDisabled => .Err .FuelMeteringDisabled
  | .outOfFuel => .Err .OutOfFuel

def soroban_wasmi.func.caller.Caller.add_fuel {T : Type}
    (caller : Caller T) (amount : U64) :
    Result (core.result.Result Unit FuelError × Caller T × (Caller T → Caller T)) := do
  let (status, next, restore) ← caller.refill caller.state amount
  .ok (status.native, { caller with state := next }, fun current =>
    { current with state := restore current.state })

end NativeVmCaller.Code
