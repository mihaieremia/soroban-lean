import Lean
import SorobanLean.Wasm.Binary
import SorobanLean.Wasm.SorobanMeta
import SorobanLean.Wasm.Validate
import SorobanLean.Host.GuestU64

open Lean SorobanLean.Wasm

private def printError (kind : String) (detail : String := "") : IO Unit :=
  IO.println <| (Json.mkObj [
    ("status", toJson "error"), ("kind", toJson kind), ("detail", toJson detail)]).compress

def main : List String → IO UInt32
  | path :: name :: values => do
    let mut args : Array (BitVec 64) := #[]
    for arg in values do
      let some n := arg.toNat? | do
        printError "invalidU64" arg
        return 2
      if n ≥ 2^64 then
        printError "invalidU64" arg
        return 2
      args := args.push (BitVec.ofNat 64 n)
    let bytes ← IO.FS.readBinFile path
    match Binary.decode bytes with
    | .error error =>
      printError "decode" (reprStr error)
      return 2
    | .ok decoded =>
      if let .error error := Validate.validate decoded then
        printError "validate" (reprStr error)
        return 2
      if let .error error := SorobanMeta.check decoded then
        printError "metadata" (reprStr error)
        return 2
      match SorobanLean.Host.GuestU64.runExport decoded name args with
      | .error .unreachable => printError "unreachable"
      | .error error => printError "execution" (reprStr error)
      | .ok result =>
        IO.println <| (Json.mkObj [
          ("status", toJson "ok"), ("value", toJson (toString result.toNat))]).compress
      return 0
  | _ => do
    IO.eprintln "usage: soroban-vm <wasm> <export> [<u64>...]"
    return 2
