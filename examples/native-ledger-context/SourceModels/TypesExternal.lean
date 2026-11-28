module
public import Aeneas
@[expose] public section

open Aeneas Aeneas.Std

/-- A shared reference retains the value read by the getter. -/
@[rust_type "core::cell::Ref"]
abbrev core.cell.Ref (T : Type) := T

/-- The guest-facing error projection retains the two XDR discriminants. -/
@[rust_type "soroban_env_common::error::Error"]
abbrev soroban_env_common.error.Error := I32 × I32

namespace NativeLedgerContext.Code

def host.error.DebugInfo := Unit

structure LedgerSnapshot where
  protocolVersion : U32
  sequence : U32
  timestamp : U64
  networkId : Std.Array U8 32#usize
  baseReserve : U32
  minTempEntryTtl : U32
  minPersistentEntryTtl : U32
  maxEntryTtl : U32

/-- The getter sees the ledger and whether an existing mutable borrow blocks it. -/
structure host.Host where
  ledger : Option LedgerSnapshot
  borrowBlocked : Bool

end NativeLedgerContext.Code
