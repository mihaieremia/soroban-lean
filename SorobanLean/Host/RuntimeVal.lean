import Std

namespace SorobanLean.Host

inductive IntSign where
  | unsigned
  | signed
  deriving DecidableEq, Repr

local instance : Repr ByteArray where
  reprPrec bytes prec := reprPrec bytes.data prec

/-- Decoded guest values that can cross invocation boundaries. -/
inductive RuntimeVal where
  | void
  | bool (value : Bool)
  | u32 (bits : BitVec 32)
  | u64 (bits : BitVec 64)
  | i64 (bits : BitVec 64)
  | int128 (sign : IntSign) (bits : BitVec 128)
  | int256 (sign : IntSign) (bits : BitVec 256)
  | timepoint (bits : BitVec 64)
  | duration (bits : BitVec 64)
  | bytes (value : ByteArray)
  | string (value : ByteArray)
  | address (account : BitVec 256)
  | contractAddress (contractId : BitVec 256)
  deriving DecidableEq, Repr

end SorobanLean.Host
