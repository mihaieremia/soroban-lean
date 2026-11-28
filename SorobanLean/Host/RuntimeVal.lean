import Std

namespace SorobanLean.Host

inductive IntSign where
  | unsigned
  | signed
  deriving DecidableEq, Repr

local instance : Repr ByteArray where
  reprPrec bytes prec := reprPrec bytes.data prec

structure ScError where
  kind : UInt32
  code : UInt32
  deriving DecidableEq, Repr

/-- Decoded guest values that can cross invocation boundaries. -/
inductive RuntimeVal where
  | void
  | bool (value : Bool)
  | error (value : ScError)
  | u32 (bits : BitVec 32)
  | i32 (bits : BitVec 32)
  | u64 (bits : BitVec 64)
  | i64 (bits : BitVec 64)
  | int128 (sign : IntSign) (bits : BitVec 128)
  | int256 (sign : IntSign) (bits : BitVec 256)
  | timepoint (bits : BitVec 64)
  | duration (bits : BitVec 64)
  | bytes (value : ByteArray)
  | string (value : ByteArray)
  | symbol (bytes : ByteArray)
  | vector (items : List RuntimeVal)
  | map (entries : List (RuntimeVal × RuntimeVal))
  | address (account : BitVec 256)
  | contractAddress (contractId : BitVec 256)
  | muxedAccount (key : BitVec 256) (id : BitVec 64)
  | muxedContract (hash : BitVec 256) (id : BitVec 64)
  | executableTag (bytes : ByteArray)
  deriving Repr

namespace RuntimeVal

mutual
  private def decEqValue (a b : RuntimeVal) : Decidable (a = b) := by
    cases a <;> cases b
    all_goals try exact isTrue rfl
    all_goals first
      | (apply isFalse; simp; done)
      | skip
    case vector.vector a b =>
      letI := decEqValues a b
      exact decidable_of_iff (a = b) (by simp)
    case map.map a b =>
      letI := decEqEntries a b
      exact decidable_of_iff (a = b) (by simp)
    case int128.int128 sa a sb b =>
      exact decidable_of_iff (sa = sb ∧ a = b) (by simp)
    case int256.int256 sa a sb b =>
      exact decidable_of_iff (sa = sb ∧ a = b) (by simp)
    case muxedAccount.muxedAccount a i b j =>
      exact decidable_of_iff (a = b ∧ i = j) (by simp)
    case muxedContract.muxedContract a i b j =>
      exact decidable_of_iff (a = b ∧ i = j) (by simp)
    all_goals
      rename_i a b
      exact decidable_of_iff (a = b) (by simp)
  termination_by sizeOf a
  decreasing_by all_goals (simp_wf <;> omega)

  private def decEqValues (a b : List RuntimeVal) : Decidable (a = b) :=
    match a, b with
    | [], [] => isTrue rfl
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
      letI := decEqValue x y
      letI := decEqValues xs ys
      decidable_of_iff (x = y ∧ xs = ys) (by simp)
  termination_by sizeOf a
  decreasing_by all_goals (simp_wf <;> omega)
  private def decEqEntries (a b : List (RuntimeVal × RuntimeVal)) : Decidable (a = b) :=
    match a, b with
    | [], [] => isTrue rfl
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
      letI := decEqValue x.1 y.1
      letI := decEqValue x.2 y.2
      letI := decEqEntries xs ys
      decidable_of_iff ((x.1 = y.1 ∧ x.2 = y.2) ∧ xs = ys) (by simp [Prod.ext_iff])
  termination_by sizeOf a
  decreasing_by all_goals (cases x <;> simp_wf <;> omega)
end

instance : DecidableEq RuntimeVal := decEqValue

end RuntimeVal

end SorobanLean.Host
