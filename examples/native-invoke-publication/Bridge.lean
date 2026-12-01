import NativeInvokePublication.Code.Funs
import SorobanLean.ProofAudit

namespace NativeInvokePublication

open Aeneas.Std

abbrev Status := core.result.Result Unit U64
abbrev Payload := core.result.Result U64 U64
abbrev Published := Payload × Option U64 × Option U64
abbrev Outcome := core.result.Result Published U64

/-- A `some` payload represents the computed ledger or event vector.
    A `none` represents the explicit empty vector in the failure arm. -/
def model (traced : Bool) (clearTrace finish : Status) (invoked encoded ledger events : Payload) : Outcome :=
  match (if traced then clearTrace else .Ok ()) with
  | .Err error => .Err error
  | .Ok _ =>
    match finish with
    | .Err error => .Err error
    | .Ok _ =>
      match (match invoked with | .Ok _ => encoded | .Err error => .Err error) with
      | .Err error => .Ok (.Err error, none, none)
      | .Ok value =>
        match ledger with
        | .Err error => .Err error
        | .Ok changes =>
          match events with
          | .Err error => .Err error
          | .Ok records => .Ok (.Ok value, some changes, some records)

attribute [local simp] model

section

attribute [local simp] Code.publish core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame

theorem publication_matches (traced : Bool) (clearTrace finish : Status) (invoked encoded ledger events : Payload) :
    Code.publish traced clearTrace finish invoked encoded ledger events =
      .ok (model traced clearTrace finish invoked encoded ledger events) := by
  cases traced <;> cases clearTrace <;> cases finish <;> simp
  all_goals cases invoked <;> cases encoded <;> cases ledger <;> cases events <;> simp

end

theorem returned_host_failure_empty (clearTrace : Status) (failure : U64) (encoded ledger events : Payload) :
    Code.publish false clearTrace (.Ok ()) (.Err failure) encoded ledger events =
      .ok (.Ok (.Err failure, none, none)) ∧
    Code.publish true (.Ok ()) (.Ok ()) (.Err failure) encoded ledger events =
      .ok (.Ok (.Err failure, none, none)) := by
  simp [publication_matches]

theorem return_encoding_failure_empty (clearTrace : Status) (value failure : U64) (ledger events : Payload) :
    Code.publish false clearTrace (.Ok ()) (.Ok value) (.Err failure) ledger events =
      .ok (.Ok (.Err failure, none, none)) := by
  simp [publication_matches]

theorem completed_success_publishes (clearTrace : Status) (value bytes ledger events : U64) :
    Code.publish false clearTrace (.Ok ()) (.Ok value) (.Ok bytes) (.Ok ledger) (.Ok events) =
      .ok (.Ok (.Ok bytes, some ledger, some events)) := by
  simp [publication_matches]

theorem finalization_errors_are_outer (traceError finishError : U64) (invoked encoded ledger events : Payload) :
    Code.publish true (.Err traceError) (.Err finishError) invoked encoded ledger events =
      .ok (.Err traceError) ∧
    Code.publish false (.Err traceError) (.Err finishError) invoked encoded ledger events =
      .ok (.Err finishError) ∧
    Code.publish true (.Ok ()) (.Err finishError) invoked encoded ledger events =
      .ok (.Err finishError) := by
  simp [publication_matches]

theorem publication_errors_are_outer (clearTrace : Status) (value bytes changes ledgerError eventError : U64) :
    Code.publish false clearTrace (.Ok ()) (.Ok value) (.Ok bytes) (.Err ledgerError) (.Err eventError) =
      .ok (.Err ledgerError) ∧
    Code.publish false clearTrace (.Ok ()) (.Ok value) (.Ok bytes) (.Ok changes) (.Err eventError) =
      .ok (.Err eventError) := by
  simp [publication_matches]

section

attribute [local simp] Code.ledger_row Code.require_ttl core.option.Option.is_some
  core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame

/-- Fresh durable write in the extracted ledger-change loop. Key and entry
encoding, hashing, storage lookup and rent calculation supply their results
at the Rust call sites. The row builder determines error order and metadata. -/
theorem fresh_durable_write_matches
    (ttl durability entryType minimum current : U32) (recording : Bool)
    (encodeKey hashKey encodeEntry : Payload)
    (decodeEntry : Status) (rentSize : core.result.Result U32 U64)
    (restored : Option (core.result.Result Bool U64)) :
    Code.ledger_row .ReadWrite (.Ok (some (some (some ttl)))) encodeKey
      (some durability) entryType hashKey (.Ok none) none decodeEntry encodeEntry rentSize
      restored minimum recording current = .ok
      (match encodeKey, hashKey, decodeEntry, encodeEntry, rentSize, restored with
      | .Err failure, _, _, _, _, _ => .Err failure
      | .Ok _, .Err failure, _, _, _, _ => .Err failure
      | .Ok _, .Ok _, .Err failure, _, _, _ => .Err failure
      | .Ok _, .Ok _, .Ok (), .Err failure, _, _ => .Err failure
      | .Ok _, .Ok _, .Ok (), .Ok _, .Err failure, _ => .Err failure
      | .Ok _, .Ok _, .Ok (), .Ok _, .Ok _, some (.Err failure) => .Err failure
      | .Ok key, .Ok digest, .Ok (), .Ok entry, .Ok size, restored =>
        .Ok (some ⟨false, key, 0#u32, some entry, size, some
          ⟨digest, entryType, durability, 0#u32,
            match restored with
            | some (.Ok true) => if ttl < minimum then minimum else ttl
            | _ => ttl⟩⟩)) := by
  have zeroMax : Code.larger ttl 0#u32 = .ok ttl := by
    simp [Code.larger, UScalar.lt_equiv]
  cases encodeKey <;> simp
  cases hashKey <;> simp [zeroMax]
  cases decodeEntry <;> simp
  rename_i accepted
  cases accepted
  cases encodeEntry <;> simp
  cases rentSize <;> simp
  cases restored with
  | none => simp
  | some result =>
    cases result with
    | Err failure => simp
    | Ok yes =>
      cases yes <;> simp
      unfold Code.larger
      split <;> simp_all

end

end NativeInvokePublication

#audit_soroban_theorem NativeInvokePublication.publication_matches
#audit_soroban_theorem NativeInvokePublication.returned_host_failure_empty
#audit_soroban_theorem NativeInvokePublication.return_encoding_failure_empty
#audit_soroban_theorem NativeInvokePublication.completed_success_publishes
#audit_soroban_theorem NativeInvokePublication.finalization_errors_are_outer
#audit_soroban_theorem NativeInvokePublication.publication_errors_are_outer
#audit_soroban_theorem NativeInvokePublication.fresh_durable_write_matches
