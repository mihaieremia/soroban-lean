import FeeSplitAeneas
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result

/-- Standalone requirement. This module does not import the proof. -/
def FeeSplitProof.split_exact_fee : Prop :=
  ∀ (env : soroban_sdk_aeneas_shim.Env) (amount requested_fee : Std.U32),
    fee_split_aeneas.FeeSplitContract.split env amount requested_fee
      ⦃ net charged => net.val + charged.val = amount.val ∧
          charged.val = min amount.val requested_fee.val ∧
          charged.val ≤ requested_fee.val ⦄

/- Recognize only the unconditional exact-fee shape. Compare the elaborated
   expression against the full template, including both result constraints.
   Any other proposition needs separate review, even if it is provable. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let subject := `FeeSplitProof.split_exact_fee
  let some (.defnInfo decl) := env.constants.map₂.find? subject
    | throwError "expected a local fee proposition"
  let expected ← liftTermElabM do
    let shape ← `(∀ (env : soroban_sdk_aeneas_shim.Env) (amount requested_fee : Aeneas.Std.U32),
      fee_split_aeneas.FeeSplitContract.split env amount requested_fee
        ⦃ net charged => net.val + charged.val = amount.val ∧
          charged.val = min amount.val requested_fee.val ∧ charged.val ≤ requested_fee.val ⦄)
    Term.elabTermAndSynthesize shape (some (mkSort .zero))
  unless decl.type == mkSort .zero && decl.value == expected do
    throwError "unsupported exact fee signature, review required"
  let (_, deps) := (SorobanAudit.collect env subject).run {}
  SorobanAudit.checkDecls "independent signature" #[subject]
  let payload := Json.mkObj [
    ("name", toJson subject.toString), ("shape", toJson "exact_fee_v1"),
    ("computation", toJson "fee_split_aeneas.FeeSplitContract.split"),
    ("inputs", toJson ["env", "amount", "requested_fee"]),
    ("success", toJson "required"), ("failure", toJson "excluded"),
    ("observations", toJson ["net", "charged"]), ("state", Json.arr #[]),
    ("premises", Json.arr #[]), ("witness", toJson "unconditional"),
    ("axioms", toJson (deps.axioms.map (·.toString)))]
  logInfo m!"SRBL_SIGNATURE_AUDIT {payload.compress}"
