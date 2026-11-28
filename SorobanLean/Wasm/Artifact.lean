import SorobanLean.Wasm.Contract

namespace SorobanLean.Wasm.Artifact

/-- A property of the exact module obtained by decoding, validating, and
    checking the Soroban interface version of these bytes. -/
def Satisfies (bytes : ByteArray) (ledgerProtocol : UInt32) (property : Module → Prop) : Prop :=
  ∃ loaded : Contract.Loaded bytes ledgerProtocol, property loaded.core

def check (bytes : ByteArray) (ledgerProtocol : UInt32) (test : Module → Bool) : Bool :=
  match Binary.decode bytes with
  | .ok core =>
    (Validate.validate core).isOk && (SorobanMeta.check core ledgerProtocol).isOk && test core
  | .error _ => false

theorem satisfies_of_check {bytes : ByteArray} {ledgerProtocol : UInt32}
    {test : Module → Bool} {property : Module → Prop}
    (sound : ∀ core, test core = true → property core)
    (checked : check bytes ledgerProtocol test = true) :
    Satisfies bytes ledgerProtocol property := by
  cases decoded : Binary.decode bytes with
  | error error => simp [check, decoded] at checked
  | ok core =>
    cases validated : Validate.validate core with
    | error error => simp [check, decoded, validated, Except.isOk, Except.toBool] at checked
    | ok result =>
      cases result
      cases compatible : SorobanMeta.check core ledgerProtocol with
      | error error =>
        simp [check, decoded, validated, compatible, Except.isOk, Except.toBool] at checked
      | ok version =>
        have tested : test core = true := by
          simpa [check, decoded, validated, compatible, Except.isOk, Except.toBool] using checked
        exact ⟨⟨core, version, decoded, validated, compatible⟩, sound core tested⟩

end SorobanLean.Wasm.Artifact
