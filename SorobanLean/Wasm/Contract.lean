import SorobanLean.Wasm.Binary
import SorobanLean.Wasm.SorobanMeta
import SorobanLean.Wasm.Validate

namespace SorobanLean.Wasm.Contract

inductive Error where
  | binary (error : Binary.Error)
  | validation (error : Validate.Error)
  | metadata (error : SorobanMeta.Error)
  deriving Repr

/-- A reusable witness tying the decoded and validated contract to the input bytes. -/
structure Loaded (bytes : ByteArray) (ledgerProtocol : UInt32) where
  core : Module
  interfaceVersion : SorobanMeta.InterfaceVersion
  decoded : Binary.decode bytes = .ok core
  validated : Validate.validate core = .ok ()
  compatible : SorobanMeta.check core ledgerProtocol = .ok interfaceVersion

def load (bytes : ByteArray) (ledgerProtocol : UInt32 := SorobanMeta.supportedLedgerProtocol) :
    Except Error (Loaded bytes ledgerProtocol) :=
  match decoded : Binary.decode bytes with
  | .error error => .error (.binary error)
  | .ok core =>
    match validated : Validate.validate core with
    | .error error => .error (.validation error)
    | .ok () =>
      match compatible : SorobanMeta.check core ledgerProtocol with
      | .error error => .error (.metadata error)
      | .ok interfaceVersion => .ok { core, interfaceVersion, decoded, validated, compatible }

theorem load_eq {bytes : ByteArray} {protocol : UInt32} (loaded : Loaded bytes protocol) :
    load bytes protocol = .ok loaded := by
  rcases loaded with ⟨core, version, decoded, validated, compatible⟩
  unfold load
  split
  · rename_i error actual
    rw [decoded] at actual
    cases actual
  · rename_i parsed actual
    have equal := Except.ok.inj (actual.symm.trans decoded)
    subst parsed
    split
    · rename_i error actual
      rw [validated] at actual
      cases actual
    · split
      · rename_i error actual
        rw [compatible] at actual
        cases actual
      · rename_i found actual
        have equal := Except.ok.inj (actual.symm.trans compatible)
        subst found
        rfl

theorem Loaded.protocol_compatible {bytes : ByteArray} {ledgerProtocol : UInt32}
    (loaded : Loaded bytes ledgerProtocol) :
    ledgerProtocol ≤ SorobanMeta.supportedLedgerProtocol ∧
      loaded.interfaceVersion.protocol ≤ ledgerProtocol ∧
      loaded.interfaceVersion.preRelease = 0 := by
  have compatible := loaded.compatible
  cases hsection : SorobanMeta.firstSection loaded.core.custom.toList with
  | none => simp [SorobanMeta.check, hsection, throw] at compatible
  | some payload =>
    rw [SorobanMeta.check_of_first _ _ _ hsection] at compatible
    cases hd : SorobanMeta.decodeFirst payload with
    | error err =>
      rw [hd] at compatible
      change Except.error err = Except.ok loaded.interfaceVersion at compatible
      cases compatible
    | ok version =>
      rw [hd] at compatible
      change SorobanMeta.checkVersion ledgerProtocol version = .ok loaded.interfaceVersion at compatible
      have result := compatible
      have heq : version = loaded.interfaceVersion := by
        unfold SorobanMeta.checkVersion at result
        split at result
        · contradiction
        · split at result
          · split at result <;> simp_all
          · split at result
            · split at result <;> simp_all
            · contradiction
      rw [heq] at result
      exact (SorobanMeta.checkVersion_ok _ _).mp result

end SorobanLean.Wasm.Contract
