import SorobanLean.Host.LinkedLedger

namespace SorobanLean.Host.LinkedArtifact

open SorobanLean.Wasm

/-- Decode and validate every artifact, preserving the input order in the registry. -/
def loadRegistry (bytes : List ByteArray) (protocol : UInt32) :
    Except Contract.Error (LinkedLedger.Registry protocol) :=
  match bytes with
  | [] => .ok []
  | first :: rest => do
    let artifact ← Contract.load first protocol
    let artifacts ← loadRegistry rest protocol
    return LinkedLedger.Artifact.ofLoaded artifact :: artifacts

/-- The property holds for the registry built from these exact Wasm bytes. -/
def Satisfies (bytes : List ByteArray) (protocol : UInt32)
    (property : LinkedLedger.Registry protocol → Prop) : Prop :=
  ∃ registry, loadRegistry bytes protocol = .ok registry ∧ property registry

def check (bytes : List ByteArray) (protocol : UInt32)
    (test : LinkedLedger.Registry protocol → Bool) : Bool :=
  match loadRegistry bytes protocol with
  | .ok registry => test registry
  | .error _ => false

theorem satisfies_of_check {bytes : List ByteArray} {protocol : UInt32}
    {test : LinkedLedger.Registry protocol → Bool}
    {property : LinkedLedger.Registry protocol → Prop}
    (sound : ∀ registry, test registry = true → property registry)
    (checked : check bytes protocol test = true) : Satisfies bytes protocol property := by
  cases loaded : loadRegistry bytes protocol with
  | error cause => simp [check, loaded] at checked
  | ok registry => exact ⟨registry, loaded, sound registry (by simpa [check, loaded] using checked)⟩

theorem loadRegistry_bytes {bytes : List ByteArray} {protocol : UInt32}
    {registry : LinkedLedger.Registry protocol}
    (loaded : loadRegistry bytes protocol = .ok registry) :
    registry.map LinkedLedger.Artifact.bytes = bytes := by
  induction bytes generalizing registry with
  | nil =>
    simp [loadRegistry] at loaded
    subst registry
    rfl
  | cons first rest ih =>
    cases head : Contract.load first protocol with
    | error cause =>
      simp [loadRegistry, head, Bind.bind, Except.bind] at loaded
    | ok artifact =>
      cases tail : loadRegistry rest protocol with
      | error cause =>
        simp [loadRegistry, head, tail, Bind.bind, Except.bind] at loaded
      | ok artifacts =>
        simp [loadRegistry, head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded
        subst registry
        simp [LinkedLedger.Artifact.ofLoaded, ih tail]

theorem loadRegistry_hashes {bytes : List ByteArray} {protocol : UInt32}
    {registry : LinkedLedger.Registry protocol}
    (loaded : loadRegistry bytes protocol = .ok registry) :
    registry.map LinkedLedger.Artifact.hash = bytes.map LinkedLedger.codeHash := by
  rw [← loadRegistry_bytes loaded, List.map_map]
  exact List.map_congr_left fun artifact _ => artifact.hash_matches

end SorobanLean.Host.LinkedArtifact
