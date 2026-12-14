import SorobanLean.SDK.FieldFrame
import SorobanLean.SDK.Map

namespace SorobanLean.SDK.GuestRead
open SorobanLean.Host Host.GuestAbi StorageCodecs

/-- Observations at the modeled SDK boundary, before production trap lowering. -/
inductive Outcome where
  | inputFailure (e : HostError)
  | readFailure (e : HostError)
  | mapFailure (e : Map.Error Empty)
  | outputFailure (e : HostError)
  | returned (word : Value.Word) (frame : Frame)

variable (input : ValCodec α) (output : ValCodec β)
  (read : α → Except HostError (Map.Result Empty β))
  (f : Frame) (arg : Value.Word)

def invoke : Outcome :=
  match input.fromGuest f arg with
  | .error e => .inputFailure e
  | .ok x =>
    match read x with
    | .error e => .readFailure e
    | .ok (.error e) => .mapFailure e
    | .ok (.ok y) =>
      match GuestAbi.encode f (output.encode y) with
      | .error e => .outputFailure e
      | .ok (w, g) => .returned w g

theorem returned_iff (w : Value.Word) (g : Frame) :
    invoke input output read f arg = .returned w g ↔
      ∃ x y, input.fromGuest f arg = .ok x ∧ read x = .ok (.ok y) ∧
        GuestAbi.encode f (output.encode y) = .ok (w, g) ∧
        output.fromGuest g w = .ok y ∧ Extends f g ∧
        ∀ h, Extends g h → output.fromGuest h w = .ok y := by
  constructor
  · intro result
    unfold invoke at result
    split at result <;> try contradiction
    split at result <;> try contradiction
    split at result <;> try contradiction
    cases result
    refine ⟨_, _, by assumption, by assumption, ?_⟩
    rename_i enc
    exact ⟨enc, (output.guest_roundtrip _ enc).1, encode_extends enc,
      fun _ ext => output.fromGuest_export _ enc ext⟩
  · rintro ⟨x, y, decoded, lookup, enc, _⟩
    simp only [invoke, decoded, lookup, enc]

end SorobanLean.SDK.GuestRead
#assert_module_standard_axioms
