import SorobanLean.SDK.EnumBoundary

namespace EnumBoundaryTests
open SorobanLean.Host SorobanLean.SDK.StorageCodecs EnumBoundary

inductive Tag where | a | b
def tags : VariantTags Tag where
  name | .a => "A" | .b => "B"
  parse s :=
    if s == "A".toUTF8 then some .a
    else if s == "B".toUTF8 then some .b
    else none
  roundtrip i := by cases i <;> rfl

def Args : Tag → Type | .a => Unit | .b => UInt32
def payload : ∀ i, VariantArgs (Args i)
  | .a => .empty
  | .b => .one ValCodec.u32

def codec := ValCodec.taggedEnum tags payload
def names := namesOf tags [.a, .b]
def memory : ByteArray := ⟨#[16,0,0,0,1,0,0,0,17,0,0,0,1,0,0,0,65,66]⟩
def malformed : ByteArray := ⟨#[8,0,0,0,1,0,0,0,65]⟩
def tag (s : String) := RuntimeVal.symbol s.toUTF8

theorem dispatch_equivalence (v : RuntimeVal) :
    byIndex [.a, .b] payload (fun k => Guest.symbolIndex memory k 0 2) v =
    decode .wasm codec names v := guest_byIndex tags [.a, .b] payload (by rfl) v

theorem all_valid (t : Target) (x : Sigma Args) :
    decode t codec names (codec.encode x) = .ok (some x) := by
  apply EnumBoundary.roundtrip
  obtain ⟨i, p⟩ := x
  cases i <;> exact ⟨_, _, rfl, by dsimp only; decide⟩

theorem missing_native (xs : List RuntimeVal) :
    decode .native codec names (.vector (tag "Z" :: xs)) = .error (.hostError 8 2) := by rfl
theorem missing_guest (xs : List RuntimeVal) :
    guest codec memory 0 2 (.vector (tag "Z" :: xs)) = .error (.hostError 8 3) := by rfl
theorem later_bad_memory :
    guest codec malformed 0 2 (.vector [tag "A"]) = .error (.hostError 1 1) := by rfl

theorem known_success (t : Target) (x : UInt32) :
    decode t codec names (.vector [tag "B", .u32 x.toBitVec]) = .ok (some ⟨.b, x⟩) := by rfl
theorem bad_element (t : Target) :
    decode t codec names (.vector [tag "B", .bool true]) = .ok none := by rfl
theorem missing_payload (t : Target) :
    decode t codec names (.vector [tag "B"]) = .ok none := by rfl
theorem extra_payload (t : Target) :
    decode t codec names (.vector [tag "A", .bool false]) = .ok none := by rfl
theorem bad_tag (t : Target) :
    decode t codec names (.vector [.u32 0]) = .ok none := by rfl
theorem missing_tag (t : Target) :
    decode t codec names (.vector []) = .ok none := by rfl
theorem not_vector (t : Target) :
    decode t codec names .void = .ok none := by rfl

end EnumBoundaryTests
#assert_module_standard_axioms
