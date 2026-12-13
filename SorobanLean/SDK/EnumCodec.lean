import SorobanLean.SDK.StorageCodecs

namespace SorobanLean.SDK.StorageCodecs
open SorobanLean.Host

/-- A variant's flat payload, excluding the leading symbol. -/
structure VariantArgs (α : Type) where
  encode : α → List RuntimeVal
  decode : List RuntimeVal → Except HostError α
  roundtrip : ∀ a, decode (encode a) = .ok a

def VariantArgs.empty : VariantArgs Unit where
  encode _ := []
  decode
    | [] => .ok ()
    | _ => .error HostError.unexpectedType
  roundtrip _ := rfl

def VariantArgs.one (c : ValCodec α) : VariantArgs α where
  encode x := [c.encode x]
  decode
    | [a] => c.decode a
    | _ => .error HostError.unexpectedType
  roundtrip x := c.roundtrip x

def VariantArgs.cons (c : ValCodec α) (tail : VariantArgs β) : VariantArgs (α × β) where
  encode p := c.encode p.1 :: tail.encode p.2
  decode
    | v :: vs => do
      let x ← c.decode v
      let xs ← tail.decode vs
      return (x, xs)
    | [] => .error HostError.unexpectedType
  roundtrip p := by
    simp [c.roundtrip, tail.roundtrip, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Constructor names and their decoder. The left inverse prevents tag collisions.
The caller supplies host-admissible symbols and payloads. -/
structure VariantTags (ι : Type) where
  name : ι → String
  parse : ByteArray → Option ι
  roundtrip : ∀ i, parse (name i).toUTF8 = some i

/-- Symbol-tagged contract enums. Each variant can have its own payload type.
Use ValCodec.iso to transport this codec to a concrete Lean inductive type. -/
def ValCodec.taggedEnum {ι : Type} {args : ι → Type}
    (tags : VariantTags ι) (payload : ∀ i, VariantArgs (args i)) : ValCodec (Sigma args) :=
  mkOfRoundtrip
    (fun p => .vector (.symbol (tags.name p.1).toUTF8 :: (payload p.1).encode p.2))
    (fun
      | .vector (.symbol tag :: values) =>
        match tags.parse tag with
        | some i => ((payload i).decode values).map (Sigma.mk i)
        | none => .error HostError.unexpectedType
      | _ => .error HostError.unexpectedType)
    (fun ⟨i, a⟩ => by simp only [tags.roundtrip, (payload i).roundtrip, Except.map])

end SorobanLean.SDK.StorageCodecs
#assert_module_standard_axioms
