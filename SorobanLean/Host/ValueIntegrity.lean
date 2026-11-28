import SorobanLean.Host.GuestError
import SorobanLean.Host.SymbolCodec

namespace SorobanLean.Host.ValueIntegrity

/-- Structural validity of an ABI word, before any environment-specific
object lookup. -/
def isGood (word : Value.Word) : Bool :=
  let tag := Value.rawTag word
  if tag.toNat < 3 then decide (Value.body word = 0)
  else if tag.toNat = 3 then (GuestError.decode word).isOk
  else if tag.toNat < 6 then decide (Value.minor word = 0)
  else if tag.toNat < 14 then true
  else if tag.toNat = 14 then (SymbolCodec.decodeSmall word).isOk
  else if tag.isObject then decide (Value.minor word = 0)
  else false

theorem error_validity (word : Value.Word) (tag : Value.rawTag word = 3) :
    isGood word = (GuestError.decode word).isOk := by
  simp [isGood, tag]

theorem symbol_validity (word : Value.Word) (tag : Value.rawTag word = SymbolCodec.smallTag) :
    isGood word = (SymbolCodec.decodeSmall word).isOk := by
  simp [isGood, tag, SymbolCodec.smallTag]

theorem object_validity (word : Value.Word) (tag : (Value.rawTag word).isObject = true) :
    isGood word = decide (Value.minor word = 0) := by
  have bounds := (Value.Tag.isObject_iff _).mp tag
  unfold isGood
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left tag]

end SorobanLean.Host.ValueIntegrity
