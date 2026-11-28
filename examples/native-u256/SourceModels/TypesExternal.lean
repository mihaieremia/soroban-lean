module
public import Aeneas

@[expose] public section

/-- An uninitialized slot has no readable value. -/
abbrev core.mem.maybe_uninit.MaybeUninit (α : Type) := Option α
