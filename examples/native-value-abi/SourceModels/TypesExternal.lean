module
public import Aeneas
@[expose] public section

/-- The translated error enums use this type in an unreachable constructor. -/
@[rust_type "core::str::error::Utf8Error"]
def core.str.error.Utf8Error := Unit
