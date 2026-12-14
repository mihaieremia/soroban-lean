import SorobanCollectionModel
import SorobanLean.ProofAudit

/-! Drop-in bindings for pure Aeneas projects using the library collection shim
(`soroban-sdk-aeneas-shim`). Import this module in TypesExternal and FunsExternal. Its
namespace matches generated calls, so it is intentionally excluded from the umbrella
library. Projects whose shim crate has another name import `SorobanCollectionModel`
and run `bind_soroban_collections <crate namespace>` instead. -/

bind_soroban_collections soroban_sdk_aeneas_shim

#assert_module_standard_axioms
