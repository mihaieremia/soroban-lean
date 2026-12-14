# Extraction-only translation transformations

`srbl scan` translates Rust to Lean with the pinned Charon and Aeneas. Four
narrow transformations let real Soroban contracts get through the pinned
Aeneas. Each one is recorded with digests and verified by a single helper
before any evidence is derived from it. Each one also adds a stated assumption
to every evidence row that depends on it. None of them proves anything about
the deployed Wasm. Production host correspondence remains a separate, open
assumption on every row.

| Transformation | Trigger | What changes | Record and verifier | Correspondence note |
|---|---|---|---|---|
| Diverging calls | A call whose callee is declared to return `!` (`panic_with_error!` expands to `Env::panic_with_error`) | The call stays. A panic is appended on its return edge, and the following statements in that block are dropped as unreachable. | `contract.rewrite.json` beside `contract.llbc` and `contract.charon.llbc`; `diverging_calls.recorded` | The error value is not modeled. A non-terminating callee is modeled as a panic. |
| `#[contractevent]` encodings | Codec retry | `Event::topics` and `Event::data` are opaque. | `opaque_events` on codec-conditional evidence | Emitted event contents are not modeled. Such rows stay conditional. |
| Function item passed as a closure | Aeneas rejects the `Fn*` shim's higher-ranked signature (`TypesAnalysis.ml:990`) | In a workspace copy, exactly that argument becomes `\|a, b\| f(a, b)`. | `srbl-fn-item-eta.json` in the copy; `fn_item_eta.recorded` | The call is semantically identical. The extracted source differs from the compiled source in that one argument. |
| Generated field-name tables | A body attempt fails on a global with lifetimes (`InterpStatements.ml:616`) | A locked crates.io `soroban-sdk-macros` copy (20.5.0, 22.0.7, 28.0.0) emits `const KEYS: [&'static str; N]` as a local `let` array of the same literals. | `srbl-macro-keys.json` in the content-addressed copy under `~/.cache/srbl/macro-keys`, with a whole-tree digest; `macro_keys.recorded` | See below. |

## Correspondence for the transformed rows

The function-item and field-name transformations change the source that
Charon reads. That source then differs from the code compiled to the deployed
Wasm in exactly the recorded item. For the function item, it's one argument
written as a closure. For the field names, it's one table written as a local
array of the identical literals instead of a const. Compiled-execution
correspondence for those rows therefore also depends on that equivalence.
This dependency is stated next to the host-correspondence assumption.

The diverging-call rewrite changes Charon's output, not the source. The
`#[contractevent]` opacity removes bodies from the translation, so those rows
remain codec-conditional and never count as native.

## Where the copies live

The function-item copy is written beside the scan attempt that needed it, and
`native_extract` rebuilds it from the record so proofs see the same source.
The patched macro crate is never placed in the user's workspace or Cargo
registry. It lives in an extraction-only cache, refused inside either
location, and is keyed by its tree digest. A copy that no longer matches its
record fails verification.

## Open: restate retired conditional claims over native translations

Before these transformations, many Blend and Comet endpoints had no native
translation. `prove-reviewed --extended` then checked conditional claims over
the fallback artifacts: opaque-codec translations (`BlendCodec`, `CometCodec`),
boundary wrappers with opaque helpers (`BlendCalls`, `CometCalls`,
`BlendBridge`, `CometBridge`), the regenerated helper modules
(`BlendHelpers`, `CometHelpers`) and the panic-successor recoveries
(`UnitRecovery`, the `pool::accept_admin` enum recovery and factory init).
The 13 December trial froze 41 such Blend claims and 36 Comet claims.

Every one of those endpoints now translates natively, so the fallback
artifacts are no longer produced, and `reviewed_extensions` applies only to
endpoints without a native translation. The claims are therefore retired as
superseded, not failed. `unit_recovery` and `enum_recovery` are removed, and
the helper and bridge paths that depended on them fail closed with an
explicit "retired" message.

Open work: restate each retired property as a source claim over the native
translation. The native Lean now includes the bodies those claims treated as
opaque, so each needs a new reviewed template and a fresh replay before it can
count again. Until then those endpoints report no claim for those
properties.

Progress: the 19 Blend `BlendCalls` success laws (one template) are restated
over the native extractions as conditional claims. Only the endpoint body is
unfolded and every helper result stays a premise. They remain conditional
because each helper graph is partial (cross-contract clients and the
`get_persistent_default` closure). 13 replay. Six remain open because the full
generated modules do not elaborate in the shared prelude yet:
`backstop::distribute`, `pool::submit` and `pool::submit_with_allowance` hit a
self-referencing `impl_def` whose `ne := trait_default` leaves a kernel free
variable, and `pool::bad_debt`, `pool::flash_loan` and `pool::set_reserve`
hit a `pool` binder that shadows the `pool` namespace during field
projection. The other 22 Blend claims need six more templates (codec getters,
codec setters, status with a backstop client, declaration links to model
claims, recovered arithmetic bodies and the former unit or enum recoveries).
The 36 Comet claims are not yet surveyed.
