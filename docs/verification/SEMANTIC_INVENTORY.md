# Regenerate the SDK and host dependency inventory

Use a primed checkout, Python 3.11+, pinned Rust nightly 2026-11-25 with
`rust-src`, the Stellar CLI and the local registry sources. Both Cargo and
Lean execute project code, so use trusted inputs only. The output path must
be fresh. Run from the repository root.

```bash
sdk=$(echo "$HOME"/.cargo/registry/src/*/soroban-sdk-30.0.0)
host=$(echo "$HOME"/.cargo/registry/src/*/soroban-env-host-30.0.1)
work=$(mktemp -d)
python3 -B scripts/compat/semantic_inventory.py \
  --sdk "$sdk" --host "$host" --out "$work/full"
jq 'del(.models)' "$work/full/summary.json"
```

This enumerates 96 permitted feature selections over the six declared SDK
features. The native Linux target supports 64, and Wasm supports 32 because
`testutils` cannot be enabled there. Cargo's `hazmat` feature enables
`hazmat-address` and `hazmat-crypto`. After grouping by the resulting
feature set, the matrix has **40 native and 20 Wasm configurations**.
The inventory checks Cargo's resolved features for every build. The host
graph covers one independent native build of host 30.0.1 without default
features. That build does not stand in for every SDK-dependent host build.

To reuse the exact SDK dependency resolutions in a new directory, pass
`--locks "$work/full/rustdoc"`. For a quicker check, add `--anchors` to
select default and maximal features on both targets. The remaining 56
configurations stay visible as `untested`. Alternatively, `--existing DIR`
rechecks four trusted rustdoc builds in `DIR/host`, `DIR/host_all`,
`DIR/guest` and `DIR/guest_all`, created with the commands in
[Reading coverage](../READING_COVERAGE.md). This option recompiles typed
Rust bodies. `--host-source-only` skips host compilation and emits lexical
host candidates. Exit code 0 concerns the selected inventory run only.
Failed SDK configurations are marked `open` and cause a nonzero exit.
A failure in Cargo host compilation or the Lean build leaves the run
incomplete without a final summary.

Use `--relink "$work/full"` with a separate fresh output directory to reuse
the captured SDK compiler graph after improving the candidate resolver.
The command checks raw rustdoc against the original declaration list,
recomputes capture identities and checks target, feature set, source and
catalog pins before linking. It rebuilds the host and Lean inventory.
Re-linking does not recompile the SDK or prove a contract theorem.

## Read the evidence

| Artifact | Scope |
|---|---|
| `source.json` | Fingerprints of the SDK and procedural macro sources with private and cfg-inactive candidates. Source calls are name matches. |
| `matrix.json` | Requested and resolved feature sets, target, status, counts and per-configuration evidence hashes. |
| `rustdoc/*/inventory.json` | Compiler-visible public declarations with generic context and signatures. Private and hidden declarations are excluded. |
| `sdk/*.json` | Function bodies from typed high-level Rust IR (THIR), internal and opaque edges, closures and candidate host calls. |
| `guest.json` | Default Wasm SDK, environment and guest method calls, including extern-forwarding candidates. |
| `host.json` | Host method roots, dispatchers, explicit trait references, reachable local nodes and unresolved edges for each protocol import. |
| `lean.json` | Non-internal declarations under the SDK and Host namespaces including compiler-generated declarations. Theorem statement references are separate from proof dependencies. |
| `registry.json` | Declaration fingerprints joined to per-configuration dispositions, candidate import IDs and possible Lean model names. |
| `summary.json` | Versioned totals, artifact hashes and host model lookups. |

The SDK graph starts from each rustdoc function and looks for compiler
bodies with the same method name and a contained source span. For simple
`TryFromVal` implementations sharing a macro span it can also compare
nominal input and output types including shared-reference depth. Tuple
conversions use declared generic order, arity and compiler parameter indices.
For ambiguous spans or generated declarations lacking a matching span, it
also compares method names, arity, nominal type heads, borrow modes and
selected result types in the defining module. Distinct
types can have the same terminal name. The result remains a **candidate**.
An ambiguous row retains all matching bodies. A missing body remains
unresolved. Required trait methods with no default body are marked
`requires_implementation`. They need a concrete implementation at the
use site. Non-function declarations have a separate disposition.

Host candidates follow known internal calls and nested closures to methods
on the `soroban_env_common::env::Env` trait. A reference does not imply
execution. Indirect calls, external implementations, implicit drops and
generic dispatch can add further dependencies. The inventory includes
closure bodies even when a branch might skip them. Reaching a host import
does not establish the implementation chosen at runtime.

The separate default Wasm dependency inventory uses the SDK's lockfile to
compile `soroban-env-guest` and `soroban-env-common`. It checks each guest
forwarding body's external call name against the import catalog. It also
lists direct references in internal SDK, guest slice and common conversion
bodies, excluding SDK implementations that forward the entire catalog
by identical names. These counts can exceed public-method coverage because
private methods and otherwise unreachable implementations are included.
No call graph establishes guest ABI compatibility or resource behavior.

Example inspection commands follow.

```bash
jq '.symbols[] | select(.symbol | endswith("::Map::set"))' \
   "$work/full/sdk/x86_64-unknown-linux-gnu--default.json"
jq '.imports[] | select(.name=="map_put") | del(.reachable)' "$work/full/host.json"
jq '.declarations["SorobanLean.SDK.Map.set"].referenced_by_theorem_types' "$work/full/lean.json"
```

The same declaration can occur across many configurations. Compare
per-configuration observation counts and distinct fingerprints separately.
No number in this inventory measures proved SDK or production correspondence.
A change to source files, macros, host catalog, Cargo resolution, compiler,
target, features, THIR graph or linked declaration data invalidates the
corresponding identity. Compare Lean artifact hashes separately. Raw THIR
is a per-run provenance pin. Even if dependency edges match, compiler
debug formatting can change that hash between builds.

## SDK 30.0.0 matrix on 13 December 2026

The run used Rust nightly 2026-11-25 and all 60 resolved configurations.
The SDK compiler evidence was relinked against the captured THIR graph
after improving the resolver. Every public declaration has a disposition.

| Disposition | Observations across builds | Distinct declaration fingerprints |
|---|---:|---:|
| One candidate for a function with a body | 66,438 | 1,326 |
| Required trait method without a body | 3,100 | 71 |
| Other declaration | 35,830 | 836 |
| Total | 105,368 | 2,233 |

All 9,580 `try_from_val` observations were in the first row. Candidate
uniqueness is checked within each configuration. Different configurations
can implement the same declaration differently. The 71 abstract methods
still require concrete implementations, and the matched functions still
need implementation correspondence proofs.

The public-method inventory linked candidates to 167 distinct host import
names. Counting internal SDK and environment bodies in the separate default
Wasm pass exposed direct method references for all 200. The pinned host
build supplied 200 dispatchers, 200 method roots and 1,968 referenced local
bodies. All 200 graphs still contain unresolved nodes. Lean supplied all
200 catalog model names. None of these observations closes a production
correspondence certificate.

## Regression checks

```bash
python3 -B scripts/compat/sdk_inventory_test.py
SRBL_SEMANTIC_REPORT="$work/full" python3 -B scripts/compat/test_semantic_inventory.py
SRBL_SDK_ROOT="$sdk" SRBL_SDK_INVENTORY="$work/full/rustdoc/wasm32v1-none--default" \
  python3 -B cli/test_sdk_inventory.py
SRBL_E2E=1 python3 -B cli/test_host_dependencies.py
```
