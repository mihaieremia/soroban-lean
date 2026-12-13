# Pure collection bindings

Use this opt-in model for trusted projects whose SDK calls only manipulate
`Vec`, `Bytes`, `BytesN` and read-only maps. The extraction shim declares Rust
methods for the benefit of Charon. The actual verification semantics live in
[SorobanCollectionExternals.lean](SorobanCollectionExternals.lean).
The module defines names in the generated SDK namespace, so import it only
when those names have no other definitions in the project.

[Automatic verification](../docs/tutorials/automatic.md) selects this bridge for
eligible collection-only SDK dependencies and reports adapter-based results.
Manual staging below can also be used for additional explicit proofs.

## Run the regression

From a primed checkout with the offline toolchain available, run

```bash
work=$(mktemp -d)
bash scripts/compat/sdk_extension.sh "$work/collections"
```

The [runner](../scripts/compat/sdk_extension.sh) builds a fresh four-endpoint
contract against SDK 28, runs native SDK samples, builds the Wasm and extracts
the unchanged Rust source through the shim. The additional compile-only helper
exercises all 43 new signatures. Each external type and function is checked
against the corresponding generated template in Lean. The runner also checks
six theorems over the four extracted methods, audits axioms, and requires Lean
to reject a changed return type.

## Stage bindings in your own project

In an initialized, primed project with a fresh `srbl extract --out extracted`
and the default module name, set `SOROBAN_LEAN` to the checkout path and run

```bash
python3 "$SOROBAN_LEAN/aeneas-bridge/scripts/bind_collections.py" extracted/ContractAeneas lean
(cd lean && lake build ContractAeneas)
```

The script requires Aeneas split files with both external templates and a
fresh destination. It copies `Types.lean` and `Funs.lean` unchanged, stages
model imports and emits typed checks in place of template axioms. Unsupported
signatures fail during staging or the Lean build. Staging and building establish
type compatibility only. Write and audit properties over the extracted methods
separately.

## Scope

The model uses lists for variable-length collections and Aeneas arrays for
fixed-size byte strings. It treats the environment as unit. Elements must
decode, handles must be valid in one environment, intermediate lengths must
fit, and resources must suffice. Operations with unchecked indices trap on
absent elements. Map inputs must have unique keys in host order. Supply a
separate model for mutating maps, effects, or comparing SDK objects.

The extraction shim omits SDK conversion and clone trait constraints. Build the
original contract against the real SDK to check these constraints. Never run
the shim as the SDK. Neither the type checks nor the sample executions establish
a general equivalence between the model, deployed Wasm and the host.
