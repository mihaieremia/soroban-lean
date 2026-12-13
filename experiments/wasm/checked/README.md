# Check quota and checked addition against compiled Wasm

Run `bash experiments/wasm/checked/replay.sh` at the repository root with the
[offline development tools](../../../docs/tutorials/quickstart.md), the fee
example's Lean dependencies, GNU sha256sum and wasm-tools available. Set
`SRBL_BIN` to an absolute installed CLI path to use it in place of the checkout.
The script builds two temporary Rust fixtures, extracts each one with
Charon and Aeneas, validates both modules and checks the proofs with Lean.
It removes the temporary project on exit.

For an artifact-only replay, pass two files in order, as in
`bash experiments/wasm/checked/replay.sh minimum.wasm addition.wasm`.
This mode checks the hashes, Wasm validation and export theorems. It skips
the Rust builds, extractions and correspondence theorems.

| Fixture | SHA-256 of protocol 28 module | Lean claim |
| --- | --- | --- |
| [Quota](../../../tests/fixtures/quota/src/lib.rs) | `6b144d7bda6eb330e4517545ba35e902bb15ca4d32fdb873ce2d5bb26194dd4e` | [quota_correspondence](minimum.lean) proves that the extracted result agrees with the export, is at most the limit and remains unchanged on a second invocation with the same limit. |
| [Checked addition variant](../../../scripts/compat/formula.sh) | `eca4c8b6aff30314a12d4ce78acc45ad24b8bf0cffcde94c1b684487249a5f61` | [formula_correspondence](addition.lean) proves agreement and an exact result of `min(demand, limit) + demand` whenever that sum fits a u32. |

The [interpreter](../../../SorobanLean/Wasm/CheckedArithmetic.lean) consumes
straight-line regions over a typed stack. The [export proofs](Exports.lean)
check the headers, two tag checks, instruction slices and structured branch
targets directly on loaded bytes. They quantify over all canonical u32 inputs.
For the second export Lean also proves that the outer branch is taken precisely
when the mathematical sum exceeds the u32 maximum. That observation stops
before calling the Rust panic handler. Tests cover a changed export name, a
changed branch depth, an unsupported instruction, an invalid tag and both
sides of the overflow boundary.

These examples use no host calls. The SDK audit shim represents the unused
environment by Unit. The restricted model assumes successful instantiation
and sufficient budget. It omits traps after the observed overflow branch,
diagnostics and unrelated sections. The launcher checks complete artifact
digests and relies on wasm-tools for validation. Other trusted components
include the local file loader, build and extraction tools, the interpretation
of the supported instructions and the Lean toolchain. Each proof module
checks for dependencies beyond Lean's standard axioms. The results are
specific to these artifacts and independent of the CLI qualification ledger.
