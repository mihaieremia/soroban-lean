# Third-party notices

Original SorobanLean work is licensed under [Apache License 2.0](LICENSE). The upstream material identified below retains its upstream license and attribution.

These notices preserve attribution for current and historical material. References to the native Wasmi checkers, operator inventory and ML-DSA fixture describe the tree at `03362c8`, before the library refactor. See [current model coverage](docs/MODEL_COVERAGE.md) for supported operations.

## Stellar Soroban host and environment

The Protocol 30 inventory includes names, signatures, and dispatch metadata taken from the pinned `rs-soroban-env` source. Several extraction checkers also quote upstream Rust as source-matching anchors. For example, `scripts/test_native_vmcaller.py` quotes the host's `add_fuel_to_vm` implementation. The material is available under the upstream [Apache 2.0 license](licenses/rs-soroban-env/LICENSE). [Pinned Soroban environment](https://github.com/stellar/rs-soroban-env/tree/6e6c4a87f46c7fdab0c2e2be82901b1e32378223) · [Fuel source](https://github.com/stellar/rs-soroban-env/blob/6e6c4a87f46c7fdab0c2e2be82901b1e32378223/soroban-env-host/src/vm/fuel_refillable.rs)

## Soroban Wasmi

The native Wasmi checkers quote and check source from the `soroban-wasmi` 0.31.1-soroban.29.0.0 release. The upstream [MIT license and copyright notice](licenses/soroban-wasmi/LICENSE-MIT) and [Apache 2.0 license](licenses/soroban-wasmi/LICENSE-APACHE) accompany these excerpts. [Pinned Soroban Wasmi source](https://github.com/stellar/wasmi/tree/462ea65055c7b284a339119217805a5717ed4011)

## Wasmparser

The inventory derives its operator list from `wasmparser` 0.116.1. The crate declares Apache-2.0 with the LLVM exception. The [upstream license](licenses/wasm-tools/LICENSE) includes that exception. [Pinned Wasmparser source](https://github.com/bytecodealliance/wasm-tools/tree/f895edac300c02e28e90fb7e26753a5da373fb2d/crates/wasmparser)

## Stellar XDR

The checkers use upstream Stellar XDR definitions and extract selected Rust enums from pinned source dependencies. The [upstream Apache 2.0 license](licenses/stellar-xdr/LICENSE) is byte-identical in the 28.0.0 and 30.0.0 crate releases. [Stellar XDR 28.0.0 source](https://github.com/stellar/rs-stellar-xdr/tree/d0f1330e43c3a2c0c616da30698b24140d4eea72) · [Stellar XDR 30.0.0 source](https://github.com/stellar/rs-stellar-xdr/tree/3c2aa43d2ab54d429ae44aa5143d805bf5dba7e2)

## NIST ACVP test vectors

The ML-DSA fixture includes selected fields from three public NIST ACVP verification vectors. SorobanLean normalizes hex casing and omits unrelated fields. The pinned ACVP Server README contains the [upstream license statement](licenses/nist-acvp/LICENSE). [Historical fixture provenance](https://github.com/mihaieremia/soroban-lean/blob/03362c85636d91a2226aa1dedee0e76a597cd5fb/examples/mldsa-abi/README.md) · [Pinned ACVP license statement](https://github.com/usnistgov/ACVP-Server/blob/a7f283cdc87d2d6dd93c1bac59e5622c5f9f8324/README.md#license)

## Rust standard library

Native extraction covers selected Rust standard-library bodies, including borrow guards, reference counting, and pointer projections. The pinned Rust source carries the [Rust Project copyright notice](licenses/rust/COPYRIGHT), [Apache 2.0 license](licenses/rust/LICENSE-APACHE), and [MIT license](licenses/rust/LICENSE-MIT). [Pinned Rust standard library source](https://github.com/rust-lang/rust/tree/923c95cdf5ba65cea505aa2ea829f578e1506ed8/library)

## Source extraction and generated outputs

The repository tracks SorobanLean models, proof harnesses, and contract fixtures alongside the upstream-derived material listed here. The native audit scripts archive pinned upstream sources into an output directory. Some scripts add probe functions or specialize source bodies in that local copy before Charon extracts them. The scripts also translate selected Rust definitions to Lean with Aeneas, generate projections from reviewed extraction bodies, or record output from runtime probes. These workspaces and generated outputs are created locally. Preserve the applicable upstream licenses and attribution when redistributing extracted material. [Charon](https://github.com/AeneasVerif/charon/tree/454586e9b770231e66d2062993e632dfc06463e2) · [Aeneas](https://github.com/AeneasVerif/aeneas/tree/0d21a9ec7bbbb110110cacc14464a47fd71c8705)
