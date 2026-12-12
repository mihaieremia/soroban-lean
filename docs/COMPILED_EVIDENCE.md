# What the fee artifact check proves

The [restricted export proof](../experiments/wasm/README.md) now checks the pinned invocation under explicit local semantics. Its independent [offline checker](../experiments/wasm/recheck.py) verifies the artifact, input pins and elaborated observation. Runtime fidelity, production resource sufficiency, independent approval and deployment identity remain open. The ordinary source check does not run that proof.

## Original arithmetic fragment

Run `examples/fee-split/compiled/check.sh` from the repository root with [srbl and its toolchain](../cli/README.md) installed. This optional check is pinned to one build. The standard example CI uses Rust 1.100.0. This artifact used Rust **1.100.1** on x86_64 Linux. A different compiler, dependency resolution or embedded metadata can change its digest.

The script first runs the source verification and Wasm samples with [exact-fee.json](../examples/fee-split/exact-fee.json). It then checks the whole artifact digest and runs [FeeWords.lean](../examples/fee-split/compiled/FeeWords.lean). A passing srbl report alone does not include that last step.

| Pin | Value |
|---|---|
| Artifact | `examples/fee-split/contract/target/wasm32v1-none/release/fee_split_contract.wasm`, 1,323 bytes |
| SHA-256 | `d1504653d8282356354836b515b7f055df198847f268d8d401f455a7a9d8d9f3` |
| Build | rustc `20ddd0171`, Stellar CLI 30.0.1 with optimization disabled, soroban-sdk 28.0.0, interface protocol 28 |
| Inspection | wasm-tools 1.263.0 `validate`, `dump` and `print`. Offsets below are absolute byte ranges, end excluded |
| Export | Function 1, `split(i64, i64) → i64`. Import 0 is `v.g`, the guest vector constructor |

## Checked claim

For every pair of unsigned 32-bit inputs, the [extracted split](../examples/fee-split/lean/FeeSplitAeneas/Funs.lean) succeeds. Under the local fragment semantics, the words supplied to the two stores, in increasing address order, are the canonical encodings of its net and charged outputs. A canonical word is the unsigned payload shifted left 32 bits with low byte 4 and intervening bits zero.

- A Lean elaboration check reads bytes `[0x90, 0xc1)` from the file and compares them with the 49-byte literal used by the theorem. File access, digest verification and locating the fragment are external evidence.
- `FeeWords.exec` interprets the literal using a small stack machine over 64-bit words. It handles local reads and tees, unsigned right shifts, unsigned less-than followed by select, subtraction, and the fused left shift, tag and store sequences. Local 2 represents an abstract frame base. The machine captures store operands at offsets 16 and 8 without executing memory writes.
- `decoded` reduces that byte sequence to arithmetic by definitional equality. `tag_byte` and `payload` cover canonical inputs. `agrees_with_extraction` uses the [exact fee proof](../examples/fee-split/additional/ExactFee.lean) to relate both words to the extracted result. Lean audits the declarations for standard axioms.

## Historical fragment boundary

These were the open obligations at the fragment milestone. The separate export proof addresses the execution steps for one layout and host model.

1. Prove module decoding, export resolution and control flow into the fragment. The prologue reserves 32 bytes. The two tag tests at `[0x7a, 0x90)` are represented by a predicate. Branches to the trap and noncanonical inputs are outside the claim.
2. Relate the specialized decoder and fused operations to formal Wasm execution rules, including stack types, operand order, effective addresses, memory bounds, little-endian writes and frame isolation.
3. Prove the suffix from `0xc1` through the two helper calls, import `v.g`, stack restoration and return. Show that the host constructs the observable two-element vector from the eight-byte slots at frame offsets 8 and 16.
4. Specify host version, budgets, possible traps, observable state and ABI encoding. Connect the execution theorem to the deployed artifact digest and the source semantics assumed by extraction. No general compiler-correctness theorem follows from this example.

A changed artifact requires fresh inspection of the whole module, byte ranges, host assumptions and any affected semantics before updating pins. The existing suite replay option remains bounded evidence for its listed cases. This fragment proof makes no replay or deployment claim.
