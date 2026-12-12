# A source-linked vault deposit quote

[VaultQuote.quote](contract/src/lib.rs) is a local Rust contract implementing the pure, offset-zero deposit preview. It returns the floor of `assets × (total_supply + 1) / (total_assets + 1)`. The virtual share and asset keep the ratio defined even in an empty vault. For instance, five assets with six total assets and two outstanding shares give a quote of two shares.

From the repository root with the [pinned tools](../../../cli/README.md) installed, run

```bash
srbl verify --manifest examples/oz-vault-audit/quote/srbl.json --require-coverage
```

[The proof](lean/VaultQuoteProof.lean) checks the regenerated Aeneas function against [FungibleVault](../../../SorobanLean/OpenZeppelin/FungibleVault.lean). For every triple of unsigned 32-bit inputs, the widened product is at most `(2^32 − 1) × 2^32`, the divisor is positive and the result equals `previewDeposit` at offset zero. The library's `deposit_then_redeem_no_free_money` theorem then bounds immediate modeled redemption by the original deposit. It uses post-deposit totals increased by the deposit and quoted shares.

Only the quote is extracted from Rust. Redemption is a hypothetical calculation. There is no state update or token transfer in this contract. The example uses its own Rust implementation and makes no correspondence claim for upstream OpenZeppelin Stellar 0.8.0. The Wasm regression samples the compiled entrypoint. See [the assumptions](srbl.json) for the scope of the source proof.

## Shared OpenZeppelin models

Only the FungibleVault preview and redemption calculation is linked to this example's Rust endpoint. The remaining entries are representative model theorems under [SorobanLean/OpenZeppelin](../../../SorobanLean/OpenZeppelin/), checked by `lake build` at the repository root.

| Module | Example theorem |
|---|---|
| FungibleVault | `deposit_then_redeem_no_free_money` |
| FungibleToken | `transfer_conserves_pair_and_totalSupply` |
| NonFungibleToken | `transfer_conserves_balances_and_updates_owner` |
| Math | `checkedMulDivI128_eq_some_iff` |
| AccessControl | `grantRole_frame_isolation` |
| Ownable | `acceptOwnership_updates_owner_and_clears_pending` |
| Pausable | `pause_preserves_other_slots` |
| RoleTransfer | `transferRole_acceptTransfer_updates_active_and_clears_pending` |
| Timelock | `executeOperation_sets_done_and_prevents_replay` |
| Upgradeable | `authorizedUpgrade_updates_wasm_and_preserves_storage` |
