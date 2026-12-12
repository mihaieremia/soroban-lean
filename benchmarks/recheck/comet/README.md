# Comet swap fee getter

The [trial](subject.json) uses the public Comet v1 fork at `ef4cbfad0a35202ad267c14d163d2f362995a8d3`. Both [pool initialization](https://github.com/mihaieremia/comet-contracts-v1/blob/ef4cbfad0a35202ad267c14d163d2f362995a8d3/contracts/src/tests/c_pool_init.rs#L199) and the [factory regression](https://github.com/mihaieremia/comet-contracts-v1/blob/ef4cbfad0a35202ad267c14d163d2f362995a8d3/factory/src/test.rs#L45) expect the configured fee. This public project trial is separate from the three-case panel. Owner and independent review remain pending.

For any live instance whose SwapFee key decodes to an i128 value, the extracted getter returns that value under the successful SDK read interpretation. The [Lean adapter](Bindings.lean.in) checks the result and a stateful interpretation that preserves the typed slots. It specializes SDK conversions and assumes instance reads succeed. It does not prove initialization, pricing, authorization, deployed behavior or compilation correctness.

## Replay

Use Linux with Git, jq, GNU coreutils, the installed wheel and its extractor tools, Rust 1.100.1 as the default, Rust 1.81.0 with wasm32-unknown-unknown, Stellar CLI 30.0.1 and the fee example's primed Lean workspace. Run only on a trusted local clone. Project builds and tests execute code. Prime Cargo from the locked archive once if needed, then run offline from the Soroban Lean checkout.

```bash
repo=../comet-contracts-v1
work=$(mktemp -d)
mkdir "$work/prime"
git -C "$repo" archive ef4cbfad0a35202ad267c14d163d2f362995a8d3 | tar -xf - -C "$work/prime"
cargo fetch --locked --manifest-path "$work/prime/Cargo.toml"
(cd examples/fee-split/lean && lake exe cache get && lake build FeeSplitAeneas)
export SRBL_BIN="$(command -v srbl)"
bash benchmarks/recheck/comet/run.sh "$repo" "$work/trial"
python3 -m unittest benchmarks.recheck.comet.test_check
```

The [runner](run.sh) checks the Git archive and builds both optimized artifacts using unmodified locked crates. The original factory test uses a native factory, mock authorization and unlimited budget to deploy the optimized pool and observe a fee of 30000. The factory Wasm is built separately. This covers one pool observation.

The [checker](check.py) uses the installed wheel's extraction helpers starting at the actual SDK dispatcher. Only during extraction, a copied ethnum 1.5.0 dependency uses the pinned compatibility edit for Rust's changed integer conversion error. That correspondence and the source extraction remain trusted. The runner links the optimized ABI to the getter inventory, verifies the generated key type and both declaration bodies against a digest, and checks the locked elaborated theorem type. It requires the proof to fail after replacing the key with TotalShares. Inspect `summary.json`, `Trial.log`, `Wrong.log`, `attempt.json`, `discovery.json` and `test.log` in the output.

For separate whole-workspace inventory, install Rust 1.86.0 with wasm32v1-none and run the following in a fresh directory. Rust 1.100.1 cannot build the old ethnum dependency for this inventory. The inventory uses a different Wasm target from the optimized regression.

```bash
mkdir "$work/inventory"
tar -xf "$work/trial/source.tar" -C "$work/inventory"
RUSTUP_TOOLCHAIN=1.86.0 CARGO_NET_OFFLINE=true "$SRBL_BIN" scan \
  --workspace "$work/inventory" --package contracts --package factory \
  --out "$work/scan" --json > "$work/scan.json"
```
