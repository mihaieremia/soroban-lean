#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../examples/fee-split"
sha256sum -c <<<"10a8a960551ea95eb71cf284d52dc99e3f58e8bea0679cb6f6bb1de5f445b2bd  contract/Cargo.lock"
wasm=contract/target/wasm32v1-none/release/fee_split_contract.wasm
sha256sum -c <<<"d1504653d8282356354836b515b7f055df198847f268d8d401f455a7a9d8d9f3  $wasm"
wasm-tools validate "$wasm"
cd lean
scratch=$(mktemp -d)
trap 'rm -r "$scratch"' EXIT
export LEAN_PATH="$scratch"
lake env lean --root ../additional -o "$scratch/ExactFee.olean" ../additional/ExactFee.lean
lake env lean --root ../compiled -o "$scratch/FeeWords.olean" ../compiled/FeeWords.lean
dir=../../../experiments/wasm
lake env lean --root "$dir" -o "$scratch/Fragment.olean" "$dir/Fragment.lean"
wc -c "$scratch/Fragment.olean"
