#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
"${SRBL_BIN:-srbl}" verify --manifest exact-fee.json --require-coverage
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path

wasm = Path("contract/target/wasm32v1-none/release/fee_split_contract.wasm")
actual = sha256(wasm.read_bytes()).hexdigest()
if actual != "d1504653d8282356354836b515b7f055df198847f268d8d401f455a7a9d8d9f3":
    raise SystemExit(f"Unreviewed Wasm digest {actual}. See docs/COMPILED_EVIDENCE.md.")
PY

cd lean
scratch=$(mktemp -d)
trap 'rm -r "$scratch"' EXIT
lake env lean --root ../additional -o "$scratch/ExactFee.olean" ../additional/ExactFee.lean
LEAN_PATH="$scratch" lake env lean --root ../compiled ../compiled/FeeWords.lean
