#!/usr/bin/env bash
# Positive Blend membership observations. Supply a trusted local repository.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(realpath "${1:?pass local Blend v2 repository}")
out=$(realpath -m "${2:?pass a fresh output directory}")
bin=$(realpath "${SRBL_BIN:?pass the installed srbl executable}")
if [[ -n ${3:-} ]]; then reuse=$(realpath "$3"); fi
rev=620c5c3024937e79131684685953cfb29ceaa657
export CARGO_NET_OFFLINE=true GIT_CEILING_DIRECTORIES="$out" RUSTUP_TOOLCHAIN=1.81.0
unset CARGO_TARGET_DIR PYTHONPATH
mkdir "$out"
cd "$out"
git -C "$repo" archive "$rev" -o "$out/source.tar"
echo 'ab8ca33cc6ba12d817349871190d2657d0e0b54cc2105cef36ccaeb94576aa4f  source.tar' | sha256sum -c
mkdir source observe
tar -xf source.tar -C source
{
    "$bin" --version
    rustc --version
    cargo --version
    rustc +1.86.0 --version
    stellar --version
} > versions.log
optimized=source/target/wasm32-unknown-unknown/optimized
mkdir -p "$optimized"
if [[ -n ${3:-} ]]; then
    cp "$reuse"/{pool_factory,pool}.wasm "$optimized"
else
    make -C source build >build.log 2>&1
fi
sha256sum -c <<DIGESTS
e304170e67184748839dda5fd3b6dd5d8bf1e54055a07b536cede24da072c7a9  $optimized/pool_factory.wasm
274d85836c4e9adf8995f9240c6452cb0ce2e4751e1b10baffffdbfb90319ba1  $optimized/pool.wasm
DIGESTS
cargo test --locked --manifest-path source/Cargo.toml -p pool-factory --lib -- \
    --exact test::test_pool_factory >native.log 2>&1
grep -F 'test test::test_pool_factory ... ok' native.log
cp "$optimized"/{pool_factory,pool}.wasm "$here/observe.rs" source/Cargo.lock observe/
cp "$here/observe.toml" observe/Cargo.toml
# Prune unrelated workspace crates only in the observer's private copy.
cargo metadata --manifest-path observe/Cargo.toml --format-version 1 --filter-platform x86_64-unknown-linux-gnu >/dev/null
echo 'e9d4f8c1ed441f17731de88aeaf8ba54a0ca3ad9e43b5c176e5bea9a72304a07  observe/Cargo.lock' | sha256sum -c
CARGO_TARGET_DIR="$out/source/target" cargo test --locked --manifest-path observe/Cargo.toml --lib -- \
    --exact tests::deployed_membership --nocapture >wasm.log 2>&1
grep -F 'test tests::deployed_membership ... ok' wasm.log
grep -F 'distinct=true membership=[true, true, false]' wasm.log
RUSTUP_TOOLCHAIN=1.86.0 "$bin" scan --workspace "$out/source" --package pool-factory \
    --out "$out/scan" --json >scan.json
echo '5ca629e352621b7fd68a8a8f657faa6e8349846d2179abc56ebcc2a806f9069c  source/Cargo.lock' | sha256sum -c
jq -e '.packages["pool-factory"].endpoints | map({name,status}) | select((map(.name) | sort) == ["__constructor","deploy","is_pool"])' scan/report.json
