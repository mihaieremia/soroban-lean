#!/usr/bin/env bash
# Check only the supplied JSON using a trusted local Lusterna parser. No agents.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:?pass a trusted Lusterna checkout}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
mkdir -p src/stage
cp "$repo/src/spec.rs" src/spec.rs
cp "$repo/src/stage/properties.rs" src/stage/properties.rs
cat > Cargo.toml <<'TOML'
[package]
name = "check-source-corpus"
edition = "2024"
version = "0.1.0"
[dependencies]
TOML
grep -E '^(serde|serde_json|schemars) = ' "$repo/Cargo.toml" >> Cargo.toml
cat > src/main.rs <<'RUST'
mod spec;
pub mod stage { pub mod properties; }

fn main() {
    let source = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let spec: spec::Spec = serde_json::from_str(&source).unwrap();
    assert!(!spec.infer);
    assert!(!spec.entrypoints.is_empty());
    assert_eq!(spec.properties.locked().count(), spec.entrypoints.len());
    println!("Lusterna parsed {} locked rules", spec.entrypoints.len());
}
RUST
cargo run --offline --quiet -- "$here/lusterna.json"
