# Protocol 30 signed authorization vectors

The generator serializes both authorization domains with `stellar-xdr` 30.0.0
`WriteXdr` and hashes those bytes with `sha2`. The invocation tree includes two
ordered child calls and a nested external-reference creation with constructor
arguments.

`vectors.txt` contains lowercase hex. Each of the two domains is represented
by its XDR preimage and SHA-256 digest on consecutive lines. Three pairs of
public key and signature follow. The keys use the public RFC 8032 section 7.1
test seeds 1 through 3. The signatures are freshly computed over the
address-bound digest of this fixture.

Run the Lean comparisons from the repository root.

```sh
lake build SorobanLean.Host.SignedAuthVectors
```

Check that the committed vectors match the Rust generator.

```sh
cargo run --quiet --locked --manifest-path tools/signed-auth-vectors/Cargo.toml \
  | diff - tools/signed-auth-vectors/vectors.txt
```
