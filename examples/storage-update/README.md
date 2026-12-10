# Model one storage write

Start here if you want to read a storage proof before building a contract. The example defines one write in Lean. It proves that the next read sees the value, other slots stay the same, and a failed write leaves storage untouched.

From the repo root:

```bash
lake env lean examples/storage-update/LimitProof.lean
```

Start with `updateLimit_reads_back`. It uses the library’s read-after-write theorem. [Lean model](LimitProof.lean) · [Rust version of the example](../storage-contract/README.md)
