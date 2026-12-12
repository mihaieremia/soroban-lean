# Endpoint translation benchmark

This check measures generated endpoint bodies and remaining opaque calls. It
runs no consumer proof and assigns no verification or safety rating.

Use local clones containing the specified commits of
[OpenZeppelin Stellar Contracts](https://github.com/OpenZeppelin/stellar-contracts/tree/1f88887cacd8b4788226db406dbee32527293858)
and [Soroban Examples](https://github.com/stellar/soroban-examples/tree/53536cff84f45f2a436f00afd3a9e7eb208cc783).
The runner makes disposable clones and leaves the inputs untouched. The output
must be a new directory with room for Cargo targets, logs and extraction files.

```bash
CARGO_BUILD_JOBS=6 python3 benchmarks/translate.py \
  --openzeppelin /path/to/stellar-contracts \
  --stellar /path/to/soroban-examples --out .srbl/benchmark
```

The first pass starts with empty target directories and a primed dependency
cache. Projects in a family share a target directory. The warm pass reuses
the targets and regenerates the scan artifacts. Preserve summary.json and
the per-run report.json files. A failed package leaves the true denominator
unknown and must remain visible alongside the counts.

## Measured scope

The December 12 run used the scan implementation from `d326c46`, unchanged
in the release candidate, with Cargo 1.100.1, Stellar CLI 30.0.1 and the
[pinned extractor](../cli/compatibility.json).

| Family | Packages | ABI endpoints | Native | Shim | Need adapter | Translated with opaque calls |
|---|---:|---:|---:|---:|---:|---:|
| OpenZeppelin | 10 | 164 | 161 | 0 | 3 | 114 |
| Soroban examples | 9 | 29 | 16 | 2 | 11 | 18 |
| Total | 19 | 193 | 177 | 2 | 14 | 132 |

All packages built and reported an interface. The unresolved rows were
`__check_auth` on timelock-controller, `release` and `renounce_ownership` on
vesting-wallet-linear, `claim` on merkle-distribution and ten token endpoints.
The 47 translated endpoints with no recorded opaque functions still require
review of extraction, environment assumptions and the actual properties.

The cold and warm runs gave identical counts per workspace and unchanged Cargo
lockfile hashes. Elapsed scan times summed to 367.16 and 189.89 seconds
respectively, excluding checkout and tool discovery outside the scans.
