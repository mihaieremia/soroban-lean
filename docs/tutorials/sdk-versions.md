# SDK versions

`srbl` models one Soroban SDK line: soroban-sdk 30.0.0 with host 30.0.0 or
30.0.1 (protocol 30). Contracts on other SDK lines still scan, build and
verify. Their claims carry an explicit assumption and are never silently
treated as protocol 30.

## What the scan records

For every selected contract package, `scan/report.json` holds
`packages.NAME.sdk_selection`:

| Field | Meaning |
|---|---|
| `sdk`, `host`, `guest` | `soroban-sdk`, `soroban-env-host` and `soroban-env-guest` versions reachable from the package in `Cargo.lock` |
| `line`, `protocol` | SDK major version and its protocol |
| `semantics` | `modeled`, `substituted` or `unsupported` (below) |
| `toolchain` | pinned compiler line, target, reason, whether it is verified for this exact SDK version, and the installed toolchain `applied` |
| `assumption` | the text attached to every affected claim |

`packages.NAME.toolchain_applied` names the rustup toolchain used for
`stellar contract build`. The scan sets `RUSTUP_TOOLCHAIN` for that build,
including the builds of `contractimport!` inputs. This overrides a
repository's `rust-toolchain.toml`. Stellar CLI 30 picks the target from the
compiler, and channels without `wasm32v1-none`, such as 1.81, cannot build. A
missing toolchain is a `toolchain` blocker with a `rustup toolchain install`
recovery, and the build falls back to the ambient compiler.

## Version table

The table is [`cli/srbl_core/sdk_lines.json`](../../cli/srbl_core/sdk_lines.json).

| SDK line | Verified SDK / host | Compiler (`wasm32v1-none`) | Semantics | Evidence |
|---|---|---|---|---|
| 20 | 20.5.0 / 20.3.0 | 1.86.0 | substituted | Newer compilers reject `ethnum` 1.5.0 (E0512). 1.81 cannot fetch offline. |
| 22 | 22.0.7 / 22.1.3 | 1.86.0 | substituted | A 1.81 pin lacks `wasm32v1-none`. 1.99.1 and later reject `ethnum`. |
| 28 | 28.0.0 / 28.0.2 | 1.99.1 | substituted | Dependencies declare `rust-version` newer than 1.86. |
| 30 | 30.0.0 / 30.0.0, 30.0.1 | 1.100 (CI 1.100.0) | modeled | The pinned CI compiler. |

A compiler matches by toolchain name or by its released `rustc --version`.
Nightly and beta builds never match.

## Dispositions

- **modeled**: the package's SDK and host versions are the ones the Lean
  models, shim, SDK inventory, native checker and host import catalog
  (`host30.json`) describe.
- **substituted**: a known line without matching semantics. Claims use the
  SDK 30 models. Every requirement and advisory row for the package carries
  `SDK X semantics not modeled; claims use SDK 30.0.0 / host 30.0.1
  (protocol 30) models under the assumption that every SDK and host
  behavior they rely on is unchanged from SDK X / host Y (protocol N).` An
  SDK 30 package with another host version is also substituted.
- **unsupported**: an unknown line, several SDK versions in one package, or no
  SDK. No toolchain is selected, and claims carry an explicit unsupported
  assumption.

The disposition appears in `hybrid.json` (`sdk_semantics`, run assumptions
and each obligation's `sdk_semantics` and `assumptions`), in
`repository.json` and in the `SDK versions` table of `repository.md`. In
strict runs, each endpoint of a non-modeled package lists `SDK X semantics
(substituted)` among its open items, and each claim carries the assumption.

Production host correspondence is outside this mechanism. Every run also
carries the assumption that production host behavior matches the modeled
host.
