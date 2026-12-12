# Increment export under a restricted protocol 30 model

For the [locked Stellar example](../../../benchmarks/panel.lock.json), a
fresh invocation of `increment()` succeeds when the live instance has no
COUNTER or a canonical u32 below its maximum and the four host operations
are available. The returned Soroban value and committed slot both encode
the successor, counting absence as zero. The instance and code lifetimes
are each extended to 100 remaining ledgers when at most 50 remain. The
rest of the modeled application state is unchanged.

This is a direct artifact proof. It makes no claim that the compiler,
production host or a deployed instance implements the model. Review remains
required. See the [separate extracted-source check](../../../benchmarks/external/increment/README.md)
for the source result and sampled Wasm observations.

## Recheck

Supply the optimized artifact from a fresh [panel build](../../../benchmarks/registry/README.md).
The runner accepts only SHA-256
`4612d5cbaa351e391f8a7a0ceb192e2c82fb0da3173e552a38ebd98530fa5047`.
The unoptimized inventory artifact has a different digest.

```bash
panel=.srbl/panel/frozen
wasm="$panel/stellar-increment/source/increment/target/wasm32v1-none/release/soroban_increment_contract.wasm"
python3 experiments/wasm/increment/recheck.py "$wasm" --out "$(mktemp -d)/check"
```

With the [pinned tools](certificate.json) installed locally, this check
needs no Cargo, Lake cache, network, agent or provider. It copies the supplied
bytes and locked sources to a fresh directory, validates the module with
wasm-tools, runs Lean, audits all local declarations and checks the seven
emitted statement digests. Keep `report.json` and `lean.log`. Exit 3 means
incomplete. Changes to the artifact, host semantics or expected statements
require a separately reviewed certificate. The certificate and verifier
themselves must come from a trusted checkout. A digest alone grants no
approval.

## Execution and trust boundary

[Machine.lean](Machine.lean) reads the supplied file. The rechecker stages
the section parser from [FeeModule.lean](../FeeModule.lean) unchanged so no
fee artifact needs to be loaded. Lean proves that parsing the entire module
resolves the four imports below and the no-argument export at function
index 4. The ABI returns one i64 with u32 tag 4 in the low word and the
value in the high word. The only local is i64, initially zero. There are
16 memory pages and one immutable global. No supported instruction accesses
either. Other custom metadata is skipped after checking the environment
version.

The decoder recognizes two nested void blocks and an if with no else. Both
branch depths target unreachable instructions. The straight-line segments
come from byte slices checked against the decoder. Stack steps handle the
actual i64 constants, comparisons, bit operations, addition, local variable,
calls and drops. Only nonnegative signed LEB immediates of at most seven
bytes are supported. Each segment has a fixed depth budget of 16. Exhaustion,
unsupported operations and bad stack shapes give no claim. The success
theorem establishes that the budget suffices for the stated inputs.

| Import | Restricted meaning |
| --- | --- |
| `l.0` | Test presence of the packed short symbol COUNTER in instance storage, durability 2. |
| `l.1` | Read its raw value on the present branch. |
| `l._` | Tentatively write the supplied value to the same slot and return void. |
| `l.8` | Consume canonical u32 threshold 50 and target 100, updating instance and direct Wasm code TTL independently. |

These assignments follow the pinned soroban-env-common 30.0.1 import table
and tag definitions. The TTL model assumes a live instance, direct Wasm
code, no ledger advancement, and sufficient horizon without overflow or
clamping. It excludes shared code references and other executable types.
The host model can deny one selected import when reached. It abstracts
resource sufficiency, access checks, fees, diagnostics and resource charging.
Only application state participates in rollback.

[Goal.lean](Goal.lean) proves success for absence and presence, an explicit
success witness, traps for a wrong low tag or the maximum canonical u32,
and rollback for a denied presence check, denied read of a present value,
denied write or denied TTL extension after a tentative write. Values with
tag 4 and nonzero reserved bits are outside the canonical input domain.
The witness exercises both sides of the TTL threshold. Lean also checks
that changing the import, export or a branch depth prevents the expected
decode.

The specialized machine and proof use 193 and 239 Lean lines respectively.
A local clean replay took 7.64 seconds with Lean 4.36.0-rc2 and wasm-tools
1.263.0. A new export needs its own supported layout, import interpretation,
domain, result and failure proofs, and matching artifact and statement pins.
