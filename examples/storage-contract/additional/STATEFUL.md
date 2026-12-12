# Stateful storage regression

From the repository root, use an installed wheel with cached Cargo and Lake
dependencies and the configured Aeneas bundle.

```bash
run=$(mktemp -d)
SRBL_BIN="$(command -v srbl)" python3 scripts/compat/storage.py --out "$run/storage"
```

The runner regenerates extraction, verifies the original manifest with full
coverage, and checks [standalone statements](Signatures.lean) against all
twelve v1 theorem types. The statements import the extracted module and
bindings independently of the proof. Names of premises and private constants
matter to v1. A type hash alone does not pin the definitions it references.
Inspect the model and evidence alongside the original
[proof](../lean/StorageContractProof.lean). Signatures here still require
independent human review.

[Effects.lean](Effects.lean) imports a freshly compiled copy of that proof.
Lean audits its declarations with the same standard axiom policy.

| Subject | Checked observation |
| --- | --- |
| `get_limit` | The atomic read returns the extracted public result and leaves the entire modeled environment unchanged on every outcome. |
| `set_limit` | The public status equals the result of the atomic core wrapper. A concrete empty writable environment admits a successful write of 17 and a read of 17. A new slot gets the persistent minimum lifetime and an existing slot keeps its original lifetime. |
| `announce_limit` | The public status equals the atomic wrapper result. Success commits the modeled environment with one exact event. The original denial theorem rolls back both state and events. |
| `limit-slot-type` | Starting from an absent LIMIT, folding the three modeled transitions in call order leaves the persistent raw value absent or a u32. The proof uses the original base case and induction over all three preservation theorems. |

The success witness establishes feasibility in the host model. The two
mutating public wrappers return unit and discard the next environment.
Their status equalities do not recover committed state from that return
value. State effects use the extracted cores, explicit SDK bindings and
HostBridge transaction model. No interleaved writes, ledger advancement or
expiry are modeled between calls. The Wasm tests sample read-back and event
behavior. Full SDK correspondence and compiled export proofs remain open.

The runner exercises two omissions in a disposable project. Dropping only
the announcement preservation theorem fails parsing. Removing that endpoint
from the invariant and its theorem from the temporary lock passes parsing
but fails the Wasm inventory check. Other rules still cover the export, so
ordinary endpoint coverage alone would have missed the gap.
