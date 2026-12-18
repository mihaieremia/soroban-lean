---
name: replay-setup
version: 1
description: Drafting a native test setup that initializes a contract realistically before a counterexample replay.
stages: [replay_setup]
classes: [replay-setup]
triggers: []
links: [cli/srbl_core/witness_replay.py]
---
## Checks
1. Read the initializer source (`__constructor`, `init`, `initialize`, `setup`, `create`) including `impl Trait for Contract` and multi-file `mod` trees: choose values strictly inside its bounds.
2. Make the target endpoint callable: if it reads flags or configuration set by other endpoints (finalize, unpause, set_oracle), add those calls after the initializer.
3. Fund every account/contract the setup transfers from: mint each token first; declare external sibling contracts under `contracts` when needed.
4. Support full ABI types (`Address`, `bool`, `i/u{32,64,128}`, `I256`/`U256`, `Symbol`, `String`, `Bytes`, `BytesN`, `Option`, `Vec`, `Map`, `#[contracttype]` structs/enums).
5. List tokens in the order the target endpoint indexes storage by token; first tokens bind to the counterexample's token keys.
6. Replays always execute offline in an isolated temp workspace copy with original lockfiles (`--offline`, `RUSTC_WRAPPER=""`), never mutating workspace files.
7. Never call the target endpoint inside setup calls, never invent endpoints, and give every argument typed as the ABI specifies.
## Theorem shapes
- None: the setup is validated by executing it natively; failed setup calls return `not_reached`, never a refutation.
## Counterexample hypotheses
- Initializer rejects zero/equal weights, out-of-range fees, empty vectors, or unfunded accounts.
- Target requires sibling/mock callee contract setup or flag initialization before invocation.
## Output
- Exactly the stage's JSON object: `accounts`, `tokens`, optional `contracts`, `mint`, `transfer`, `calls`, optional `target` and `assertions`. No prose, no extra fields.
