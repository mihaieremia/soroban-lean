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
1. Read the initializer source first: list every check it makes (bounds on weights, fees, decimals, lengths, sums, minimum balances) and choose values strictly inside them.
2. Make the target endpoint callable: if it reads flags or configuration set by other endpoints (finalize, public swap, unpause, set price), add those calls after the initializer.
3. Fund every account the initializer or a call transfers from: mint each token to it first, at least the amount transferred.
4. Use realistic magnitudes for the contract's fixed-point scale (if amounts are scaled by 10^7 or 10^18, use scaled values), not 0 or 1.
5. List tokens in the order the target endpoint indexes its storage by token; the first tokens are bound to the counterexample's token keys.
6. Never call the target endpoint, never invent endpoints, and give every argument of every call, typed as the ABI says.
7. The setup must be honest: a configuration a real deployer would use. Do not pick values that disable checks the target relies on.
## Theorem shapes
- None: the setup is validated by executing it; a failing call makes the replay not reached, never a refutation.
## Counterexample hypotheses
- Initializer rejects zero or equal weights, fees above a cap, too few tokens, unfunded controller.
- Target guarded by a flag that only another endpoint sets.
## Output
- Exactly the stage's JSON object: accounts, tokens, mint, calls. No prose, no extra fields.
