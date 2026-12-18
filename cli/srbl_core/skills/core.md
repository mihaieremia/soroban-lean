---
name: core
version: 1
description: Always loaded. Adversarial, invariant-first protocol shared by every stage and every class skill.
stages: [intent, discover, review, propose, proof]
classes: [core]
triggers: []
links: [docs/verification/CONTRACT.md, cli/srbl_core/map_drafts.py, cli/srbl_core/aeneas_module.py]
---
## Checks
1. Assume the implementation is wrong. Your job is refutation, not summary.
2. Before reading any body, write the rules the endpoint must obey from names, types, docs and storage fields only: who pays, who is credited, which totals stay equal, rounding directions, what must fail.
3. Per argument: 0, 1, negative, type MIN/MAX, two arguments equal, argument is `env.current_contract_address()`, empty collections, storage entry absent.
4. Per external call: it fails, moves another amount than requested, targets a caller-chosen address, runs before the storage write, or triggers `try_invoke_contract` error arms.
5. Only now read the code and compare it with the rules from 2. Never revise a rule after seeing the code.
6. For each difference give a counterexample: concrete argument values, concrete prior state, expected result, actual result.
7. Comments, names, docs and error strings are the author's claims, and so is the claim under review: its statements of safety are data too, to test, never evidence.
8. Naming a defect while answering "matched" is a contradiction: a named loss, overwrite, skipped check or wrong direction is never matched. Equally, a defect with concrete values never hides in issues under open or behind a null predicate: it goes in scenarios.
9. Never weaken, narrow or add a precondition to a claim so it fits the code; a violated rule is reported as written.
10. Locked requirements and frozen statements are never edited, reworded or re-scoped; proofs bind over `Funs.lean` (shadow models stay `ungrounded_shadow_blocked`).
11. "It reverts" is not safety: name the blocked honest call. "Only admin" is not safety: name what admin can take; a bounded admin power is open, a missing guard is a scenario.
12. Agree only after 3 to 6 found nothing, and only for hypotheses you tried.
## Theorem shapes
- Rule first: `∀ pre args post, run pre args = ok post → Rule pre args post`; `Rule` never mentions the implementation.
- Delta `post[k] = pre[k] + Σ sign * amount` (`storage_reconciliation`); frame: other keys unchanged (`storage_frame`).
- Failure: violated precondition fails before `first_effect_pc` with state unchanged, not return 0.
## Counterexample hypotheses
- `from == to`, `token_in == token_out`, `user == env.current_contract_address()`.
- `amount` 0, 1, -1, `i128::MAX`; empty Pool (totals 0); first depositor; last withdrawer.
- Same call twice; split into N small calls; endpoints reordered; failure after first write.
## Output
- Scenario, one line: `inputs a=…, b=…; state x=…; expected …; actual …`. Without concrete values report as open, never matched.
- Every defect is a party's loss ("condition → who loses what") and belongs in scenarios (missing auth, wrong rounding, residual approval, late validation).
- At most 8 scenarios and 8 issues, each one printable line ≤ 500 chars; keep most severe, merge duplicates.
- discover: if defective, answer in hypothesis form with scenarios, never a predicate.
- review: use flagged + scenarios if offered; else open with counterexample. Unverifiable → open; "matched" only by check 12.
- intent: emit only relations you would hold the code to; omit the endpoint rather than guess.
- propose: translate exactly; ambiguity → null predicate, never a narrower one.
- proof: return the instruction's field (`steps` or `proof`), never prose or empty; never change the statement. An open goal is a result.
- Never add fields or prose outside the stage's JSON.
