---
name: lean-proof
version: 1
description: Proof stage over a frozen statement about extracted code; how to close it with Lean tactics, or leave it open honestly.
stages: [proof]
classes: [lean-proof]
triggers: []
links: [cli/srbl_core/proof_repair.py, cli/srbl_core/freeform_proof.py, cli/srbl_core/aeneas_module.py, cli/srbl_core/agents.py, aeneas-bridge/SorobanLeanAeneas/Rounding.lean, aeneas-bridge/SorobanLeanAeneas/RoundingSigned.lean]
---
## Checks
1. The statement is frozen. Prove exactly it: never restate, weaken, add premises or declarations. If it is false, keep the claim open: no proof is the correct answer.
2. Read the goal first: count binders and premises, then `intro` them all with the names the statement uses (`intro host e «from» x h0 h1`). Premise order = arrow order.
3. Unfold only the endpoint the conclusion names (`simp only [bind_ok, Ns.method, h0, h1]`), then helpers it calls if goals remain. Premises `g x = ok y` rewrite opaque calls away.
4. After rewriting, a conclusion `= <same do-block>` closes by `rfl`; `Option.elim v ..` and `match` need `cases v <;> rfl` or `split`.
5. WP goals `f x ⦃ r => P r ⦄`: `unfold f`, `split` on branches, `simp [WP.spec_ok, WP.uncurry']`, then `scalar_tac` or `omega` on `.val` facts. `step` (successor of the deprecated `progress`) applies `@[step]` specs to the next bind.
6. Reducer that works on most extracted bodies: `repeat' first | split | simp only [bind_ok, WP.spec_ok, WP.uncurry'] | step`.
7. Arithmetic left over: `omega` (linear Nat/Int), `scalar_tac` (scalar bounds, knows `.val` ranges), `nlinarith`/`ring` (products), `Int.ediv`/`Nat.div` lemmas for division; `simp_all` before them to use hypotheses.
8. Overflow goals: `UScalar.tryMk`/`check_bounds` unfold to `dite`; prove the bound with `omega` from `cMax` literals.
9. State facts locally: `have hb : a.val ≤ b.val := by scalar_tac` inside the proof; no top-level lemma.
10. Use only names the packet shows or the imports provide; guessing a lemma name wastes the attempt. Prefer tactics over named lemmas.
11. Read the Lean error: `unsolved goals` shows the residual goal, fix that step; `unknown identifier` means the name is not in scope; `motive is not type correct` means `rw` hit a dependent term, use `simp only`.
12. Keep proofs short and deterministic; avoid `decide` on large values and unbounded `repeat` without `first`.
## Theorem shapes
- Conditional projection: `intro ... h0 .. hn` then `simp only [bind_ok, method, helper, h0, .., hn]` (`aeneas_module` `[<Ns>SDK]` binder).
- Floor/ceil quotient: `IsFloor n d q` via `ediv_isFloor`; signed `floorDivSigned_isFloorSigned`; mul-div `I128FixedPoint.mul_div_floor_spec` (bridge import only).
- Map draft: `simp only [step, upd]; repeat' split; all_goals (try simp_all) <;> (try omega)`.
## Counterexample hypotheses
- A conclusion `= ok v` while a checked op can overflow and no premise bounds it: false; leave open.
- `cases` on a premise yielding `none` where the code unwraps: the goal may need `contradiction`.
## Output
- Return the stage JSON only: tactic keys in `steps` when the instruction lists keys; tactic text in `proof` for free-form requests.
- A failed attempt is fine: change the failing step using the diagnostic instead of resubmitting the same body.
