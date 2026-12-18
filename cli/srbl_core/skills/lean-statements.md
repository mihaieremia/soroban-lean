---
name: lean-statements
version: 1
description: Propose stage that drafts Lean 4 statements; how to state a requirement over extracted code so it is exact, non-vacuous and provable or refutable.
stages: [propose]
classes: [lean-statements]
triggers: ["lean 4", "lean statement", "theorem", "signatures.lean", ": prop", "srbl_hole", "{root}"]
links: [cli/srbl_core/scalar.py, cli/srbl_core/map_drafts.py, cli/srbl_core/judge.py, cli/srbl_core/aeneas_module.py, aeneas-bridge/SorobanLeanAeneas/Rounding.lean, aeneas-bridge/SorobanLeanAeneas/OzGuards.lean, aeneas-bridge/SorobanLeanAeneas/CrossContract.lean]
---
## Checks
1. Statement first, independent of the body: `def Name : Prop := ∀ args, {root} args ⦃ r => Rule args r ⦄`; `Rule` uses `.val` arithmetic on `Int`/`Nat`, never the extracted helpers.
2. Quantify every ABI argument with its extracted type (`Std.U32`, `Std.I128`, `soroban_sdk.address.Address`); bind the env as the extraction does.
3. Totality vs domain: a rule that must hold for all inputs has no premise; a bounded rule names its bound explicitly (`x.val + y.val < 2^32`), never a premise that makes the goal trivial.
4. Vacuity: every premise must be satisfiable together; never assume the call succeeds when success is the claim. Prefer `⦃ ⦄` (success and postcondition) over `= ok v → P v` (holds if it fails).
5. Failure claims are equalities: `{root} args = fail .integerOverflow` (or `.divisionByZero`, `.panic`) under the violating condition.
6. Opaque SDK or cross-contract calls: state each assumed result as a premise `call args = ok v →` naming the exact extracted function; the claim is then conditional, say so.
7. Rounding direction is part of the rule: caller receives `IsFloor`, caller owes `IsCeil` (`Rounding`, `RoundingSigned`).
8. Authorization: success implies the guard ran; for OZ guards use `onlyOwner_ok_iff`, `whenNotPaused_ok_iff` shapes (`OzGuards`); cross-contract success or panic: `OkOrPanic` (`CrossContract`).
9. Storage: post-state equations per key plus a frame for other keys (`storageSet_preserves_other_slots`, `set_frame`).
10. One requirement per statement; name it; never mention the proof.
## Theorem shapes
- `∀ (env : Env) (x y : Std.U32), f env x y ⦃ r => r.val = min x.val y.val ⦄` (scalar.py template).
- Refutation is the negation of the frozen proposition at literal witnesses, e.g. `f () ⟨2#32⟩ ⟨1#32⟩ = ok ⟨n#32⟩`.
- Conserved custody: `custodyDelta moves t = Δrecord t` (`Custody`).
## Counterexample hypotheses
- Premise set contradictory (e.g. `x.val < 0` for unsigned): judge flags vacuity.
- Postcondition only on `ok`: a body that always fails satisfies it.
- `Nat` subtraction in the rule silently truncates at 0.
## Output
- Return only the stage JSON; Lean text goes in the field the instruction names; ambiguity → null predicate or open, never a narrower statement.
