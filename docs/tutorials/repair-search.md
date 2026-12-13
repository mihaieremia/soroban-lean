# Repair a Lean proof from compiler feedback

`srbl prove --auto` tries a built-in proof first. When Lean leaves a goal,
the next attempt can use its shape to choose a different proof. The search
runs offline in a trusted project. It needs no agent credentials.

## Prove that a capped request has a remainder

Start in the quota consumer directory created by the
[custom property tutorial](formal-spec.md). The following additional rule
says the call succeeds and adding a natural remainder to the allowance
restores the original demand. It rules out an allowance larger than demand.
An implementation returning zero could still satisfy the rule.

```bash
set -eu
cat >formal/Remainder.lean <<'LEAN'
import ContractAeneas
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std Result

def QuotaLaw.remainder : Prop :=
  ∀ (env : soroban_sdk_aeneas_shim.Env) (demand limit : Std.U32),
    quota_policy_srbl_audit.Quota.allowed env demand limit ⦃ r =>
      ∃ d : Nat, demand.val = r.val + d ⦄
LEAN

jq '.goals[0] |= (
  .statement="Capping succeeds and leaves a natural remainder that restores the original demand when added to the result." |
  .id="quota-remainder" | .source="formal/Remainder.lean#QuotaLaw.remainder" |
  .observations=["allowance"] | .failure="The call must succeed."
)' formal/goals.json >formal/rem-goals.json
jq --slurpfile goals formal/rem-goals.json '
  .proof="formal/RemainderProof.lean" |
  .properties=[$goals[0].goals[0] |
    {id,kind,endpoints,statement,theorem:"QuotaLaw.remainder"}]
' unlocked.json >remainder.json
srbl prove --auto --manifest remainder.json --property quota-remainder \
  --inventory extracted/rust-inventory.json --signatures formal/Remainder.lean \
  --out rem-proof --json >rem-proof.json
jq '.attempts' rem-proof.json
```

With the pinned toolchain the first attempt stops at an existential goal.
Read `rem-proof/attempt-1.log` to see the branch where demand exceeds the
limit. The next strategy, `additive-witness`, uses
`Nat.exists_eq_add_of_le` to reduce existence to an inequality. Lean checks
the proof and the CLI compares the elaborated theorem type with the
independently elaborated proposition.

## Qualify the result

The candidate stays in the output directory. Register it separately from
the original stability proof and run two fresh checks.

```bash
cp rem-proof/candidate.lean formal/RemainderProof.lean
srbl statements --manifest remainder.json --signatures formal/Remainder.lean \
  --formal-goals formal/rem-goals.json --inventory extracted/rust-inventory.json \
  --out rem-lock
jq '.statement_lock="rem-lock/theorems.lock.json"' remainder.json >rem-locked.json
srbl qualify --manifest rem-locked.json --goals formal/rem-goals.json \
  --signatures formal/Remainder.lean --formal-spec rem-lock/formal-spec.json \
  --out rem-qualified --json >rem-qualified.json
jq '{status,sha256,runs}' rem-qualified.json
```

## Search limits

The default is two attempts. Use `--attempts 5` for the maximum. Repeated
diagnostics skip tactics already tried. Additional choices include
monotonicity, polynomial normalization, nonlinear arithmetic and case
analysis. For repeated Result transitions the search can introduce a
local induction lemma and prove preservation for any number of steps.
Other strategies cover fixed points and natural number division and
remainders. If Lean emits no recognized goal, search continues through the
remaining built-in strategies. Only fixed tactics and validated extraction
names enter these retries. Diagnostic text cannot supply Lean commands.
External candidates and provider replies still use the restricted grammar.

An exhausted search stays open. It gives no evidence that the proposition
is false. The qualification receipt concerns this proposition in the
extracted model, under its assumptions. The Wasm tests cover sampled calls.
