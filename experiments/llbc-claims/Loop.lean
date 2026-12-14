import Aeneas
open Aeneas Aeneas.Std Result Aeneas.Data.Coinductive Lean.Order

namespace DB
unseal Result in
/-- The Rust effects with failure allowed: partial correctness that also tolerates panics. -/
@[reducible] def failWP : EffectWP RustEffect where
  State := Unit
  wp effect _ _ := match effect with | .fail _ => True

instance : EffectWP.Monotonic failWP where
  wp_monotonic := by intro e; cases e; intros; trivial

instance : EffectWP.Conjunctive failWP where
  wp_conj := by intro e; cases e; intros; trivial

unseal Result in
def okSpec {α} (m : Result α) (p : α → Prop) : Prop := DWLP failWP m (fun v _ => p v) ()

unseal Result in
theorem okSpec_ok {α} {x : α} {p : α → Prop} : okSpec (ok x) p ↔ p x := DWLP.ret_iff

unseal Result in
theorem okSpec_of_eq {α} {m : Result α} {p : α → Prop} {r : α} (h : okSpec m p) (he : m = ok r) : p r := by
  subst he; exact okSpec_ok.mp h

unseal Result in
theorem okSpec_of {α} {m : Result α} {p : α → Prop} (h : ∀ r, m = ok r → p r) : okSpec m p := by
  unfold okSpec
  cases m using Result.cases with
  | ret r => exact DWLP.ret_iff.mpr (h r rfl)
  | vis e k => cases e; exact DWLP.vis (by trivial)
  | div => exact DWLP.div

unseal Result in
theorem okSpec_bind {α β} {m : Result α} {k : α → Result β} {pm : α → Prop} {pk : β → Prop}
    (hm : okSpec m pm) (hk : ∀ x, pm x → okSpec (k x) pk) : okSpec (Std.bind m k) pk :=
  DWLP.bind (k := k) hm fun v _ => hk v

unseal Result in
theorem okSpec_admissible {α} (p : α → Prop) : admissible (fun m : Result α => okSpec m p) :=
  DWLP.admissible failWP (fun v _ => p v) ()


/-- A successful loop ends in a state reached through invariant-preserving iterations. -/
theorem loop_ok_inv {α β} (body : α → Result (ControlFlow α β)) (inv : α → Prop) (post : β → Prop)
    (hb : ∀ x r, inv x → body x = ok r →
      match r with | .cont x' => inv x' | .done y => post y)
    {x : α} (hx : inv x) {r : β} (h : loop body x = ok r) : post r := by
  have key : ∀ x, inv x → okSpec (loop body x) post := by
    refine loop.fixpoint_induct body (motive := fun f => ∀ x, inv x → okSpec (f x) post) ?_ ?_
    · exact admissible_pi _ fun x => admissible_pi _ fun _ =>
        admissible_apply (fun _ m => okSpec m post) x (okSpec_admissible post)
    · intro f ih x hx
      refine okSpec_bind (pm := fun r => match r with | .cont x' => inv x' | .done y => post y)
        (okSpec_of fun r hr => hb x r hx hr) ?_
      intro r hr
      cases r with
      | cont x' => exact ih x' hr
      | done y => exact okSpec_ok.mpr hr
  exact okSpec_of_eq (key x hx) h
end DB
#print axioms DB.loop_ok_inv
