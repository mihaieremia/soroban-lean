import Machine

namespace IncrementExport

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable {σ : Type}

def commit (s : Ledger σ) (v : Word) : Ledger σ :=
  ⟨some v, extend s.instanceTTL, extend s.codeTTL, s.other⟩

def readable (d : Option Host) := d = none ∨ d = some .put ∨ d = some .ttl

theorem check_tag (d : Option Host) (hd : readable d) (v : Word) (s : Ledger σ) :
    test d ⟨{s with counter := some v}, 0, []⟩ program.checkTag =
      .ok ((v &&& 255) != 4, ⟨{s with counter := some v}, v, []⟩) := by
  rcases hd with rfl | rfl | rfl <;> rfl

theorem check_max (d : Option Host) (v : Word) (s : Ledger σ) :
    test d ⟨s,v,[]⟩ program.checkMax =
      .ok ((v >>> 32) == 4294967295, ⟨s, v >>> 32, []⟩) := by rfl

theorem finish (n : Word) (s : Ledger σ) :
    let r := (n <<< 32) + 4294967300
    steps none 16 ⟨s,n,[]⟩ program.finish = .ok ⟨commit s r,r,[.i64 r]⟩ := by rfl

theorem packed (x : BitVec 32) : (encode x).toNat = x.toNat * 2^32 + 4 := by
  rw [encode, BitVec.toNat_ofNat]
  have h := x.isLt
  omega

theorem tag_ok (x : BitVec 32) : ((encode x &&& 255) != 4) = false := by
  have tag : encode x &&& 255 = 4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, packed]
    change (x.toNat * 2^32 + 4) &&& (2^8 - 1) = 4
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [tag]
  rfl

theorem unpack (x : BitVec 32) : (encode x >>> 32).toNat = x.toNat := by
  rw [BitVec.toNat_ushiftRight, packed, Nat.shiftRight_eq_div_pow]
  omega

theorem fits (x : BitVec 32) (h : x ≠ 0xffffffff) :
    ((encode x >>> 32) == 4294967295) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro eq
  apply h
  apply BitVec.eq_of_toNat_eq
  rw [← unpack x, eq]
  rfl

theorem arithmetic (x : BitVec 32) :
    ((encode x >>> 32) <<< 32) + 4294967300 = encode (x + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, unpack, Nat.shiftLeft_eq,
      packed, BitVec.toNat_add]
  have h := x.isLt
  simp
  omega

theorem take_if (p : Program) (d : Option Host) (s : Ledger σ) (v n : Word)
    (hp : test d {ledger := s} p.has = .ok (true, {ledger := s}))
    (ht : test d {ledger := s} p.checkTag = .ok (false, ⟨s,v,[]⟩))
    (hm : test d ⟨s,v,[]⟩ p.checkMax = .ok (false, ⟨s,n,[]⟩)) :
    prepare d p s = .ok ⟨s,n,[]⟩ := by
  simp only [prepare, hp, Except.bind, Bind.bind, ht, hm, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

theorem skip_if (p : Program) (d : Option Host) (s : Ledger σ)
    (hp : test d {ledger := s} p.has = .ok (false, {ledger := s})) :
    prepare d p s = .ok ⟨s,0,[]⟩ := by
  simp only [prepare, hp, Except.bind, Bind.bind, Bool.not_false, ite_true]
  rfl

theorem returned (bytes : FeeExport.Bytes) (p : Program) (d : Option Host) (s : Ledger σ)
    (n v : Word) (hd : decode bytes = some p)
    (hp : prepare d p s = .ok ⟨s,n,[]⟩)
    (hf : steps d 16 ⟨s,n,[]⟩ p.finish = .ok ⟨commit s v,v,[.i64 v]⟩) :
    invoke bytes d s = some (.ok v, commit s v) := by
  simp only [invoke, hd, execute, Except.bind, Bind.bind, hp, hf, Option.bind]
  rfl

theorem absent (i c : Nat) (a : σ) :
    invoke pinned none ⟨none,i,c,a⟩ = some (.ok (encode 1), commit ⟨none,i,c,a⟩ (encode 1)) := by
  apply returned _ _ _ _ 0 _ decoded
  · apply skip_if
    rfl
  · exact finish 0 _

theorem prepare_ok (d : Option Host) (hd : readable d) (x : BitVec 32) (h : x ≠ 0xffffffff) (i c : Nat) (a : σ) :
    let s : Ledger σ := ⟨some (encode x),i,c,a⟩
    prepare d program s = .ok ⟨s,encode x >>> 32,[]⟩ := by
  intro s
  apply take_if _ _ _ (encode x)
  · rcases hd with rfl | rfl | rfl <;> rfl
  · have ht := check_tag d hd (encode x) s
    rw [tag_ok] at ht
    exact ht
  · have hm := check_max d (encode x) s
    rw [fits _ h] at hm
    exact hm

theorem present (x : BitVec 32) (h : x ≠ 0xffffffff) (i c : Nat) (a : σ) :
    let s : Ledger σ := ⟨some (encode x),i,c,a⟩
    invoke pinned none s = some (.ok (encode (x + 1)), commit s (encode (x + 1))) := by
  intro s
  apply returned _ _ _ _ _ _ decoded (prepare_ok none (Or.inl rfl) x h i c a)
  have hf := finish (encode x >>> 32) s
  dsimp only at hf
  rw [arithmetic] at hf
  exact hf

theorem wrong_tag (p : Program) (s : Ledger σ) (v : Word)
    (hp : test none {ledger := s} p.has = .ok (true, {ledger := s}))
    (ht : test none {ledger := s} p.checkTag = .ok (true, ⟨s,v,[]⟩)) :
    prepare none p s = .error .trap := by
  simp only [prepare, hp, Except.bind, Bind.bind, ht, Bool.not_true, Bool.false_eq_true,
    ite_false, ite_true]
  rfl

theorem max_value (p : Program) (s : Ledger σ) (v n : Word)
    (hp : test none {ledger := s} p.has = .ok (true, {ledger := s}))
    (ht : test none {ledger := s} p.checkTag = .ok (false, ⟨s,v,[]⟩))
    (hm : test none ⟨s,v,[]⟩ p.checkMax = .ok (true, ⟨s,n,[]⟩)) :
    prepare none p s = .error .trap := by
  simp only [prepare, hp, Except.bind, Bind.bind, ht, hm, Bool.not_true, Bool.false_eq_true,
    ite_false, ite_true]
  rfl

theorem abort_early (bytes : FeeExport.Bytes) (p : Program) (s : Ledger σ)
    (d : Option Host) (e : Fault) (he : e ≠ .unsupported) (hd : decode bytes = some p)
    (hp : prepare d p s = .error e) :
    invoke bytes d s = some (.error e, s) := by
  simp only [invoke, hd, execute, Except.bind, Bind.bind, hp, Option.bind]

theorem abort_late (bytes : FeeExport.Bytes) (p : Program) (s : Ledger σ)
    (d : Host) (n : Word) (hd : decode bytes = some p)
    (hp : prepare (some d) p s = .ok ⟨s,n,[]⟩)
    (hf : steps (some d) 16 ⟨s,n,[]⟩ p.finish = .error (.denied d)) :
    invoke bytes (some d) s = some (.error (.denied d), s) := by
  simp only [invoke, hd, execute, Except.bind, Bind.bind, hp, hf, Option.bind]

theorem malformed (v : Word) (bad : v &&& 255 ≠ 4) (i c : Nat) (a : σ) :
    let s : Ledger σ := ⟨some v,i,c,a⟩
    invoke pinned none s = some (.error .trap, s) := by
  intro s
  apply abort_early _ _ _ _ _ (by intro h; cases h) decoded
  apply wrong_tag _ _ v
  · rfl
  · have ht := check_tag none (Or.inl rfl) v s
    rw [show (v &&& 255 != 4) = true by simp; exact bad] at ht
    exact ht

theorem overflow (i c : Nat) (a : σ) :
    let s : Ledger σ := ⟨some (encode 0xffffffff),i,c,a⟩
    invoke pinned none s = some (.error .trap, s) := by
  intro s
  apply abort_early _ _ _ _ _ (by intro h; cases h) decoded
  apply max_value _ _ (encode 0xffffffff) 4294967295
  · rfl
  · rfl
  · have hm := check_max none (encode 0xffffffff) s
    have hu : encode 0xffffffff >>> 32 = 4294967295 := by
      apply BitVec.eq_of_toNat_eq
      rw [unpack]
      rfl
    rw [hu] at hm
    exact hm

theorem denied_has (s : Ledger σ) :
    invoke pinned (some .has) s = some (.error (.denied .has), s) := by
  apply abort_early _ _ _ _ _ (by intro h; cases h) decoded
  rfl

theorem denied_get (v : Word) (i c : Nat) (a : σ) :
    let s : Ledger σ := ⟨some v,i,c,a⟩
    invoke pinned (some .get) s = some (.error (.denied .get), s) := by
  intro s
  apply abort_early _ _ _ _ _ (by intro h; cases h) decoded
  rfl

theorem denied_write_or_ttl (d : Host) (denied : d = .put ∨ d = .ttl)
    (before : Option (BitVec 32)) (fits : before.getD 0 ≠ 0xffffffff) (i c : Nat) (a : σ) :
    let s : Ledger σ := ⟨before.map encode,i,c,a⟩
    invoke pinned (some d) s = some (.error (.denied d), s) := by
  intro s
  have hd : readable (some d) := by rcases denied with rfl | rfl <;> simp [readable]
  have early : ∃ n : Word, prepare (some d) program s = .ok ⟨s,n,[]⟩ := by
    cases before with
    | none =>
      refine ⟨0, skip_if _ _ _ ?_⟩
      rcases denied with rfl | rfl <;> rfl
    | some x => exact ⟨_, prepare_ok _ hd x fits i c a⟩
  obtain ⟨n,h⟩ := early
  apply abort_late _ _ _ _ n decoded h
  rcases denied with rfl | rfl <;> rfl

/-- The state parameter can include unrelated storage, events, and the fresh
    module memory. The interpreter supports no memory-mutating instructions. -/
theorem increment_export_observation (before : Option (BitVec 32)) (i c : Nat) (a : σ)
    (room : (before.getD 0).toNat < 4294967295) :
    ∃ (result : BitVec 32) (after : Ledger σ),
      invoke pinned none ⟨before.map encode,i,c,a⟩ = some (.ok (encode result), after) ∧
      result.toNat = (before.getD 0).toNat + 1 ∧ after.counter = some (encode result) ∧
      after.instanceTTL = (if i ≤ 50 then 100 else i) ∧
      after.codeTTL = (if c ≤ 50 then 100 else c) ∧ after.other = a := by
  cases before with
  | none => exact ⟨1, _, absent i c a, rfl, rfl, rfl, rfl, rfl⟩
  | some x =>
    change x.toNat < 4294967295 at room
    have fits : x ≠ 0xffffffff := by
      intro h
      rw [h] at room
      exact (Nat.lt_irrefl _) room
    refine ⟨x + 1, _, present x fits i c a, ?_, rfl, rfl, rfl, rfl⟩
    change (x + 1).toNat = x.toNat + 1
    rw [BitVec.toNat_add]
    simp
    omega

theorem concrete_witness :
    invoke pinned none ⟨none,50,51,()⟩ = some (.ok (encode 1), ⟨some (encode 1),100,51,()⟩) :=
  absent 50 51 ()

end IncrementExport

#emit_soroban_theorem_type IncrementExport.increment_export_observation
#emit_soroban_theorem_type IncrementExport.concrete_witness
#emit_soroban_theorem_type IncrementExport.overflow
#emit_soroban_theorem_type IncrementExport.malformed
#emit_soroban_theorem_type IncrementExport.denied_has
#emit_soroban_theorem_type IncrementExport.denied_get
#emit_soroban_theorem_type IncrementExport.denied_write_or_ttl

#assert_module_standard_axioms
