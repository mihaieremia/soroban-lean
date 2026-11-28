import SorobanLean.Host.RuntimeVal

namespace SorobanLean.Host.ValueOrder

attribute [local instance] lexOrd

/-- Stellar XDR `ScValType` discriminants for the values represented by `RuntimeVal`. -/
def typeRank : RuntimeVal → Nat
  | .bool _ => 0
  | .void => 1
  | .error _ => 2
  | .u32 _ => 3
  | .i32 _ => 4
  | .u64 _ => 5
  | .i64 _ => 6
  | .timepoint _ => 7
  | .duration _ => 8
  | .int128 .unsigned _ => 9
  | .int128 .signed _ => 10
  | .int256 .unsigned _ => 11
  | .int256 .signed _ => 12
  | .bytes _ => 13
  | .string _ => 14
  | .symbol _ => 15
  | .vector _ => 16
  | .map _ => 17
  | .address _ | .contractAddress _ | .muxedAccount .. | .muxedContract .. => 18
  | .executableTag _ => 22

/-- Lexicographic comparison of pairs compares each key before its value. -/
def flattenMap : List (RuntimeVal × RuntimeVal) → List RuntimeVal
  | [] => []
  | (key, value) :: rest => key :: value :: flattenMap rest

@[simp] theorem sizeOf_flattenMap (entries : List (RuntimeVal × RuntimeVal)) :
    sizeOf (flattenMap entries) = sizeOf entries := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    cases entry
    simp [flattenMap, ih]
    omega

theorem flattenMap_inj (a b : List (RuntimeVal × RuntimeVal)) :
    flattenMap a = flattenMap b ↔ a = b := by
  induction a generalizing b <;> cases b
  · simp
  · rename_i head tail
    cases head
    simp [flattenMap]
  · rename_i head rest ih
    cases head
    simp [flattenMap]
  · rename_i head tail ih other rest
    cases head
    cases other
    simp [flattenMap, ih, and_assoc]

mutual
  /-- The decoded value order from the Protocol 30 host's `Compare<Val>`.
  This model starts after value decoding and omits budget and depth charges. -/
  def compareValues (a b : RuntimeVal) : Ordering :=
    match a, b with
    | .void, .void => .eq
    | .bool a, .bool b => compare a b
    | .error a, .error b => compare [a.kind, a.code] [b.kind, b.code]
    | .u32 a, .u32 b => compare a b
    | .i32 a, .i32 b => compare a.toInt b.toInt
    | .u64 a, .u64 b => compare a b
    | .i64 a, .i64 b => compare a.toInt b.toInt
    | .timepoint a, .timepoint b => compare a b
    | .duration a, .duration b => compare a b
    | .int128 .unsigned a, .int128 .unsigned b => compare a b
    | .int128 .signed a, .int128 .signed b => compare a.toInt b.toInt
    | .int256 .unsigned a, .int256 .unsigned b => compare a b
    | .int256 .signed a, .int256 .signed b => compare a.toInt b.toInt
    | .bytes a, .bytes b => compare a b
    | .string a, .string b => compare a b
    | .symbol a, .symbol b => compare a b
    | .executableTag a, .executableTag b => compare a b
    | .vector a, .vector b => compareVector a b
    | .map a, .map b => compareVector (flattenMap a) (flattenMap b)
    | .address a, .address b => compare a b
    | .contractAddress a, .contractAddress b => compare a b
    | .address _, .contractAddress _ => .lt
    | .contractAddress _, .address _ => .gt
    -- The native XDR structs compare the unsigned ID before the key or hash.
    | .muxedAccount a i, .muxedAccount b j
    | .muxedContract a i, .muxedContract b j => compare (i, a) (j, b)
    | .address _, .muxedAccount ..
    | .address _, .muxedContract ..
    | .contractAddress _, .muxedAccount ..
    | .contractAddress _, .muxedContract ..
    | .muxedAccount .., .muxedContract .. => .lt
    | .muxedAccount .., .address _
    | .muxedContract .., .address _
    | .muxedAccount .., .contractAddress _
    | .muxedContract .., .contractAddress _
    | .muxedContract .., .muxedAccount .. => .gt
    | a, b => compare (typeRank a) (typeRank b)
  termination_by sizeOf a
  decreasing_by all_goals (simp_wf <;> omega)

  /-- Compare vector elements in sequence, with a proper prefix ordered before its extension. -/
  def compareVector (a b : List RuntimeVal) : Ordering :=
    match a, b with
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | x :: xs, y :: ys => (compareValues x y).then (compareVector xs ys)
  termination_by sizeOf a
  decreasing_by all_goals (simp_wf <;> omega)
end

mutual
  theorem compareValues_eq_iff (a b : RuntimeVal) : compareValues a b = .eq ↔ a = b := by
    cases a <;> cases b
    case vector.vector a b =>
      simpa only [compareValues, RuntimeVal.vector.injEq] using compareVector_eq_iff a b
    case error.error a b =>
      cases a
      cases b
      simp [compareValues]
    case map.map a b =>
      simpa only [compareValues, RuntimeVal.map.injEq, flattenMap_inj] using
        compareVector_eq_iff (flattenMap a) (flattenMap b)
    case muxedAccount.muxedAccount a i b j =>
      simp [compareValues, and_comm]
    case muxedContract.muxedContract a i b j =>
      simp [compareValues, and_comm]
    all_goals try cases ‹IntSign›
    all_goals try cases ‹IntSign›
    all_goals
      simp [compareValues, typeRank, BitVec.toInt_inj]
  termination_by sizeOf a
  decreasing_by all_goals (simp_wf <;> omega)

  theorem compareVector_eq_iff (a b : List RuntimeVal) : compareVector a b = .eq ↔ a = b := by
    cases a <;> cases b <;> try simp [compareVector]
    case cons.cons x xs y ys =>
      have headEq := compareValues_eq_iff x y
      have tailEq := compareVector_eq_iff xs ys
      cases head : compareValues x y <;> simp_all
  termination_by sizeOf a
  decreasing_by all_goals (simp_wf <;> omega)
end

@[simp] theorem compareValues_self (value : RuntimeVal) : compareValues value value = .eq :=
  (compareValues_eq_iff value value).2 rfl

theorem compareValues_of_rank_ne (a b : RuntimeVal) (different : typeRank a ≠ typeRank b) :
    compareValues a b = compare (typeRank a) (typeRank b) := by
  cases a <;> cases b
  all_goals try cases ‹IntSign›
  all_goals try cases ‹IntSign›
  all_goals simp [typeRank] at different
  all_goals simp [compareValues]

theorem compareValues_lt_of_rank_lt (a b : RuntimeVal) (increasing : typeRank a < typeRank b) :
    compareValues a b = .lt := by
  rw [compareValues_of_rank_ne a b (Nat.ne_of_lt increasing)]
  exact Nat.compare_eq_lt.2 increasing

theorem compareValues_bytes (a b : ByteArray) :
    compareValues (.bytes a) (.bytes b) = compare a.data.toList b.data.toList := by
  rw [compareValues, ← ByteArray.compare_data_data, Array.compare_eq_compare_toList]

theorem compareValues_string (a b : ByteArray) :
    compareValues (.string a) (.string b) = compare a.data.toList b.data.toList := by
  rw [compareValues, ← ByteArray.compare_data_data, Array.compare_eq_compare_toList]

theorem compareValues_symbol (a b : ByteArray) :
    compareValues (.symbol a) (.symbol b) = compare a.data.toList b.data.toList := by
  rw [compareValues, ← ByteArray.compare_data_data, Array.compare_eq_compare_toList]

theorem compareValues_executableTag (a b : ByteArray) :
    compareValues (.executableTag a) (.executableTag b) = compare a.data.toList b.data.toList := by
  rw [compareValues, ← ByteArray.compare_data_data, Array.compare_eq_compare_toList]

theorem compareValues_map (a b : List (RuntimeVal × RuntimeVal)) :
    compareValues (.map a) (.map b) = compareVector (flattenMap a) (flattenMap b) := by
  rw [compareValues]

theorem compareValues_account_contract (account contract : BitVec 256) :
    compareValues (.address account) (.contractAddress contract) = .lt := by
  rw [compareValues]

theorem compareValues_muxed_account (a b : BitVec 256) (i j : BitVec 64) :
    compareValues (.muxedAccount a i) (.muxedAccount b j) = compare (i, a) (j, b) := by
  rw [compareValues]

theorem compareValues_muxed_contract (a b : BitVec 256) (i j : BitVec 64) :
    compareValues (.muxedContract a i) (.muxedContract b j) = compare (i, a) (j, b) := by
  rw [compareValues]

mutual
  theorem compareValues_swap (a b : RuntimeVal) :
      (compareValues a b).swap = compareValues b a := by
    cases a <;> cases b
    case vector.vector a b =>
      simpa only [compareValues] using compareVector_swap a b
    case map.map a b =>
      simpa only [compareValues] using compareVector_swap (flattenMap a) (flattenMap b)
    all_goals try cases ‹IntSign›
    all_goals try cases ‹IntSign›
    all_goals simp only [compareValues, typeRank, Ordering.swap_lt, Ordering.swap_eq, Ordering.swap_gt]
    all_goals try rfl
    all_goals exact Std.OrientedOrd.eq_swap.symm
  termination_by sizeOf a
  decreasing_by all_goals (simp_wf <;> omega)

  theorem compareVector_swap (a b : List RuntimeVal) :
      (compareVector a b).swap = compareVector b a := by
    cases a <;> cases b <;> try simp [compareVector]
    case cons.cons x xs y ys =>
      rw [Ordering.swap_then, compareValues_swap x y, compareVector_swap xs ys]
  termination_by sizeOf a
  decreasing_by all_goals (simp_wf <;> omega)
end

theorem typeRank_le_of_compareValues_lt (a b : RuntimeVal) (ordered : compareValues a b = .lt) :
    typeRank a ≤ typeRank b := by
  by_cases increasing : typeRank a ≤ typeRank b
  · exact increasing
  · have decreasing := Nat.lt_of_not_ge increasing
    rw [compareValues_of_rank_ne a b (Nat.ne_of_gt decreasing), Nat.compare_eq_lt] at ordered
    omega

mutual
  theorem compareValues_lt_trans (a b c : RuntimeVal)
      (ab : compareValues a b = .lt) (bc : compareValues b c = .lt) :
      compareValues a c = .lt := by
    have rankAB := typeRank_le_of_compareValues_lt a b ab
    have rankBC := typeRank_le_of_compareValues_lt b c bc
    by_cases rankABStrict : typeRank a < typeRank b
    · exact compareValues_lt_of_rank_lt a c (Nat.lt_of_lt_of_le rankABStrict rankBC)
    by_cases rankBCStrict : typeRank b < typeRank c
    · exact compareValues_lt_of_rank_lt a c (Nat.lt_of_le_of_lt rankAB rankBCStrict)
    have sameAB : typeRank a = typeRank b := by omega
    have sameBC : typeRank b = typeRank c := by omega
    clear rankAB rankBC rankABStrict rankBCStrict
    cases a <;> cases b
    all_goals try cases ‹IntSign›
    all_goals try cases ‹IntSign›
    all_goals simp [typeRank] at sameAB
    all_goals cases c
    all_goals try cases ‹IntSign›
    all_goals simp [typeRank] at sameBC
    case vector.vector.vector a b c =>
      simp only [compareValues] at ab bc ⊢
      exact compareVector_lt_trans a b c ab bc
    case map.map.map a b c =>
      simp only [compareValues] at ab bc ⊢
      exact compareVector_lt_trans (flattenMap a) (flattenMap b) (flattenMap c) ab bc
    all_goals simp only [compareValues] at ab bc ⊢
    all_goals try (simp_all; done)
    all_goals exact Std.TransCmp.lt_trans ab bc
  termination_by sizeOf a
  decreasing_by all_goals (subst a; simp_wf <;> omega)

  theorem compareVector_lt_trans (a b c : List RuntimeVal)
      (ab : compareVector a b = .lt) (bc : compareVector b c = .lt) :
      compareVector a c = .lt := by
    cases a <;> cases b <;> cases c
    case cons.cons.cons x xs y ys z zs =>
      simp only [compareVector] at ab bc ⊢
      cases xy : compareValues x y <;> cases yz : compareValues y z <;>
        simp [xy, yz, Ordering.then] at ab bc
      · rw [compareValues_lt_trans x y z xy yz]
        rfl
      · obtain rfl := (compareValues_eq_iff y z).1 yz
        rw [xy]
        rfl
      · obtain rfl := (compareValues_eq_iff x y).1 xy
        rw [yz]
        rfl
      · obtain rfl := (compareValues_eq_iff x y).1 xy
        obtain rfl := (compareValues_eq_iff x z).1 yz
        rw [compareValues_self, compareVector_lt_trans xs ys zs ab bc]
        rfl
    all_goals simp [compareVector] at ab bc ⊢
  termination_by sizeOf a
  decreasing_by all_goals (subst a; simp_wf <;> omega)
end

instance : Std.LawfulEqCmp compareValues where
  compare_self := compareValues_self _
  eq_of_compare := (compareValues_eq_iff _ _).mp

instance : Std.TransCmp compareValues where
  eq_swap := (compareValues_swap _ _).symm
  isLE_trans := by
    intro a b c ab bc
    cases hAB : compareValues a b <;> cases hBC : compareValues b c <;>
      simp [hAB, hBC] at ab bc
    · simp [compareValues_lt_trans a b c hAB hBC]
    · simp [← (compareValues_eq_iff b c).1 hBC, hAB]
    · simp [(compareValues_eq_iff a b).1 hAB, hBC]
    · simp [(compareValues_eq_iff a b).1 hAB, hBC]

end SorobanLean.Host.ValueOrder
