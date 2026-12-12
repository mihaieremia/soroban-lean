import SorobanLean.Host.Bytes
import SorobanLean.Host.LinearMemory
import SorobanLean.Host.SymbolCodec
import SorobanLean.Host.ValueOrder

/-! Protocol 30 decoded memory operations, following host/mem_helper.rs and
host/data_helper.rs. Assumes an active VM, admitted objects, successful
metering and allocation. Results describe completed copies only. No handle
allocation or partial memory after a trap is observable in this projection.
Map operations assume symbol keys. Error priority across multiple malformed
keys and values is outside the projection. -/
namespace SorobanLean.Host.Guest

abbrev Result := Except HostError

def read (mem : ByteArray) (pos len : Nat) : Result ByteArray :=
  if pos + len ≤ mem.size then .ok (mem.extract pos (pos + len))
  else .error (.hostError 1 1)

def bytesNew (mem : ByteArray) (pos len : UInt32) :=
  read mem pos.toNat len.toNat

def stringNew := bytesNew

def symbolNew (mem : ByteArray) (pos len : UInt32) : Result ByteArray :=
  bytesNew mem pos len >>= SymbolCodec.validateObject

def copyFrom (mem obj : ByteArray) (dst src len : UInt32) : Result ByteArray := do
  if dst.toNat + len.toNat ≥ 2^32 then throw (.hostError 8 0)
  return Bytes.replace obj dst.toNat (← bytesNew mem src len)

def copyTo (mem obj : ByteArray) (src dst len : UInt32) : Result ByteArray :=
  let stop := src.toNat + len.toNat
  if stop ≥ 2^32 then .error (.hostError 8 0)
  else if stop > obj.size then .error (.hostError 4 1)
  else if dst.toNat + len.toNat > mem.size then .error (.hostError 1 1)
  else .ok (Bytes.replace mem dst.toNat (obj.extract src.toNat stop))

theorem copyTo_size {mem obj out : ByteArray} {src dst len : UInt32}
    (ok : copyTo mem obj src dst len = .ok out) : out.size = mem.size := by
  unfold copyTo at ok
  dsimp only at ok
  repeat' first | contradiction | split at ok
  cases ok
  rw [Bytes.replace_size, ByteArray.size_extract]
  omega

/-- ScString in the host stores bytes. Conversion has no UTF-8 normalization. -/
def bytesToString (bytes : ByteArray) : RuntimeVal := .string bytes
def stringToBytes (bytes : ByteArray) : RuntimeVal := .bytes bytes
def stringLen (bytes : ByteArray) := bytes.size

def readSlice (mem : ByteArray) (pos : Nat) : Result ByteArray := do
  -- The descriptor address uses host usize (64-bit), its payload uses u32.
  if pos + 8 ≥ 2^64 then throw (.hostError 8 0)
  let pair ← read mem pos 8
  let bytes := pair.data.toList.map UInt8.toBitVec
  let start := Endian.assembleLE (bytes.take 4)
  let size := Endian.assembleLE (bytes.drop 4)
  if start + size ≥ 2^32 then throw (.hostError 8 0)
  read mem start size

def slices (mem : ByteArray) (pos count : UInt32) : Result (List ByteArray) :=
  (List.range count.toNat).mapM fun i => readSlice mem (pos.toNat + i * 8)

def symbolIndex (mem symbol : ByteArray) (pos count : UInt32) : Result Nat := do
  let keys ← slices mem pos count
  match SymbolCodec.firstIndex symbol keys with
  | none => throw (.hostError 8 3)
  | some i => return i

def vecUnpack (mem : List Endian.Byte) (pos count : UInt32) (values : List RuntimeVal)
    (encode : RuntimeVal → Result Value.Word) : Result (List Endian.Byte) := do
  if values.length ≠ count.toNat then throw (.hostError 4 9)
  let stop := pos.toNat + count.toNat * 8
  if stop ≥ 2^32 then throw (.hostError 8 0)
  if stop > mem.length then throw (.hostError 1 1)
  let words ← values.mapM encode
  return mem.take pos.toNat ++ LinearMemory.encode words ++ mem.drop stop

abbrev Fields := List (ByteArray × RuntimeVal)

def ascending : List ByteArray → Bool
  | a :: b :: rest => (compare a b == .lt) && ascending (b :: rest)
  | _ => true

/-- At the decoded boundary keys are already validated symbols, and values
have passed handle translation and integrity checks. -/
def makeFields (sparse : Bool) (keys : List ByteArray) (values : List RuntimeVal) : Result Fields :=
  if keys.length ≠ values.length then .error (.hostError 4 9)
  else if ascending keys then
    .ok ((keys.zip values).filter fun pair => !sparse || decide (pair.2 ≠ .void))
  else .error (.hostError 4 2)

def unpackFields (sparse : Bool) (entries : Fields) (keys : List ByteArray) :
    Result (List RuntimeVal) :=
  if !sparse && entries.length != keys.length then .error (.hostError 4 9)
  else if !ascending keys then .error (.hostError 4 2)
  else if sparse then .ok (keys.map fun k => (entries.lookup k).getD .void)
  else if entries.map Prod.fst = keys then .ok (entries.map Prod.snd)
  else .error (.hostError 4 2)

theorem sparse_order {keys : List ByteArray} {values : List RuntimeVal} {out : Fields}
    (ok : makeFields true keys values = .ok out) : ascending keys = true := by
  unfold makeFields at ok
  split at ok
  · contradiction
  split at ok <;> simp_all

def mapNew (sparse : Bool) (mem : ByteArray) (keys vals count : UInt32)
    (translate : LinearMemory.Translate) (check : LinearMemory.Check) : Result Fields := do
  let names ← (List.range count.toNat).mapM fun i =>
    readSlice mem (keys.toNat + i * 8) >>= SymbolCodec.validateObject
  let .vector values ← LinearMemory.vecNew (mem.data.toList.map UInt8.toBitVec)
    vals count translate check | throw .internalError
  makeFields sparse names values

def mapUnpack (sparse : Bool) (mem : ByteArray) (keys vals count : UInt32)
    (entries : Fields) (encode : RuntimeVal → Result Value.Word) : Result (List Endian.Byte) := do
  if !sparse && entries.length != count.toNat then throw (.hostError 4 9)
  let names ← slices mem keys count
  let values ← unpackFields sparse entries names
  vecUnpack (mem.data.toList.map UInt8.toBitVec) vals count values encode

abbrev denseNew := mapNew false
abbrev sparseNew := mapNew true
abbrev denseUnpack := mapUnpack false
abbrev sparseUnpack := mapUnpack true

def failWithError (err : ScError) : Result Unit :=
  if err.kind = 0 then .error (.contractError err.code) else .error (.hostError 2 8)

def objCmp (left right : RuntimeVal) (leftObject rightObject : Bool) : Result Int :=
  if leftObject || rightObject then
    .ok (match ValueOrder.compareValues left right with | .lt => -1 | .eq => 0 | .gt => 1)
  else .error .unexpectedType

/-- Consensus projection with debug mode off. No guest reads take place. -/
def logDisabled (state : α) (_msg _size _vals _count : UInt32) : Result α := .ok state

private theorem ascending_pairwise : ∀ {keys : List ByteArray}, ascending keys = true →
    keys.Pairwise (fun a b => compare a b = .lt)
  | [], _ => .nil
  | [_], _ => by simp
  | a :: b :: rest, ordered => by
    simp only [ascending, Bool.and_eq_true, beq_iff_eq] at ordered
    have tail := ascending_pairwise ordered.2
    refine List.pairwise_cons.mpr ⟨?_, tail⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ordered.1
    · exact Std.TransCmp.lt_trans ordered.1 ((List.pairwise_cons.mp tail).1 _ hk)

private theorem unpack_sparse {keys : List ByteArray} {values : List RuntimeVal}
    (distinct : keys.Nodup) (len : keys.length = values.length) :
    let entries := (keys.zip values).filter fun pair => decide (pair.2 ≠ .void)
    keys.map (fun k => (entries.lookup k).getD .void) = values := by
  induction keys generalizing values with
  | nil => cases values <;> simp_all
  | cons k ks ih =>
    cases values with
    | nil => simp at len
    | cons v vs =>
      obtain ⟨fresh, unique⟩ := List.nodup_cons.mp distinct
      specialize ih unique (by simpa using len)
      let es := (ks.zip vs).filter fun pair => decide (pair.2 ≠ .void)
      have missing : es.lookup k = none := by
        apply List.lookup_eq_none_iff.mpr
        rintro ⟨a,b⟩ h
        have ha := (List.of_mem_zip (List.mem_filter.mp h).1).1
        exact bne_iff_ne.mpr (fun e => fresh (e ▸ ha))
      dsimp only
      rw [List.zip_cons_cons, List.filter_cons, List.map_cons]
      by_cases hv : v = .void
      · subst v
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [missing, ih]; rfl
      · simp only [hv, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.lookup_cons_self,
          Option.getD_some, List.cons.injEq, true_and]
        refine Eq.trans (List.map_congr_left ?_) ih
        intro a ha
        have h : (a == k) = false := beq_eq_false_iff_ne.mpr (fun e => fresh (e ▸ ha))
        simp only [List.lookup_cons, h]

/-- Dense and sparse maps recover every original value on a query for the
same keys. In sparse mode an omitted void is reconstructed on lookup. -/
theorem fields_roundtrip {sparse : Bool} {keys : List ByteArray} {values : List RuntimeVal}
    {entries : Fields} (ok : makeFields sparse keys values = .ok entries) :
    unpackFields sparse entries keys = .ok values := by
  unfold makeFields at ok
  split at ok
  · contradiction
  next len =>
    replace len := Decidable.not_not.mp len
    split at ok
    case isFalse => contradiction
    next order =>
      cases ok
      cases sparse
      · have keep : (keys.zip values).filter (fun _ => true) = keys.zip values :=
          List.filter_eq_self.mpr (by simp)
        simp [unpackFields, order, len, keep, List.map_fst_zip (Nat.le_of_eq len),
          List.map_snd_zip (Nat.le_of_eq len.symm)]
      · have distinct : keys.Nodup := (ascending_pairwise order).imp (by
          intro a b h e
          subst b
          simp at h)
        simpa [unpackFields, order] using unpack_sparse distinct len

end SorobanLean.Host.Guest
#assert_module_standard_axioms
