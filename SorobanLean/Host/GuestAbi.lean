import SorobanLean.Host.Guest

/-!
Protocol 30 Val marshalling for one active VM frame. See env-common
val.rs::is_good, env-host host_object.rs and vm/dispatch.rs. The objects
are decoded host values, assumed valid at allocation (including nested
values). Relative entries retain the original absolute words. A fresh VM
frame starts with an empty relative table and shares the host objects.

The model assumes sufficient budget, memory and a representable object
index. Allocation stops at 2^31 entries per table to keep the whole index
in 31 bits. This is a domain restriction, not a claim about host metering.
Only completed calls are modeled. Typed wrappers use i64 VM
words and omit signature traps and trap promotion.
-/
namespace SorobanLean.Host.GuestAbi
open Value

structure Frame where
  objects : List RuntimeVal := []
  relative : List Word := []
  deriving Repr

/-- Non-object constructors use an unrecognized sentinel. -/
def objectTag : RuntimeVal → Tag
  | .u64 _ => 64
  | .i64 _ => 65
  | .timepoint _ => 66
  | .duration _ => 67
  | .int128 .unsigned _ => 68
  | .int128 .signed _ => 69
  | .int256 .unsigned _ => 70
  | .int256 .signed _ => 71
  | .bytes _ => 72
  | .string _ => 73
  | .symbol _ => 74
  | .vector _ => 75
  | .map _ => 76
  | .address _ | .contractAddress _ => 77
  | .muxedAccount _ _ | .muxedContract _ _ => 78
  | .executableTag _ => 79
  | _ => .bad

def validError (kind code : UInt32) : Bool :=
  kind ≤ 9 && (kind == 0 || code ≤ 9)

/-- Decode the non-object cases of Val::is_good. Signed small values
are sign-extended from bit 55 of the body. -/
def immediate (w : Word) : Except HostError RuntimeVal :=
  match (rawTag w).toNat with
  | 0 => if body w = 0 then .ok (.bool false) else .error .invalidValue
  | 1 => if body w = 0 then .ok (.bool true) else .error .invalidValue
  | 2 => if body w = 0 then .ok .void else .error .invalidValue
  | 3 =>
    let kind := (minor w).toNat.toUInt32
    let code := UInt32.ofBitVec (major w)
    if validError kind code then .ok (.error ⟨kind, code⟩) else .error .invalidValue
  | 4 => if minor w = 0 then .ok (.u32 (major w)) else .error .invalidValue
  | 5 => if minor w = 0 then .ok (.i32 (major w)) else .error .invalidValue
  | 6 => .ok (.u64 ((body w).setWidth 64))
  | 7 => .ok (.i64 ((body w).signExtend 64))
  | 8 => .ok (.timepoint ((body w).setWidth 64))
  | 9 => .ok (.duration ((body w).setWidth 64))
  | 10 => .ok (.int128 .unsigned ((body w).setWidth 128))
  | 11 => .ok (.int128 .signed ((body w).signExtend 128))
  | 12 => .ok (.int256 .unsigned ((body w).setWidth 256))
  | 13 => .ok (.int256 .signed ((body w).signExtend 256))
  | 14 => (SymbolCodec.decodeSmall w).map .symbol
  | _ => .error .invalidValue

/-- Translation for linear memory operates directly on the payload.
Unlike argument marshalling, it resolves object handles *before* checking
the absolute word. -/
def translate (frame : Frame) : LinearMemory.Translate := fun w =>
  if (rawTag w).isObject then
    if (major w).toNat % 2 = 0 then
      match frame.relative[(major w).toNat / 2]? with
      | some a => if rawTag a = rawTag w then .ok a else .error .invalidValue
      | none => .error .invalidValue
    else .error .invalidValue
  else .ok w

def check (frame : Frame) : LinearMemory.Check := fun w =>
  if (rawTag w).isObject then
    if minor w ≠ 0 then .error .invalidValue
    else if (major w).toNat % 2 = 0 then .error (.hostError 4 7)
    else
      match frame.objects[(major w).toNat / 2]? with
      | some v => if objectTag v = rawTag w then .ok v else .error .invalidValue
      | none => .error .invalidValue
  else immediate w

/-- A raw Val argument supplied by the VM goes through WasmiMarshal.
For immediates translation is identity, so decode once. -/
def admit (frame : Frame) (w : Word) : Except HostError RuntimeVal :=
  if (rawTag w).isObject && minor w != 0 then .error .invalidValue
  else translate frame w >>= check frame

/-- Exporting an existing absolute object always appends a relative entry,
including repeated exports of the same object. -/
def exportVal (frame : Frame) (w : Word) : Except HostError (Word × Frame) :=
  if (rawTag w).isObject then
    if (major w).toNat % 2 = 0 then .error (.hostError 2 7)
    else if frame.relative.length < 2^31 then
      .ok (packFields (BitVec.ofNat 32 (frame.relative.length * 2)) 0 (rawTag w),
        {frame with relative := frame.relative ++ [w]})
    else .error .unsupportedValue
  else .ok (w, frame)

/-- Allocate a boxed value, even if an equivalent immediate exists. -/
def box (frame : Frame) (v : RuntimeVal) : Except HostError (Word × Frame) :=
  if (objectTag v).isObject && frame.objects.length < 2^31 then
    let a := packFields (BitVec.ofNat 32 (frame.objects.length * 2 + 1)) 0 (objectTag v)
    exportVal {frame with objects := frame.objects ++ [v]} a
  else .error .unsupportedValue

/-- A representation policy for decoded values lacking original handles.
Use exportVal to preserve the actual representation of a host result. -/
def encode (frame : Frame) : RuntimeVal → Except HostError (Word × Frame)
  | .void => .ok (fromVoid, frame)
  | .bool b => .ok (fromBool b, frame)
  | .u32 x => .ok (fromU32 x, frame)
  | .i32 x => .ok (fromI32 x, frame)
  | .error e =>
    if validError e.kind e.code then
      .ok (packFields e.code.toBitVec (BitVec.ofNat 24 e.kind.toNat) 3, frame)
    else .error .invalidValue
  | v => box frame v

def vecNew (frame : Frame) (mem : List Endian.Byte) (pos len : UInt32) :=
  LinearMemory.vecNew mem pos len (translate frame) (check frame)

def mapNew (frame : Frame) (sparse : Bool) (mem : ByteArray) (keys vals len : UInt32) :=
  Guest.mapNew sparse mem keys vals len (translate frame) (check frame)

/-- Exact absolute-word recovery. No validity assumption about the incoming
frame is needed because export allocates a fresh relative index. -/
theorem export_translate {f g : Frame} {a w : Word}
    (ok : exportVal f a = .ok (w, g)) :
    translate g w = .ok a ∧ g.objects = f.objects ∧
      ((rawTag w).isObject = true → minor w = 0) := by
  unfold exportVal at ok
  split at ok
  next tag =>
    split at ok
    · contradiction
    split at ok
    next len =>
      cases ok
      have n : (BitVec.ofNat 32 (f.relative.length * 2)).toNat = f.relative.length * 2 :=
        Nat.mod_eq_of_lt (by omega)
      simp [translate, tag, n]
    · contradiction
  next tag =>
    cases ok
    simp [translate, tag]

/-- Passing an exported result back as a Val recovers its checked value. -/
theorem export_admit {f g : Frame} {a w : Word}
    (ok : exportVal f a = .ok (w, g)) :
    admit g w = check f a := by
  obtain ⟨tr, obj, zero⟩ := export_translate ok
  have good : ((rawTag w).isObject && minor w != 0) = false := by
    cases t : (rawTag w).isObject <;> simp [zero, t]
  simp only [admit, good, Bool.false_eq_true, ↓reduceIte, tr, Bind.bind, Except.bind]
  simp [check, obj]

theorem box_admit {f g : Frame} {v : RuntimeVal} {w : Word}
    (ok : box f v = .ok (w, g)) : admit g w = .ok v := by
  unfold box at ok
  split at ok
  next both =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at both
    obtain ⟨tag, len⟩ := both
    have n : (BitVec.ofNat 32 (f.objects.length * 2 + 1)).toNat = f.objects.length * 2 + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [export_admit ok]
    simp [check, tag, n,
      show (f.objects.length * 2 + 1) / 2 = f.objects.length by omega]
  · contradiction

theorem encode_admit {f g : Frame} {v : RuntimeVal} {w : Word}
    (ok : encode f v = .ok (w, g)) : admit g w = .ok v := by
  cases v
  case void => cases ok; rfl
  case bool b => cases ok; cases b <;> rfl
  case u32 x =>
    cases ok
    simp [admit, translate, check, fromU32, show Tag.u32Val.isObject = false by rfl,
      Bind.bind, Except.bind, immediate, show Tag.u32Val.toNat = 4 by rfl]
  case i32 x =>
    cases ok
    simp [admit, translate, check, fromI32, show Tag.i32Val.isObject = false by rfl,
      Bind.bind, Except.bind, immediate, show Tag.i32Val.toNat = 5 by rfl]
  case error e =>
    simp only [encode] at ok
    split at ok
    next valid =>
      cases ok
      have bound : e.kind.toNat ≤ 9 := by
        have h : e.kind ≤ 9 := by
          simp only [validError, Bool.and_eq_true, decide_eq_true_eq] at valid
          exact valid.1
        exact h
      have kind : (BitVec.ofNat 24 e.kind.toNat).toNat.toUInt32 = e.kind := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp
      simp only [admit, translate, check, rawTag_packFields, show (3 : Tag).isObject = false by rfl,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
      simp only [immediate, rawTag_packFields, show (3 : Tag).toNat = 3 by rfl,
        minor_packFields, major_packFields, kind, UInt32.ofBitVec_toBitVec, valid, ↓reduceIte]
    · contradiction
  all_goals exact box_admit ok

/-- Later allocations preserve the meaning of previously admitted arguments. -/
structure Extends (f g : Frame) : Prop where
  rel : ∃ tail, g.relative = f.relative ++ tail
  obj : ∃ tail, g.objects = f.objects ++ tail

theorem Extends.refl (f : Frame) : Extends f f :=
  ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem Extends.trans {f g h : Frame} (fg : Extends f g) (gh : Extends g h) :
    Extends f h := by
  obtain ⟨⟨r, hr⟩, ⟨o, ho⟩⟩ := fg
  obtain ⟨⟨s, hs⟩, ⟨p, hp⟩⟩ := gh
  exact ⟨⟨r ++ s, by simp [hs, hr]⟩, ⟨o ++ p, by simp [hp, ho]⟩⟩

theorem export_extends {f g : Frame} {a w : Word}
    (ok : exportVal f a = .ok (w, g)) : Extends f g := by
  unfold exportVal at ok
  split at ok
  · split at ok
    · contradiction
    split at ok
    · cases ok
      exact ⟨⟨[a], rfl⟩, ⟨[], by simp⟩⟩
    · contradiction
  · cases ok; exact .refl _

theorem box_extends {f g : Frame} {v : RuntimeVal} {w : Word}
    (ok : box f v = .ok (w, g)) : Extends f g := by
  unfold box at ok
  split at ok
  · exact Extends.trans ⟨⟨[], by simp⟩, ⟨[v], rfl⟩⟩ (export_extends ok)
  · contradiction

theorem encode_extends {f g : Frame} {v : RuntimeVal} {w : Word}
    (ok : encode f v = .ok (w, g)) : Extends f g := by
  cases v
  case error e =>
    simp only [encode] at ok
    split at ok
    · cases ok; exact .refl _
    · contradiction
  all_goals first | exact box_extends ok | (cases ok; exact .refl _)

theorem Extends.translate {f g : Frame} {w a : Word} (h : Extends f g)
    (ok : translate f w = .ok a) : translate g w = .ok a := by
  obtain ⟨tail, ext⟩ := h.rel
  unfold GuestAbi.translate at *
  split at ok <;> simp only [*, Bool.false_eq_true, ↓reduceIte]
  split at ok
  · cases ix : f.relative[(major w).toNat / 2]? with
    | none => rw [ix] at ok; contradiction
    | some x =>
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ix).choose]
      simpa only [*, ↓reduceIte] using ok
  · contradiction

theorem Extends.check {f g : Frame} {a : Word} {v : RuntimeVal} (h : Extends f g)
    (ok : check f a = .ok v) : check g a = .ok v := by
  obtain ⟨tail, ext⟩ := h.obj
  unfold GuestAbi.check at *
  split at ok <;> simp only [*, Bool.false_eq_true, ↓reduceIte]
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases ix : f.objects[(major a).toNat / 2]? with
  | none => rw [ix] at ok; contradiction
  | some x =>
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ix).choose]
    simpa only [*, ↓reduceIte] using ok

def encodeVec (f : Frame) : List RuntimeVal → Except HostError (List Word × Frame)
  | [] => .ok ([], f)
  | x :: xs => do
    let (w, g) ← encode f x
    let (ws, h) ← encodeVec g xs
    return (w :: ws, h)

/-- The final frame resolves every exported element, in order, even after
the remaining elements allocate further relative and absolute objects. -/
theorem encodeVec_resolves {f h : Frame} {xs : List RuntimeVal} {ws : List Word}
    (ok : encodeVec f xs = .ok (ws, h)) :
    Extends f h ∧ ws.length = xs.length ∧
    ∃ abs, ws.mapM (translate h) = .ok abs ∧ abs.mapM (check h) = .ok xs := by
  induction xs generalizing f ws with
  | nil =>
    cases ok
    exact ⟨.refl _, rfl, [], rfl, rfl⟩
  | cons x xs ih =>
    rw [encodeVec] at ok
    obtain ⟨⟨w, g⟩, head, rest⟩ := successfulBind ok
    obtain ⟨⟨words, final⟩, tail, done⟩ := successfulBind rest
    cases done
    obtain ⟨gh, len, abs, tr, ck⟩ := ih tail
    have read := encode_admit head
    unfold admit at read
    split at read
    · contradiction
    obtain ⟨a, ta, ca⟩ := successfulBind read
    refine ⟨(encode_extends head).trans gh, congrArg Nat.succ len, a :: abs, ?_, ?_⟩
    · rw [List.mapM_cons, gh.translate ta, tr]
      rfl
    · rw [List.mapM_cons, gh.check ca, ck]
      rfl

/-- End-to-end memory round trip for heterogeneous arrays. The frame and
both passes of the memory reader are concrete. -/
theorem vecNew_roundtrip (before after : List Endian.Byte) {f h : Frame}
    {xs : List RuntimeVal} {ws : List Word}
    (ok : encodeVec f xs = .ok (ws, h))
    (fits : before.length + xs.length * 8 < 2^32) :
    vecNew h (before ++ LinearMemory.encode ws ++ after) (UInt32.ofNat before.length)
      (UInt32.ofNat xs.length) = .ok (.vector xs) := by
  obtain ⟨_, len, abs, tr, ck⟩ := encodeVec_resolves ok
  rw [← len] at fits ⊢
  exact LinearMemory.vecNew_roundtrip before after ws abs xs _ _ fits tr ck

/-- Match the pinned interface's value wrappers. Checking the raw tag
distinguishes an object-only parameter from a small immediate with the same
decoded numeric value. Raw 64-bit words and enums bypass this function. -/
def accepts (typeName : String) (tag : Tag) : Bool :=
  match typeName with
  | "Val" => tag.isRecognized
  | "Void" => tag == 2
  | "Bool" => tag == 0 || tag == 1
  | "Error" => tag == 3
  | "U32Val" => tag == 4
  | "U64Val" => tag == 6 || tag == 64
  | "U256Val" => tag == 12 || tag == 70
  | "I256Val" => tag == 13 || tag == 71
  | "Symbol" => tag == 14 || tag == 74
  | "U64Object" => tag == 64
  | "I64Object" => tag == 65
  | "TimepointObject" => tag == 66
  | "DurationObject" => tag == 67
  | "U128Object" => tag == 68
  | "I128Object" => tag == 69
  | "U256Object" => tag == 70
  | "I256Object" => tag == 71
  | "BytesObject" => tag == 72
  | "StringObject" => tag == 73
  | "SymbolObject" => tag == 74
  | "VecObject" => tag == 75
  | "MapObject" => tag == 76
  | "AddressObject" => tag == 77
  | "MuxedAddressObject" => tag == 78
  | "ExecutableTagObject" => tag == 79
  | _ => false

inductive Argument where
  | val (v : RuntimeVal)
  | signed (n : Int)
  | unsigned (n : Nat)
  | storage (d : Storage.Durability)
  | ttl (s : ContractTtl.Scope)
  deriving DecidableEq, Repr

def admitArg (f : Frame) (typeName : String) (w : Word) : Except HostError Argument :=
  match typeName with
  | "i64" => .ok (.signed w.toInt)
  | "u64" => .ok (.unsigned w.toNat)
  | "StorageType" =>
    match w.toNat with
    | 0 => .ok (.storage .temporary)
    | 1 => .ok (.storage .persistent)
    | 2 => .ok (.storage .instance)
    | _ => .error .invalidValue
  | "ContractTtlExtension" =>
    match w.toNat with
    | 0 => .ok (.ttl .both)
    | 1 => .ok (.ttl .instance)
    | 2 => .ok (.ttl .code)
    | _ => .error .invalidValue
  | _ =>
    if accepts typeName (rawTag w) then (admit f w).map .val
    else .error .invalidValue

def admitArgs (f : Frame) (types : List String) (words : List Word) :
    Except HostError (List Argument) :=
  if types.length = words.length then
    (types.zip words).mapM (fun (t, w) => admitArg f t w)
  else .error .invalidValue

/-- Raw integer results have no tag. All other return types must be
well-formed host words matching their declared wrapper. -/
def exportResult (f : Frame) (typeName : String) (a : Word) :
    Except HostError (Word × Frame) :=
  if typeName = "i64" ∨ typeName = "u64" then .ok (a, f)
  else if accepts typeName (rawTag a) then check f a >>= fun _ => exportVal f a
  else .error .invalidValue

/-- Successful typed Val exports preserve both the declared wrapper and the
decoded value when supplied back to the same frame. -/
theorem exportResult_roundtrip {f g : Frame} {t : String} {a w : Word}
    (ok : exportResult f t a = .ok (w, g)) (wrapped : ¬ (t = "i64" ∨ t = "u64")) :
    accepts t (rawTag w) = true ∧ ∃ v, check f a = .ok v ∧ admit g w = .ok v := by
  simp only [exportResult, wrapped, ↓reduceIte] at ok
  split at ok
  next tag =>
    obtain ⟨v, ck, exported⟩ := successfulBind ok
    refine ⟨?_, v, ck, (export_admit exported).trans ck⟩
    suffices h : rawTag w = rawTag a by rwa [h]
    unfold exportVal at exported
    repeat' first | contradiction | split at exported
    all_goals cases exported <;> simp
  · contradiction

/-- For every declared result type, the same type can be used to pass the
result straight back as an argument. Signed and unsigned raw results pass
through without reinterpretation as tagged values. -/
theorem exportResult_admitArg {f g : Frame} {t : String} {a w : Word}
    (ok : exportResult f t a = .ok (w, g)) :
    admitArg g t w =
      if t = "i64" then .ok (.signed a.toInt)
      else if t = "u64" then .ok (.unsigned a.toNat)
      else (check f a).map .val := by
  by_cases raw : t = "i64" ∨ t = "u64"
  · simp only [exportResult, raw, ↓reduceIte] at ok
    cases ok
    rcases raw with rfl | rfl <;> rfl
  obtain ⟨tag, v, ck, read⟩ := exportResult_roundtrip ok raw
  have nstorage : t ≠ "StorageType" := by intro h; subst t; contradiction
  have nttl : t ≠ "ContractTtlExtension" := by intro h; subst t; contradiction
  rw [ite_eq_right (fun h => raw (.inl h)), ite_eq_right (fun h => raw (.inr h))]
  unfold admitArg
  split
  · exact False.elim (raw (.inl rfl))
  · exact False.elim (raw (.inr rfl))
  · contradiction
  · contradiction
  · simp only [tag, ↓reduceIte, ck, read]

end SorobanLean.Host.GuestAbi
#assert_module_standard_axioms
