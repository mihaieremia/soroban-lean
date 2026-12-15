import SorobanLean.Wasm.CheckedArithmetic

namespace Translation
open SorobanLean.Wasm.CheckedArithmetic Value

/-- All bytes come from a wasm-tools validated module. Read unsigned section
sizes up to 16383. Count and index vectors below use single byte indices. -/
def sized (input : Bytes) : Option (Bytes × Bytes) := do
  let a :: bs := input | none
  let (n, tail) ← if a < 128 then some (a, bs) else do
    let b :: rest := bs | none
    guard (b < 128)
    pure (a - 128 + 128 * b, rest)
  let part := tail.take n
  guard (part.length = n)
  pure (part, tail.drop n)

def sectionOf (id : Nat) (input : Bytes) : Option (Bytes × Bytes) := do
  let i :: rest := input | none
  guard (i = id)
  sized rest

def entry (name : Bytes) : Nat → Bytes → Option Nat
  | 0, _ => none
  | n+1, bs => do
    let (key, kind :: idx :: rest) ← sized bs | none
    guard (idx < 128)
    if key = name then
      guard (kind = 0)
      pure idx
    else entry name n rest

def nthBody : Nat → Bytes → Option Bytes
  | 0, bs => Prod.fst <$> sized bs
  | i+1, bs => do
    let (_, rest) ← sized bs
    nthBody i rest

def prefixCode : Bytes :=
  [0,2,64] ++ tagTest 0 ++ [0x0d,0] ++ tagTest 1 ++ [0x0d,0]

inductive Program where
  | total (bytes : Bytes)
  | add | sub | mul | div | rem | shl | shr

inductive Outcome where
  | returned (word : Word)
  | trap

/-- Only padded direct calls to single-byte function indices. Every
handler must end in unreachable and the entire call chain must be
straight-line and acyclic. The formatter's stores may themselves trap.
Neither case allows a normal return. We observe no diagnostic or memory
effects from panic processing. -/
def callTarget (code : Bytes) : Option Nat := do
  let [0x10, i, 128, 128, 128, 0, 0, 11] := code | none
  guard (128 ≤ i ∧ i < 256)
  pure (i - 128)

def panicChain (fs code tail : Bytes) : Option Unit := do
  let 0x41 :: p :: 128 :: 192 :: 128 :: 0 :: rest := tail | none
  guard (p ≥ 128)
  let handler ← callTarget rest
  guard (fs[handler]? = some 1)
  let 0 :: 0x41 :: a :: b :: 192 :: 128 :: 0 :: 0x41 :: rest ← nthBody handler code | none
  guard (a ≥ 128 ∧ b ≥ 128)
  let rest ← match rest with
    | 51 :: xs | 57 :: xs | 195 :: 0 :: xs | 199 :: 0 :: xs | 201 :: 0 :: xs | 243 :: 0 :: xs => some xs
    | _ => none
  let 32 :: 0 :: rest := rest | none
  let fmt ← callTarget rest
  guard (fs[fmt]? = some 2)
  let body ← nthBody fmt code
  let stores : Bytes := [
    1,1,127,35,128,128,128,128,0,65,32,107,34,3,36,128,128,128,128,0,
    32,3,32,1,54,2,16,32,3,32,0,54,2,12,32,3,65,1,59,1,28,32,3,32,2,
    54,2,24,32,3,32,3,65,12,106,54,2,20,32,3,65,20,106]
  guard (body.take stores.length = stores)
  let unwind ← callTarget (body.drop stores.length)
  guard (fs[unwind]? = some 1)
  guard ((← nthBody unwind code) = [0,0,11])

/-- Exact checked fragments. The branch depth one reaches the panic
handler after both blocks. The two tag failures branch to unreachable.
Only addition needs two extra i32 locals. -/
def checkedBody (op : Program) : Bytes :=
  let locals := match op with | .add => [1,2,127] | _ => [0]
  let beginBlocks := [2,64,2,64] ++ prefixCode.drop 3
  let instructions := match op with
    | .add => [32,1,66,32,136,167,34,2,32,0,66,32,136,167,106,34,3,32,2,73,13,1,32,3,173]
    | .sub => [32,0,66,32,136,34,0,32,1,66,32,136,34,1,84,13,1,32,0,32,1,125]
    | .mul => [32,0,66,32,136,32,1,66,32,136,126,34,0,66,32,136,167,13,1,32,0,167,173]
    | .div | .rem =>
        let opcode := match op with | .div => 0x6e | _ => 0x70
        [32,1,66,32,136,34,1,66,0,81,13,1,32,0,66,32,136,167,32,1,167,opcode,173]
    | .shl | .shr =>
        -- Test the entire tagged argument against 32 × 2^32 before wrapping to i32.
        let opcode := match op with | .shl => 0x74 | _ => 0x76
        [32,1,66,128,128,128,128,128,4,90,13,1,32,0,66,32,136,167,32,1,66,32,136,167,opcode,173]
    | .total _ => []
  locals ++ beginBlocks ++ instructions ++ pack ++ [15,11,0,11]

/-- Import-free, validated modules. Exported methods must use type zero.
The additional signatures cover the checked panic handlers. No
start function or control transfer outside the accepted paths. -/
def resolve (module : Bytes) (name : String) : Option Program := do
  guard (module.take 8 = [0,97,115,109,1,0,0,0])
  let (types, rest) ← sectionOf 1 (module.drop 8)
  let total := types == [1,0x60,2,0x7e,0x7e,1,0x7e]
  guard (total ∨ types = [3,0x60,2,0x7e,0x7e,1,0x7e,0x60,1,127,0,0x60,3,127,127,127,0])
  let (n :: fs, rest) ← sectionOf 3 rest | none
  guard (n < 128 ∧ fs.length = n ∧ fs.all (· < 128))
  let (table, rest) ← sectionOf 4 rest
  guard (table = [1,0x70,1,1,1])
  let (memory, rest) ← sectionOf 5 rest
  let (globals, rest) ← sectionOf 6 rest
  if total then
    guard (memory = [1,0,16] ∧ globals = [1,127,0,65,128,128,192,0,11])
  else
    guard (memory = [1,0,17])
    let [2,127,1,65,128,128,192,0,11,127,0,65,off,128,192,0,11] := globals | none
    guard (off ≥ 128)
  let (count :: exports, rest) ← sectionOf 7 rest | none
  guard (count < 128)
  let i ← entry (name.toUTF8.data.toList.map UInt8.toNat) count exports
  let (num :: code, _) ← sectionOf 10 rest | none
  guard (num = n ∧ i < n ∧ fs[i]? = some 0)
  let body ← nthBody i code
  if body.take prefixCode.length = prefixCode then
    let after := body.drop prefixCode.length
    let k := after.length - 4
    guard (after.drop k = [0x0f,0x0b,0,0x0b])
    return .total (after.take k)
  else
    let op ← [Program.add, .sub, .mul, .div, .rem, .shl, .shr].find? (fun o =>
      body.take (checkedBody o).length == checkedBody o)
    panicChain fs code (body.drop (checkedBody op).length)
    return op

/-- Symbolic i64 execution for canonical inputs after the two wrapper tag
checks. The two five-byte signed immediates are -4294967292 and -4294967296.
An instruction crossing the end of the body cannot consume a return byte. -/
def compute (a b : Word) (stack : List Value) : Bytes → Option Word
  | [] => match stack with | [i64 r] => some r | _ => none
  | 0x20 :: 0 :: bs => compute a b (i64 a :: stack) bs
  | 0x20 :: 1 :: bs => compute a b (i64 b :: stack) bs
  | 0x22 :: i :: bs =>
    match i, stack with
    | 0, i64 x :: _ => compute x b stack bs
    | 1, i64 x :: _ => compute a x stack bs
    | _, _ => none
  | 0x42 :: 0x84 :: 0x80 :: 0x80 :: 0x80 :: 0x70 :: bs =>
    compute a b (i64 ((BitVec.allOnes 64 <<< 32) ||| 4) :: stack) bs
  | 0x42 :: 0x80 :: 0x80 :: 0x80 :: 0x80 :: 0x70 :: bs =>
    compute a b (i64 (BitVec.allOnes 64 <<< 32) :: stack) bs
  | 0x42 :: 4 :: bs => compute a b (i64 4 :: stack) bs
  | 0x42 :: 32 :: bs => compute a b (i64 32 :: stack) bs
  | op :: bs =>
    match op, stack with
    | 0x1b, i32 c :: i64 y :: i64 x :: xs =>
      compute a b (i64 (if c = 0 then y else x) :: xs) bs
    | 0x54, i64 y :: i64 x :: xs => compute a b (i32 (if x < y then 1 else 0) :: xs) bs
    | 0x56, i64 y :: i64 x :: xs => compute a b (i32 (if y < x then 1 else 0) :: xs) bs
    | 0x83, i64 y :: i64 x :: xs => compute a b (i64 (x &&& y) :: xs) bs
    | 0x84, i64 y :: i64 x :: xs => compute a b (i64 (x ||| y) :: xs) bs
    | 0x85, i64 y :: i64 x :: xs => compute a b (i64 (x ^^^ y) :: xs) bs
    | 0x86, i64 y :: i64 x :: xs => compute a b (i64 (x <<< (y.toNat % 64)) :: xs) bs
    | 0x88, i64 y :: i64 x :: xs => compute a b (i64 (x >>> (y.toNat % 64)) :: xs) bs
    | _, _ => none

/-- Execute the checked blocks in their actual instruction order.
Unsigned shifts unpack both canonical words. Add checks i32 carry,
sub checks the widened operands, and mul tests the upper product.
Division and remainder test the shifted divisor before narrowing both
operands for i32.div_u or i32.rem_u. The shift leaves at most 32 bits. -/
def execute (x y : Word) (op : Program) : Option Outcome :=
  let a := x >>> 32
  let b := y >>> 32
  match op with
  | .total bs => Option.map Outcome.returned (compute x y [] bs)
  | .add =>
      let sum := b.setWidth 32 + a.setWidth 32
      some (if sum < b.setWidth 32 then .trap else .returned (encode sum))
  | .sub =>
      some (if a < b then .trap else .returned (((a - b) <<< 32) ||| 4))
  | .mul =>
      let product := a * b
      some (if (product >>> 32).setWidth 32 = 0 then .returned (encode (product.setWidth 32)) else .trap)
  | .div =>
      some (if b = 0 then .trap else .returned (encode (a.setWidth 32 / b.setWidth 32)))
  | .rem =>
      some (if b = 0 then .trap else .returned (encode (a.setWidth 32 % b.setWidth 32)))
  | .shl =>
      some (if 137438953472 ≤ y then .trap else
        .returned (encode (a.setWidth 32 <<< ((b.setWidth 32).toNat % 32))))
  | .shr =>
      some (if 137438953472 ≤ y then .trap else
        .returned (encode (a.setWidth 32 >>> ((b.setWidth 32).toNat % 32))))

def invoke (module : Bytes) (name : String) (x y : Word) : Option Outcome := do
  let code ← resolve module name
  guard (x &&& 255 = 4 ∧ y &&& 255 = 4)
  execute x y code

theorem dispatch {module : Bytes} {name : String} {code : Program}
    (found : resolve module name = some code) (x y : U32) :
    invoke module name (encode x) (encode y) = execute (encode x) (encode y) code := by
  unfold invoke
  rw [found, tag_ok, tag_ok]
  rfl

theorem four_high {i : Nat} (h : ¬ i < 32) : (4 : Word).getLsbD i = false := by
  rw [show (4 : Word) = (4#8).setWidth 64 by rfl]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge (4#8) i (by omega)]
  simp

end Translation
#assert_module_standard_axioms
