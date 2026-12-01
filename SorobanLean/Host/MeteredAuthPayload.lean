import SorobanLean.Host.AuthPayload
import SorobanLean.Host.BudgetDispatch
import SorobanLean.Host.GuestInt256

namespace SorobanLean.Host.MeteredAuthPayload

open SorobanLean.Wasm (Trap)
open Budget

abbrev Step := ExceptT Trap (StateM Meter)
abbrev Charge := CostType × Option Nat

private def copy (size : Nat) : Charge := (2, some size)
private def alloc (size : Nat) : Charge := (1, some size)
private def visit : Charge := (5, none)

private def collection (header item count : Nat) : List Charge :=
  [copy header, alloc (item * count), copy (item * count)]

private def clonedBytes (bytes : ByteArray) : List Charge :=
  [visit, copy 24, alloc bytes.size, copy bytes.size]

private def clonedAddress : List Charge := [visit, copy 48]

private def symbolCharges (bytes : ByteArray) : List Charge :=
  if bytes.size ≤ SymbolCodec.maxSmallLength then [] else clonedBytes bytes

private def numberCharges (value : RuntimeVal) (bytes : Nat) : List Charge :=
  match GuestInt256.encode #[] value with
  | .ok (wire, _) => if (Value.rawTag wire).isObject then [visit, copy bytes] else []
  | .error _ => []

mutual
  private def convertValue : RuntimeVal → List Charge
    | .address _ | .contractAddress _ | .muxedAccount .. | .muxedContract .. => clonedAddress
    | .bytes bytes | .string bytes | .executableTag bytes => clonedBytes bytes
    | .symbol bytes => symbolCharges bytes
    | value@(.u64 _) | value@(.i64 _) | value@(.timepoint _) | value@(.duration _) =>
      numberCharges value 8
    | value@(.int128 ..) => numberCharges value 16
    | value@(.int256 ..) => numberCharges value 32
    | .vector items => visit :: collection 24 96 items.length ++ convertValues items
    | .map entries => visit :: collection 24 192 entries.length ++
      [copy (24 * entries.length)] ++ convertMap entries
    | _ => []
  termination_by value => sizeOf value
  decreasing_by all_goals (simp_wf <;> omega)

  private def convertValues : List RuntimeVal → List Charge
    | [] => []
    | value :: rest => convertValue value ++ convertValues rest
  termination_by values => sizeOf values
  decreasing_by all_goals (simp_wf <;> omega)

  private def convertMap : List (RuntimeVal × RuntimeVal) → List Charge
    | [] => []
    | (key, value) :: rest => convertValue key ++ convertValue value ++ convertMap rest
  termination_by entries => sizeOf entries
  decreasing_by all_goals (simp_wf <;> omega)
end

mutual
  private def convertInvocation : AuthPayload.Invocation → Option (List Charge)
    | .node (.contract _ name args) children => do
      let nested ← convertChildren children
      return symbolCharges name ++ clonedAddress ++ collection 40 112 args.length ++
        convertValues args ++ collection 40 216 children.length ++ nested
    | .node (.create _) _ => none
  termination_by invocation => sizeOf invocation
  decreasing_by all_goals (simp_wf <;> omega)

  private def convertChildren : List AuthPayload.Invocation → Option (List Charge)
    | [] => some []
    | first :: rest => (· ++ ·) <$> convertInvocation first <*> convertChildren rest
  termination_by children => sizeOf children
  decreasing_by all_goals (simp_wf <;> omega)
end

/-- Convert the already admitted tracker values to the typed authorization
preimage. This follows the canonical Host representation of those values. -/
def preparationCharges (domain : AuthPayload.Domain) (root : AuthPayload.Invocation) :
    Option (List Charge) := do
  let converted ← convertInvocation root
  let bindAddress := match domain with
    | .legacy => []
    | .withAddress _ => clonedAddress
  return clonedAddress ++ [copy 32] ++ converted ++ bindAddress

private def nonemptyWrite (size : Nat) : List Nat :=
  if size = 0 then [] else [size]

private def opaqueWrites (bytes : ByteArray) : List Nat :=
  [4] ++ nonemptyWrite bytes.size ++ nonemptyWrite (ScValEncode.paddingLength bytes.size)

private def addressWrites : StrKey.Address → List Nat
  | .account _ => [4, 4, 32]
  | .contract _ => [4, 32]

mutual
  /-- Stellar XDR writes compound values field by field. In particular,
  128-bit and 256-bit integers are written as separate 64-bit words. -/
  def valueWrites : RuntimeVal → List Nat
    | .void => [4]
    | .bool _ | .u32 _ | .i32 _ => [4, 4]
    | .error _ => [4, 4, 4]
    | .u64 _ | .i64 _ | .timepoint _ | .duration _ => [4, 8]
    | .int128 .. => [4, 8, 8]
    | .int256 .. => [4, 8, 8, 8, 8]
    | .bytes bytes | .string bytes | .symbol bytes | .executableTag bytes => 4 :: opaqueWrites bytes
    | .address _ => 4 :: addressWrites (.account 0)
    | .contractAddress _ => 4 :: addressWrites (.contract 0)
    | .muxedAccount .. | .muxedContract .. => [4, 4, 8, 32]
    | .vector items => [4, 4, 4] ++ valuesWrites items
    | .map entries => [4, 4, 4] ++ mapWrites entries
  termination_by value => sizeOf value
  decreasing_by all_goals (simp_wf <;> omega)

  def valuesWrites : List RuntimeVal → List Nat
    | [] => []
    | value :: tail => valueWrites value ++ valuesWrites tail
  termination_by values => sizeOf values
  decreasing_by all_goals (simp_wf <;> omega)

  private def mapWrites : List (RuntimeVal × RuntimeVal) → List Nat
    | [] => []
    | (key, value) :: tail => valueWrites key ++ valueWrites value ++ mapWrites tail
  termination_by entries => sizeOf entries
  decreasing_by all_goals (simp_wf <;> omega)
end

mutual
  /-- Native WriteXdr calls for a tree of authorized contract invocations.
  Creation nodes require the separate create-contract payload model. -/
  def invocationWrites : AuthPayload.Invocation → Option (List Nat)
    | .node (.contract address name args) children => do
      let nested ← subtreeWrites children
      return [4] ++ addressWrites address ++ opaqueWrites name ++ [4] ++
        valuesWrites args ++ [4] ++ nested
    | .node (.create _) _ => none
  termination_by invocation => sizeOf invocation
  decreasing_by all_goals (simp_wf <;> omega)

  private def subtreeWrites : List AuthPayload.Invocation → Option (List Nat)
    | [] => some []
    | first :: rest => (· ++ ·) <$> invocationWrites first <*> subtreeWrites rest
  termination_by children => sizeOf children
  decreasing_by all_goals (simp_wf <;> omega)
end

def writes (domain : AuthPayload.Domain) (root : AuthPayload.Invocation) : Option (List Nat) :=
  let base := [4, 32, 8, 4]
  let header := match domain with
    | .legacy => base
    | .withAddress address => base ++ addressWrites address
  (header ++ ·) <$> invocationWrites root

def digestObjectCharges : List (CostType × Nat) :=
  [(2, 24), (1, 32), (2, 32), (1, 64)]

private def meterTrap : MeterError → Trap
  | .internalError => .hostError 7 7
  | .exceededLimit => .hostError 7 5

private def charge (schedule : Schedule) (kind : CostType) (bytes : Option Nat) : Step Unit :=
  ExceptT.mk fun start =>
    let (result, reached) := bulkCharge schedule start kind 1 (bytes.map UInt64.ofNat)
    (result.mapError meterTrap, reached)

def prepare (schedule : Schedule) (charges : List Charge) : Step Unit := do
  for (kind, bytes) in charges do charge schedule kind bytes

/-- MeteredWrite translates any writer error to Budget/ExceededLimit,
including an underlying budget tracker failure. -/
private def writeChunk (schedule : Schedule) (bytes : Nat) : Step Unit :=
  (charge schedule 6 (some bytes)).adapt (fun _ => .hostError 7 5)

def serialize (schedule : Schedule) : List Nat → Step Unit
  | [] => pure ()
  | size :: rest => writeChunk schedule size >>= fun _ => serialize schedule rest

/-- From the typed native preimage through serialization, SHA-256, and
allocation of the digest BytesObject. Earlier Host-to-XDR conversion and
later authentication context construction occur outside this stage. -/
def execute (schedule : Schedule) (chunks : List Nat) (length : Nat) : Step Unit := do
  serialize schedule chunks
  charge schedule 8 (some length)
  for (kind, bytes) in digestObjectCharges do charge schedule kind (some bytes)

private theorem runBind (first : Step α) (next : α → Step β) (start : Meter) :
    (first >>= next).run start =
      match first.run start with
      | (.ok value, reached) => (next value).run reached
      | (.error failure, reached) => (.error failure, reached) := by
  rcases done : first.run start with ⟨outcome, reached⟩
  change first start = _ at done
  cases outcome <;> simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
    StateT.bind, StateT.pure, Pure.pure, done]

theorem serialization_failure_skips_digest
    {failure : Trap}
    (failed : (serialize schedule chunks).run start = (.error failure, reached)) :
    (execute schedule chunks length).run start = (.error failure, reached) := by
  rw [execute, runBind, failed]

private theorem serialization_append (schedule : Schedule) (first next : List Nat) (start : Meter) :
    (serialize schedule (first ++ next)).run start =
      match (serialize schedule first).run start with
      | (.ok (), reached) => (serialize schedule next).run reached
      | (.error failure, reached) => (.error failure, reached) := by
  induction first generalizing start with
  | nil => rfl
  | cons size rest ih =>
    simp only [List.cons_append, serialize, runBind]
    rcases charged : (writeChunk schedule size).run start with ⟨result, reached⟩
    cases result with
    | error failure => rfl
    | ok accepted => exact ih reached

/-- Every failed XDR write returns its reached meter before later writes,
SHA-256, or allocation of the digest object. -/
theorem serialization_stops_at_cutoff {failure : MeterError}
    (paid : (serialize schedule first).run start = (.ok (), beforeWrite))
    (failed : bulkCharge schedule beforeWrite 6 1 (some (UInt64.ofNat size)) =
      (.error failure, reached)) :
    (execute schedule (first ++ size :: rest) length).run start = (.error (.hostError 7 5), reached) := by
  apply serialization_failure_skips_digest
  simp only [serialization_append, paid, serialize, runBind]
  simp [writeChunk, charge, ExceptT.adapt, ExceptT.run, ExceptT.mk, StateT.map, Functor.map,
    Except.mapError, failed]

theorem hashing_failure_skips_digest_allocation
    {failure : MeterError}
    (written : (serialize schedule chunks).run start = (.ok (), afterWrite))
    (failed : bulkCharge schedule afterWrite 8 1 (some (UInt64.ofNat length)) =
      (.error failure, reached)) :
    (execute schedule chunks length).run start = (.error (meterTrap failure), reached) := by
  simp only [execute, runBind, written]
  simp [charge, ExceptT.run, ExceptT.mk, failed, Except.mapError]

end SorobanLean.Host.MeteredAuthPayload
