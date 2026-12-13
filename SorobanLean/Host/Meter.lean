import SorobanLean.Host.Budget
import SorobanLean.Host.Guest
import SorobanLean.Host.MapModel
import SorobanLean.Host.Keccak256
import SorobanLean.Host.LedgerContext
import SorobanLean.Host.Sha256

/-!
Protocol 30, ordinary metering. The cost indices are from stellar-xdr 30.0.0
generated/contract_cost_type.rs. Input shapes and both pairs of coefficients
come from soroban-env-host 30.0.1 src/budget.rs (BudgetTracker::default and
BudgetImpl::default). Linear terms are in 1/128 units, including the manually
scaled MemAlloc, MemCpy, MemCmp, ValSer and ValDeser coefficients.

The default schedule is a local reference. A network can set different rates
and limits. The trace theorem works for any schedule. Only the decoded imports
below have automatic traces. Argument validation failures, tracking overhead,
shadow execution, VM setup, refunds, and marshalling failures are out of scope.
-/

namespace SorobanLean.Host.Meter
open Budget

inductive Cost where
  | WasmInsnExec
  | MemAlloc
  | MemCpy
  | MemCmp
  | DispatchHostFunction
  | VisitObject
  | ValSer
  | ValDeser
  | ComputeSha256Hash
  | ComputeEd25519PubKey
  | VerifyEd25519Sig
  | VmInstantiation
  | VmCachedInstantiation
  | InvokeVmFunction
  | ComputeKeccak256Hash
  | DecodeEcdsaCurve256Sig
  | RecoverEcdsaSecp256k1Key
  | Int256AddSub
  | Int256Mul
  | Int256Div
  | Int256Pow
  | Int256Shift
  | ChaCha20DrawBytes
  | ParseWasmInstructions
  | ParseWasmFunctions
  | ParseWasmGlobals
  | ParseWasmTableEntries
  | ParseWasmTypes
  | ParseWasmDataSegments
  | ParseWasmElemSegments
  | ParseWasmImports
  | ParseWasmExports
  | ParseWasmDataSegmentBytes
  | InstantiateWasmInstructions
  | InstantiateWasmFunctions
  | InstantiateWasmGlobals
  | InstantiateWasmTableEntries
  | InstantiateWasmTypes
  | InstantiateWasmDataSegments
  | InstantiateWasmElemSegments
  | InstantiateWasmImports
  | InstantiateWasmExports
  | InstantiateWasmDataSegmentBytes
  | Sec1DecodePointUncompressed
  | VerifyEcdsaSecp256r1Sig
  | Bls12381EncodeFp
  | Bls12381DecodeFp
  | Bls12381G1CheckPointOnCurve
  | Bls12381G1CheckPointInSubgroup
  | Bls12381G2CheckPointOnCurve
  | Bls12381G2CheckPointInSubgroup
  | Bls12381G1ProjectiveToAffine
  | Bls12381G2ProjectiveToAffine
  | Bls12381G1Add
  | Bls12381G1Mul
  | Bls12381G1Msm
  | Bls12381MapFpToG1
  | Bls12381HashToG1
  | Bls12381G2Add
  | Bls12381G2Mul
  | Bls12381G2Msm
  | Bls12381MapFp2ToG2
  | Bls12381HashToG2
  | Bls12381Pairing
  | Bls12381FrFromU256
  | Bls12381FrToU256
  | Bls12381FrAddSub
  | Bls12381FrMul
  | Bls12381FrPow
  | Bls12381FrInv
  | Bn254EncodeFp
  | Bn254DecodeFp
  | Bn254G1CheckPointOnCurve
  | Bn254G2CheckPointOnCurve
  | Bn254G2CheckPointInSubgroup
  | Bn254G1ProjectiveToAffine
  | Bn254G1Add
  | Bn254G1Mul
  | Bn254Pairing
  | Bn254FrFromU256
  | Bn254FrToU256
  | Bn254FrAddSub
  | Bn254FrMul
  | Bn254FrPow
  | Bn254FrInv
  | Bn254G1Msm
  | MlDsa44DecodeVerifyingKey
  | MlDsa65DecodeVerifyingKey
  | MlDsa87DecodeVerifyingKey
  | MlDsa44DecodeSignature
  | MlDsa65DecodeSignature
  | MlDsa87DecodeSignature
  | VerifyMlDsa44Sig
  | VerifyMlDsa65Sig
  | VerifyMlDsa87Sig

structure Row where
  index : Fin 95
  expectsInput : Bool
  cpu : Component
  memory : Component

def Cost.row : Cost → Row
  | .WasmInsnExec => ⟨0, false, ⟨4, 0⟩, ⟨0, 0⟩⟩
  | .MemAlloc => ⟨1, true, ⟨434, 16⟩, ⟨16, 128⟩⟩
  | .MemCpy => ⟨2, true, ⟨42, 16⟩, ⟨0, 0⟩⟩
  | .MemCmp => ⟨3, true, ⟨44, 16⟩, ⟨0, 0⟩⟩
  | .DispatchHostFunction => ⟨4, false, ⟨295, 0⟩, ⟨0, 0⟩⟩
  | .VisitObject => ⟨5, false, ⟨60, 0⟩, ⟨0, 0⟩⟩
  | .ValSer => ⟨6, true, ⟨221, 26⟩, ⟨242, 384⟩⟩
  | .ValDeser => ⟨7, true, ⟨331, 4369⟩, ⟨0, 384⟩⟩
  | .ComputeSha256Hash => ⟨8, true, ⟨3636, 7013⟩, ⟨0, 0⟩⟩
  | .ComputeEd25519PubKey => ⟨9, false, ⟨44420, 0⟩, ⟨0, 0⟩⟩
  | .VerifyEd25519Sig => ⟨10, true, ⟨706689, 4229⟩, ⟨0, 0⟩⟩
  | .VmInstantiation => ⟨11, true, ⟨417482, 45712⟩, ⟨132773, 4903⟩⟩
  | .VmCachedInstantiation => ⟨12, true, ⟨41142, 634⟩, ⟨69472, 1217⟩⟩
  | .InvokeVmFunction => ⟨13, false, ⟨1945, 0⟩, ⟨14, 0⟩⟩
  | .ComputeKeccak256Hash => ⟨14, true, ⟨6481, 5943⟩, ⟨0, 0⟩⟩
  | .DecodeEcdsaCurve256Sig => ⟨15, false, ⟨711, 0⟩, ⟨0, 0⟩⟩
  | .RecoverEcdsaSecp256k1Key => ⟨16, false, ⟨2314804, 0⟩, ⟨181, 0⟩⟩
  | .Int256AddSub => ⟨17, false, ⟨4176, 0⟩, ⟨99, 0⟩⟩
  | .Int256Mul => ⟨18, false, ⟨5771, 0⟩, ⟨99, 0⟩⟩
  | .Int256Div => ⟨19, false, ⟨4680, 0⟩, ⟨99, 0⟩⟩
  | .Int256Pow => ⟨20, false, ⟨10293, 0⟩, ⟨99, 0⟩⟩
  | .Int256Shift => ⟨21, false, ⟨2100, 0⟩, ⟨99, 0⟩⟩
  | .ChaCha20DrawBytes => ⟨22, true, ⟨1059, 502⟩, ⟨0, 0⟩⟩
  | .ParseWasmInstructions => ⟨23, true, ⟨73077, 25410⟩, ⟨17564, 6457⟩⟩
  | .ParseWasmFunctions => ⟨24, true, ⟨0, 540752⟩, ⟨0, 47464⟩⟩
  | .ParseWasmGlobals => ⟨25, true, ⟨0, 176363⟩, ⟨0, 13420⟩⟩
  | .ParseWasmTableEntries => ⟨26, true, ⟨0, 29989⟩, ⟨0, 6285⟩⟩
  | .ParseWasmTypes => ⟨27, true, ⟨0, 1061449⟩, ⟨0, 64670⟩⟩
  | .ParseWasmDataSegments => ⟨28, true, ⟨0, 237336⟩, ⟨0, 29074⟩⟩
  | .ParseWasmElemSegments => ⟨29, true, ⟨0, 328476⟩, ⟨0, 48095⟩⟩
  | .ParseWasmImports => ⟨30, true, ⟨0, 701845⟩, ⟨0, 103229⟩⟩
  | .ParseWasmExports => ⟨31, true, ⟨0, 429383⟩, ⟨0, 36394⟩⟩
  | .ParseWasmDataSegmentBytes => ⟨32, true, ⟨0, 28⟩, ⟨0, 257⟩⟩
  | .InstantiateWasmInstructions => ⟨33, false, ⟨43030, 0⟩, ⟨70704, 0⟩⟩
  | .InstantiateWasmFunctions => ⟨34, true, ⟨0, 7556⟩, ⟨0, 14613⟩⟩
  | .InstantiateWasmGlobals => ⟨35, true, ⟨0, 10711⟩, ⟨0, 6833⟩⟩
  | .InstantiateWasmTableEntries => ⟨36, true, ⟨0, 3300⟩, ⟨0, 1025⟩⟩
  | .InstantiateWasmTypes => ⟨37, false, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | .InstantiateWasmDataSegments => ⟨38, true, ⟨0, 23038⟩, ⟨0, 129632⟩⟩
  | .InstantiateWasmElemSegments => ⟨39, true, ⟨0, 42488⟩, ⟨0, 13665⟩⟩
  | .InstantiateWasmImports => ⟨40, true, ⟨0, 828974⟩, ⟨0, 97637⟩⟩
  | .InstantiateWasmExports => ⟨41, true, ⟨0, 297100⟩, ⟨0, 9176⟩⟩
  | .InstantiateWasmDataSegmentBytes => ⟨42, true, ⟨0, 14⟩, ⟨0, 126⟩⟩
  | .Sec1DecodePointUncompressed => ⟨43, false, ⟨1882, 0⟩, ⟨0, 0⟩⟩
  | .VerifyEcdsaSecp256r1Sig => ⟨44, false, ⟨3000906, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381EncodeFp => ⟨45, false, ⟨661, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381DecodeFp => ⟨46, false, ⟨985, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381G1CheckPointOnCurve => ⟨47, false, ⟨1934, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381G1CheckPointInSubgroup => ⟨48, false, ⟨730510, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381G2CheckPointOnCurve => ⟨49, false, ⟨5921, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381G2CheckPointInSubgroup => ⟨50, false, ⟨1057822, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381G1ProjectiveToAffine => ⟨51, false, ⟨92642, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381G2ProjectiveToAffine => ⟨52, false, ⟨100742, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381G1Add => ⟨53, false, ⟨7689, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381G1Mul => ⟨54, false, ⟨3110211, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381G1Msm => ⟨55, true, ⟨2347584, 94135478⟩, ⟨109494, 266603⟩⟩
  | .Bls12381MapFpToG1 => ⟨56, false, ⟨1020885, 0⟩, ⟨2776, 0⟩⟩
  | .Bls12381HashToG1 => ⟨57, true, ⟨2638451, 6803⟩, ⟨5896, 0⟩⟩
  | .Bls12381G2Add => ⟨58, false, ⟨25207, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381G2Mul => ⟨59, false, ⟨9836091, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381G2Msm => ⟨60, true, ⟨7663880, 298580871⟩, ⟨219654, 266603⟩⟩
  | .Bls12381MapFp2ToG2 => ⟨61, false, ⟨1856539, 0⟩, ⟨1672, 0⟩⟩
  | .Bls12381HashToG2 => ⟨62, true, ⟨6315452, 7232⟩, ⟨3960, 0⟩⟩
  | .Bls12381Pairing => ⟨63, true, ⟨10558948, 632860943⟩, ⟨2204, 9340474⟩⟩
  | .Bls12381FrFromU256 => ⟨64, false, ⟨1994, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381FrToU256 => ⟨65, false, ⟨1155, 0⟩, ⟨248, 0⟩⟩
  | .Bls12381FrAddSub => ⟨66, false, ⟨74, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381FrMul => ⟨67, false, ⟨332, 0⟩, ⟨0, 0⟩⟩
  | .Bls12381FrPow => ⟨68, true, ⟨691, 74558⟩, ⟨0, 128⟩⟩
  | .Bls12381FrInv => ⟨69, false, ⟨35421, 0⟩, ⟨0, 0⟩⟩
  | .Bn254EncodeFp => ⟨70, false, ⟨344, 0⟩, ⟨0, 0⟩⟩
  | .Bn254DecodeFp => ⟨71, false, ⟨476, 0⟩, ⟨0, 0⟩⟩
  | .Bn254G1CheckPointOnCurve => ⟨72, false, ⟨904, 0⟩, ⟨0, 0⟩⟩
  | .Bn254G2CheckPointOnCurve => ⟨73, false, ⟨2811, 0⟩, ⟨0, 0⟩⟩
  | .Bn254G2CheckPointInSubgroup => ⟨74, false, ⟨1706052, 0⟩, ⟨0, 0⟩⟩
  | .Bn254G1ProjectiveToAffine => ⟨75, false, ⟨34237, 0⟩, ⟨0, 0⟩⟩
  | .Bn254G1Add => ⟨76, false, ⟨3623, 0⟩, ⟨0, 0⟩⟩
  | .Bn254G1Mul => ⟨77, false, ⟨1467330, 0⟩, ⟨0, 0⟩⟩
  | .Bn254Pairing => ⟨78, true, ⟨5263916, 392472814⟩, ⟨1821, 6232546⟩⟩
  | .Bn254FrFromU256 => ⟨79, false, ⟨2052, 0⟩, ⟨0, 0⟩⟩
  | .Bn254FrToU256 => ⟨80, false, ⟨1133, 0⟩, ⟨312, 0⟩⟩
  | .Bn254FrAddSub => ⟨81, false, ⟨74, 0⟩, ⟨0, 0⟩⟩
  | .Bn254FrMul => ⟨82, false, ⟨332, 0⟩, ⟨0, 0⟩⟩
  | .Bn254FrPow => ⟨83, true, ⟨755, 68930⟩, ⟨0, 0⟩⟩
  | .Bn254FrInv => ⟨84, false, ⟨33151, 0⟩, ⟨0, 0⟩⟩
  | .Bn254G1Msm => ⟨85, true, ⟨1185193, 41568084⟩, ⟨73061, 229779⟩⟩
  | .MlDsa44DecodeVerifyingKey => ⟨86, false, ⟨849110, 0⟩, ⟨24656, 0⟩⟩
  | .MlDsa65DecodeVerifyingKey => ⟨87, false, ⟨1505271, 0⟩, ⟨43088, 0⟩⟩
  | .MlDsa87DecodeVerifyingKey => ⟨88, false, ⟨2625760, 0⟩, ⟨73808, 0⟩⟩
  | .MlDsa44DecodeSignature => ⟨89, false, ⟨37888, 0⟩, ⟨4104, 0⟩⟩
  | .MlDsa65DecodeSignature => ⟨90, false, ⟨47691, 0⟩, ⟨5128, 0⟩⟩
  | .MlDsa87DecodeSignature => ⟨91, false, ⟨66346, 0⟩, ⟨7176, 0⟩⟩
  | .VerifyMlDsa44Sig => ⟨92, true, ⟨685165, 6103⟩, ⟨0, 0⟩⟩
  | .VerifyMlDsa65Sig => ⟨93, true, ⟨983619, 6103⟩, ⟨0, 0⟩⟩
  | .VerifyMlDsa87Sig => ⟨94, true, ⟨1437210, 6102⟩, ⟨0, 0⟩⟩

/-- The caller supplies already validated rates indexed by the protocol cost type.
    Replacing rates cannot alter which calls require an input. -/
abbrev Schedule := Cost → Component × Component

def defaults : Schedule := fun c => (c.row.cpu, c.row.memory)

def initial : State :=
  ⟨{limit := 100000000}, {limit := 40 * 1024 * 1024}⟩

def request (rates : Schedule) (cost : Cost) (input : Option UInt64 := none)
    (iterations : UInt64 := 1) : Request :=
  ⟨(rates cost).1, (rates cost).2, cost.row.expectsInput, iterations, input⟩

def cpuTotal (trace : List Request) : Nat :=
  (trace.map fun r => (r.cpu.evaluate r.iterations r.input).toNat).sum

def memoryTotal (trace : List Request) : Nat :=
  (trace.map fun r => (r.memory.evaluate r.iterations r.input).toNat).sum

def Fits (s : State) (trace : List Request) : Prop :=
  (∀ r ∈ trace, r.input.isSome = r.expectsInput) ∧
  min (s.cpu.net.toNat + cpuTotal trace) ceiling ≤ s.cpu.limit.toNat ∧
  min (s.memory.net.toNat + memoryTotal trace) ceiling ≤ s.memory.limit.toNat

def after (s : State) (r : Request) : State :=
  ⟨r.cpuAfter s, r.memoryAfter s⟩

private theorem capped_add (n a b cap bound : Nat) :
    min (n + (a + b)) cap ≤ bound ↔
      min (n + a) cap ≤ bound ∧ min (min (n + a) cap + b) cap ≤ bound := by
  omega

theorem fits_cons (s : State) (r : Request) (rs : List Request) :
    Fits s (r :: rs) ↔
      r.input.isSome = r.expectsInput ∧ (r.cpuAfter s).net ≤ s.cpu.limit ∧
      (r.memoryAfter s).net ≤ s.memory.limit ∧ Fits (after s r) rs := by
  simp only [Fits, List.forall_mem_cons, cpuTotal, memoryTotal, List.map_cons,
    List.sum_cons, UInt64.le_iff_toNat_le, after, Request.cpuAfter,
    Request.memoryAfter, Dimension.add, saturate_spec]
  rw [capped_add s.cpu.net.toNat, capped_add s.memory.net.toNat]
  exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ => ⟨a,c,e,b,d,f⟩,
         fun ⟨a,c,e,b,d,f⟩ => ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩⟩

/-- A nonempty trace with no intervening refund succeeds exactly at its
    saturated per-dimension totals, including if either limit is u64::MAX.
    Each inner request rounds independently, before the totals are formed. -/
theorem run_iff (s : State) (rs : List Request) (hne : rs ≠ []) :
    (Budget.run s rs).1 = .ok () ↔ Fits s rs := by
  induction rs generalizing s with
  | nil => contradiction
  | cons r rs ih =>
    rw [fits_cons, Budget.run]
    by_cases h : r.input.isSome = r.expectsInput
    · by_cases c : (r.cpuAfter s).net ≤ s.cpu.limit
      · by_cases m : (r.memoryAfter s).net ≤ s.memory.limit
        · rw [(success_iff s r).mpr ⟨h,c,m⟩]
          simp only [h, c, m, true_and]
          change (Budget.run (after s r) rs).1 = .ok () ↔ _
          by_cases empty : rs = []
          · subst rs
            simp only [Budget.run, Fits, cpuTotal, memoryTotal, List.map_nil, List.sum_nil,
              Nat.add_zero, List.not_mem_nil, false_implies, implies_true, true_and, true_iff]
            exact ⟨Nat.le_trans (Nat.min_le_left _ _) (UInt64.le_iff_toNat_le.mp c),
              Nat.le_trans (Nat.min_le_left _ _) (UInt64.le_iff_toNat_le.mp m)⟩
          · exact ih _ empty
        · rw [memory_failure h c (UInt64.not_le.mp m)]
          simp [m]
      · rw [cpu_failure h (UInt64.not_le.mp c)]
        simp [c]
    · rw [shape_error h]
      simp [h]

/-- The outer Except records budget failures. A decoded semantic error (for
    instance an out-of-range byte access) stays inside the returned value. -/
structure Call (α : Type) where
  charges : Schedule → List Request
  eval : Unit → α

/-- At each VM boundary, return consumed fuel before charging dispatch.
    `fuel` is the consumed fuel since the previous refill, not total VM fuel. -/
def Call.trace (call : Call α) (rates : Schedule) (fuel : UInt64) : List Request :=
  request rates .WasmInsnExec none fuel ::
    request rates .DispatchHostFunction :: call.charges rates

def Call.invoke (call : Call α) (rates : Schedule) (fuel : UInt64) (s : State) :
    Except HostError α × State :=
  let (result, next) := Budget.run s (call.trace rates fuel)
  (result.map call.eval, next)

/-- The check covers both dimensions at every prefix. On success the value is
    exactly the decoded model's result. The metering layer cannot change it. -/
theorem Call.invoke_iff (call : Call α) (rates : Schedule) (fuel : UInt64)
    (s : State) (value : α) :
    (call.invoke rates fuel s).1 = .ok value ↔
      Fits s (call.trace rates fuel) ∧ call.eval () = value := by
  rw [← run_iff s _ (by simp [Call.trace])]
  unfold Call.invoke
  cases Budget.run s (call.trace rates fuel) with
  | mk result next => cases result <;> simp [Except.map]

-- vm/dispatch.rs checks each argument before host.rs visits the object again.
private def readObject (rates : Schedule) : List Request :=
  [request rates .VisitObject, request rates .VisitObject]

-- host_object.rs adds the HostObject, validates the result and allocates an
-- Object entry in the frame's relative table (host/declared_size.rs).
private def newObject (rates : Schedule) : List Request :=
  [request rates .MemAlloc (some 64), request rates .VisitObject,
   request rates .MemAlloc (some 8)]

-- host/metered_clone.rs charges Vec<u8>::charge_bulk_init_cpy for the vector
-- header, heap allocation, then copy. Both digests and network IDs are 32 bytes.
private def copy32 (rates : Schedule) : List Request :=
  [request rates .MemCpy (some 24), request rates .MemAlloc (some 32),
   request rates .MemCpy (some 32)]

def ledgerVersion (info : LedgerContext.Info) : Call (Except LedgerContext.Error (BitVec 32)) :=
  ⟨fun _ => [], fun _ => LedgerContext.getLedgerVersion (some info)⟩

def ledgerSequence (info : LedgerContext.Info) : Call (Except LedgerContext.Error (BitVec 32)) :=
  ⟨fun _ => [], fun _ => LedgerContext.getLedgerSequence (some info)⟩

def maxLiveUntil (info : LedgerContext.Info) : Call (Except LedgerContext.Error (BitVec 32)) :=
  ⟨fun _ => [], fun _ => LedgerContext.getMaxLiveUntilLedger (some info)⟩

/-- U64Val uses an immediate on [0,2^56) and otherwise allocates a U64Object. -/
def ledgerTimestamp (info : LedgerContext.Info) : Call (Except LedgerContext.Error (BitVec 64)) :=
  ⟨fun rates => if info.timestamp.toNat < 2^56 then [] else newObject rates,
   fun _ => LedgerContext.getLedgerTimestamp (some info)⟩

def networkId (info : LedgerContext.Info) : Call (Except LedgerContext.Error ByteArray) :=
  ⟨fun rates => copy32 rates ++ newObject rates,
   fun _ => LedgerContext.getLedgerNetworkId (some info)⟩

def bytesNew : Call ByteArray :=
  ⟨newObject, fun _ => Bytes.new⟩

def bytesLen (bytes : ByteArray) : Call (Except Bytes.Error Nat) :=
  ⟨readObject, fun _ => Bytes.len bytes⟩

def bytesGet (bytes : ByteArray) (i : UInt32) : Call (Except Bytes.Error Nat) :=
  ⟨readObject, fun _ => Bytes.get bytes i.toNat⟩

def bytesFront (bytes : ByteArray) : Call (Except Bytes.Error Nat) :=
  ⟨readObject, fun _ => Bytes.front bytes⟩

def bytesBack (bytes : ByteArray) : Call (Except Bytes.Error Nat) :=
  ⟨readObject, fun _ => Bytes.back bytes⟩

def stringLen (bytes : ByteArray) : Call Nat :=
  ⟨readObject, fun _ => Guest.stringLen bytes⟩

def symbolLen (bytes : ByteArray) : Call Nat :=
  ⟨readObject, fun _ => SymbolCodec.symbolLen bytes⟩

def vecLen (xs : List α) : Call (Except VectorModel.Error Nat) :=
  ⟨readObject, fun _ => VectorModel.len xs⟩

def mapLen (entries : MapModel.Entries κ ν) : Call (Except (MapModel.Error HostError) Nat) :=
  ⟨readObject, fun _ => MapModel.len entries⟩

private def hashTrace (kind : Cost) (bytes : ByteArray) (rates : Schedule) : List Request :=
  readObject rates ++ copy32 rates ++
    [request rates kind (some (UInt64.ofNat bytes.size))] ++ newObject rates

def sha256 (bytes : ByteArray) : Call ByteArray :=
  ⟨hashTrace .ComputeSha256Hash bytes, fun _ => Sha256.digest bytes⟩

def keccak256 (bytes : ByteArray) : Call ByteArray :=
  ⟨hashTrace .ComputeKeccak256Hash bytes, fun _ => Keccak256.digest bytes⟩

/-- On admitted byte lengths the linear term for a single hash fits within
    u64 before shifting. This permits resource proofs with ordinary Nat
    arithmetic and the concrete fixed dispatch and allocation overhead. -/
private theorem hash_cost (bytes : ByteArray) (fixed linear : UInt64)
    (h : bytes.size < 2^32) (hf : fixed.toNat ≤ 6481) (hl : linear.toNat ≤ 7013) :
    (Component.evaluate ⟨fixed,linear⟩ 1 (some (UInt64.ofNat bytes.size))).toNat =
      fixed.toNat + linear.toNat * bytes.size / 128 := by
  have product := Nat.mul_le_mul_right bytes.size hl
  have size : bytes.size < 2^64 := by omega
  rw [evaluate_some, show (UInt64.ofNat bytes.size).toNat = bytes.size from UInt64.toNat_ofNat_of_lt size]
  simp only [UInt64.toNat_one, Nat.mul_one, ceiling]
  omega

private theorem hash_cpu (bytes : ByteArray) (h : bytes.size < 2^32) (fuel : UInt64)
    (fixed linear : UInt64) (hf : fixed.toNat ≤ 6481) (hl : linear.toNat ≤ 7013) :
    (Component.evaluate ⟨4,0⟩ fuel none).toNat +
      (295 + (60 + (60 + (45 + (438 + (46 +
       ((Component.evaluate ⟨fixed,linear⟩ 1 (some (UInt64.ofNat bytes.size))).toNat +
        (442 + (60 + (435 + 0)))))))))) =
      min (4 * fuel.toNat) ceiling + (1881 + fixed.toNat) + linear.toNat * bytes.size / 128 := by
  rw [evaluate_none, hash_cost bytes fixed linear h hf hl]
  change min (4 * fuel.toNat) ceiling + _ = _
  omega

theorem sha256_cpu (bytes : ByteArray) (h : bytes.size < 2^32) (fuel : UInt64) :
    cpuTotal ((sha256 bytes).trace defaults fuel) =
      min (4 * fuel.toNat) ceiling + 5517 + 7013 * bytes.size / 128 :=
  hash_cpu bytes h fuel 3636 7013 (by decide) (by decide)

theorem keccak256_cpu (bytes : ByteArray) (h : bytes.size < 2^32) (fuel : UInt64) :
    cpuTotal ((keccak256 bytes).trace defaults fuel) =
      min (4 * fuel.toNat) ceiling + 8362 + 5943 * bytes.size / 128 :=
  hash_cpu bytes h fuel 6481 5943 (by decide) (by decide)

private theorem hash_memory (size : Nat) (fuel : UInt64) :
    (Component.evaluate ⟨0,0⟩ fuel none).toNat +
      (0 + (0 + (0 + (0 + (48 + (0 +
       ((Component.evaluate ⟨0,0⟩ 1 (some (UInt64.ofNat size))).toNat +
        (80 + (0 + (24 + 0)))))))))) = 152 := by
  rw [evaluate_none, evaluate_some]
  simp [ceiling]

theorem sha256_memory (bytes : ByteArray) (fuel : UInt64) :
    memoryTotal ((sha256 bytes).trace defaults fuel) = 152 :=
  hash_memory bytes.size fuel

theorem keccak256_memory (bytes : ByteArray) (fuel : UInt64) :
    memoryTotal ((keccak256 bytes).trace defaults fuel) = 152 :=
  hash_memory bytes.size fuel

end SorobanLean.Host.Meter
#assert_module_standard_axioms
