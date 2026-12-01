import SorobanLean.Host.MeteredClassicAuth
import SorobanLean.ProofAudit

namespace SorobanLean.Host.MeteredClassicAuthChecks

open Budget

private def schedule : Schedule := ⟨fun _ => ⟨1, 0⟩, fun _ => ⟨1, 0⟩⟩

private def meter (cpuLimit memoryLimit : UInt64) : Meter :=
  { normal := ⟨⟨cpuLimit, 0, 0⟩, ⟨memoryLimit, 0, 0⟩⟩
    shadowCpu := ⟨1000, 0⟩
    shadowMemory := ⟨1000, 0⟩ }

-- RFC 8032 test 1 signs the empty payload.
private def signature : ClassicAccountAuth.Signature :=
  ⟨ScValEncode.writeBE 32 0xd75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a,
    ScValEncode.writeBE 64
      0xe5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b⟩

private def run (cpuLimit memoryLimit : UInt64) :=
  let account : SacClassic.Account := { balance := 0, masterWeight := 1, mediumThreshold := 1 }
  (MeteredClassicAuth.check schedule (fun _ => pure (some account))
    signature.signer ByteArray.empty (.vector [signature.toValue])).run (meter cpuLimit memoryLimit)

#guard match run 1000 1000 with
  | (.ok (), reached) => reached.meterCount == 30 && (reached.tracker 5).iterations == 18 &&
    (reached.tracker 1).inputs == some 152 && (reached.tracker 2).inputs == some 200 &&
    (reached.tracker 3).inputs == some 28 && (reached.tracker 10).inputs == some 0
  | (.error _, _) => false

private def rejectedAtNext (cpu memory : UInt64) (cut : Nat) : Bool :=
  match run cpu memory with
  | (.error (.hostError 7 5), reached) => reached.meterCount.toNat == cut + 1
  | _ => false

-- Every charge costs one unit in both lanes in this test schedule.
#guard (List.range 30).all (fun n =>
  rejectedAtNext (UInt64.ofNat n) 1000 n && rejectedAtNext 1000 (UInt64.ofNat n) n)

private def root : AuthPayload.Invocation :=
  .node (.contract (.contract 9) "supply".toUTF8
    [.address 7, .u64 0, .vector [.map [(.symbol "asset".toUTF8, .contractAddress 4),
      (.symbol "hub_id".toUTF8, .u32 2)], .int128 .signed 11]])
    [.node (.contract (.contract 4) "transfer".toUTF8 [.address 7, .contractAddress 9, .int128 .signed 11]) []]

private def context : SignedAuthorization.Context :=
  ⟨⟨Array.replicate 32 0, by simp⟩, ⟨3, 80⟩, ⟨(), fun _ => some .readWrite, 4, 0⟩⟩

private def credential : SignedAuthorization.AddressCredential :=
  ⟨.account 7, .withAddress, 5, 40, .vector [], none⟩

private def stageCount : Nat :=
  ((MeteredAuthPayload.preparationCharges (.withAddress (.account 7)) root).getD []).length +
    ((MeteredAuthPayload.writes (.withAddress (.account 7)) root).getD []).length +
    1 + MeteredAuthPayload.digestObjectCharges.length

private def runPayload (cpu memory : UInt64) :=
  (MeteredClassicAuth.meterPayload schedule context credential root).run (meter cpu memory)

#guard match runPayload 1000 1000 with
  | (.ok (), reached) => reached.meterCount.toNat == stageCount && (reached.tracker 8).iterations == 1
  | (.error _, _) => false

private def stoppedAt (cpu memory : UInt64) (cut : Nat) : Bool :=
  match runPayload cpu memory with
  | (.error (.hostError 7 5), reached) => reached.meterCount.toNat == cut + 1
  | _ => false

#guard (List.range stageCount).all (fun cut =>
  stoppedAt (UInt64.ofNat cut) 1000 cut && stoppedAt 1000 (UInt64.ofNat cut) cut)

#audit_soroban_theorem SorobanLean.Host.MeteredClassicAuth.check_success_refines
#audit_soroban_theorem SorobanLean.Host.MeteredClassicAuth.before_nonce_success_refines
#audit_soroban_theorem SorobanLean.Host.MeteredAuthPayload.serialization_stops_at_cutoff
#audit_soroban_theorem SorobanLean.Host.MeteredAuthPayload.hashing_failure_skips_digest_allocation

end SorobanLean.Host.MeteredClassicAuthChecks
