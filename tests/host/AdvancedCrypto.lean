import SorobanLean.SDK.AdvancedCrypto

namespace AdvancedCryptoTests
open SorobanLean.Host SorobanLean.SDK SorobanLean.SDK.Crypto

def generator : Bn254G1Affine := ⟨some ((1, 0), (2, 0))⟩
def infinity : Bls12381G1Affine := ⟨none⟩
def torsion : Bls12381G1Affine := ⟨some ((0, 0), (2, 0))⟩

#guard Bn254.g1_is_on_curve generator
#guard (Bn254.g1_mul generator ⟨2⟩).toOption == (Bn254.g1_add generator generator).toOption
#guard (Bn254.g1_msm [generator, generator] [⟨1⟩, ⟨1⟩]).toOption ==
  (Bn254.g1_mul generator ⟨2⟩).toOption
#guard (Bn254.g1_msm [generator] []).toOption.isNone
#guard (Bn254.pairing_check [generator] [⟨none⟩]).toOption == some true
#guard (Bls12_381.g1_checked_add infinity infinity).toOption == some (some infinity)
#guard (Bls12_381.g1_add infinity torsion).toOption == some torsion
#guard (Bls12_381.g1_checked_add infinity torsion).toOption == some none
#guard (Bls12_381.g1_checked_add infinity ⟨some ((0,0), (1,0))⟩).toOption.isNone
#guard (Bls12_381.hash_to_g1 "test".toUTF8 ByteArray.empty).toOption.isNone
#guard (Bls12_381.hash_to_g2 "test".toUTF8 "domain".toUTF8).toOption.isSome
#guard (Bn254.fr_inv ⟨0⟩).toOption.isNone

private def zeros (n : Nat) (fits : n < 2 ^ 32 := by decide) : BytesN n :=
  ⟨⟨Array.replicate n 0⟩, by simp [ByteArray.size], fits⟩

#guard (Affine.decode .bnG1 (zeros 64)).toOption == some ⟨none⟩
#guard (Bn254G2Affine.decode (zeros 128)).toOption.map (·.point) == some none
#guard (Bls12_381.map_fp_to_g1 (zeros 48)).toOption.isSome
#guard (Bls12_381.map_fp2_to_g2 (zeros 96)).toOption.isSome
#guard (generator.encode.toOption.map (·.bytes)) ==
  some (Endian.writeBE 32 1 ++ Endian.writeBE 32 2)
#guard (infinity.encode.toOption.map (·.bytes)) == some (Endian.writeBE 96 (64 * 256 ^ 95))

example (x y : Bls12381Fr) (h : Bls12_381.fr_inv x = .ok y) :
    (Bls12_381.fr_mul x y).value.toNat = 1 := Fr.mul_inv h

example (p q r : Bls12381G2Affine) (ok : Bls12_381.g2_checked_add p q = .ok (some r)) :
    Bls12_381.g2_is_in_subgroup r = .ok true := ((Affine.checked_add_spec p q r).mp ok).2

example (pk : BytesN 1952) (msg ctx : ByteArray) (sig : BytesN 3309) (long : ctx.size > 255) :
    ml_dsa_65_verify pk msg sig ctx = some (.error (.hostError 5 2)) :=
  ml_dsa_context_limit .dsa65 pk msg sig ctx 4096 long

#guard Hazmat.poseidon_permutation #[1,2] "BLS12_381" 2 5 0 1 #[#[1,2],#[3,4]] #[#[1,1]] ==
  some #[38,108]
#guard Hazmat.poseidon2_permutation #[1,2] "BN254" 2 5 0 1 #[1,2] #[#[0]] == some #[2053,1039]
#guard Hazmat.poseidon2_permutation #[1,2] "BLS" 2 5 0 1 #[1,2] #[#[0]] == none

end AdvancedCryptoTests
#assert_module_standard_axioms
