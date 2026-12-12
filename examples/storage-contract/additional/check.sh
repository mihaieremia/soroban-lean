#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/../lean"
lake build StorageContractAeneas SorobanLeanAeneas.ConcreteWitness SorobanLean.SDK.StorageCodecs
lake env lean --root ../additional ../additional/TwoKeys.lean
