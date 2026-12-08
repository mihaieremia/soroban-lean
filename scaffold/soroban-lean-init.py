#!/usr/bin/env python3
"""Zero-dependency CLI scaffold generating a turn-key Soroban Lean verification suite."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import stat
import subprocess
import sys


SCAFFOLD_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCAFFOLD_DIR.parent
WORKFLOW_TEMPLATE_PATH = SCAFFOLD_DIR / "github-workflow-lean-verify.yml"
DEFAULT_AENEAS_REV = "0d21a9ec7bbbb110110cacc14464a47fd71c8705"
DEFAULT_SOROBAN_LEAN_URL = "https://github.com/mihaieremia/soroban-lean.git"
TEMPLATES = ("minimal", "oz-vault", "oz-token")


def detect_soroban_lean_rev() -> str:
    try:
        proc = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        rev = proc.stdout.strip()
        if proc.returncode == 0 and re.fullmatch(r"[0-9a-f]{40}", rev):
            return rev
    except OSError:
        pass
    return "main"


DEFAULT_SOROBAN_LEAN_REV = detect_soroban_lean_rev()


def detect_lean_toolchain() -> str:
    toolchain_file = REPO_ROOT / "lean-toolchain"
    if toolchain_file.is_file():
        text = toolchain_file.read_text(encoding="utf-8").strip()
        if text:
            return text
    return "leanprover/lean4:v4.36.0-rc2"


def to_words(raw_name: str) -> list[str]:
    spaced = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", raw_name.strip())
    tokens = [tok for tok in re.split(r"[^A-Za-z0-9]+", spaced) if tok]
    if not tokens:
        raise ValueError(f"contract name {raw_name!r} must contain at least one alphanumeric character")
    if tokens[0][0].isdigit():
        tokens.insert(0, "Contract")
    return tokens


def to_pascal_name(raw_name: str) -> str:
    return "".join(word[:1].upper() + word[1:].lower() for word in to_words(raw_name))


def to_snake_name(raw_name: str) -> str:
    return "_".join(word.lower() for word in to_words(raw_name))


def render_lakefile_toml(
    snake_name: str,
    pascal_name: str,
    soroban_lean_rev: str,
    soroban_lean_url: str = DEFAULT_SOROBAN_LEAN_URL,
    aeneas_rev: str = DEFAULT_AENEAS_REV,
) -> str:
    proofs_lib = f"{pascal_name}Proofs"
    return (
        f'name = "{snake_name}_verification"\n'
        f'version = "0.1.0"\n'
        f'defaultTargets = ["{proofs_lib}"]\n\n'
        f"[[require]]\n"
        f'name = "aeneas"\n'
        f'git = "https://github.com/AeneasVerif/aeneas.git"\n'
        f'rev = "{aeneas_rev}"\n'
        f'subDir = "backends/lean"\n\n'
        f"[[require]]\n"
        f'name = "soroban_lean_aeneas"\n'
        f'git = "{soroban_lean_url}"\n'
        f'rev = "{soroban_lean_rev}"\n'
        f'subDir = "aeneas-bridge"\n\n'
        f"[[lean_lib]]\n"
        f'name = "Audit"\n\n'
        f"[[lean_lib]]\n"
        f'name = "{proofs_lib}"\n'
    )


def render_minimal_proofs(pascal_name: str) -> str:
    return f"""import Audit
import SorobanLean
import SorobanLeanAeneas

/-!
# {pascal_name} Formal Verification Suite (`minimal` template)

Starter specification and machine-checked security theorems over `SorobanLean` and
`SorobanLeanAeneas`, including atomic rollback, sequence invariant preservation,
and a concrete non-vacuity execution witness.
-/

namespace {pascal_name}Proofs

open SorobanLean.Host
open SorobanLean.SDK

def counterCodec : Storage.Codec Unit RuntimeVal Int RuntimeVal HostError where
  encodeKey _ := .symbol "Counter".toUTF8
  encodeValue n := .int128 .signed (BitVec.ofInt 128 n)
  decodeValue
    | .int128 .signed raw => .ok raw.toInt
    | _ => .error HostError.unexpectedType

structure IncrementReq where
  caller : BitVec 256
  delta : Int
  ctx : LedgerState.Context

def increment (state : LedgerState.State) (req : IncrementReq) :
    Except HostError (Int × LedgerState.State) := do
  if req.delta ≤ 0 then throw (.hostError 0 1)
  let authed ← Address.require_auth state req.caller (some req.ctx)
  let prev ← match ← (Storage.get req.ctx.storage authed.store .instance counterCodec ()).mapError
      (fun | .host e => HostError.ofStorageError e | .conversion e => e) with
    | none => pure 0
    | some v => pure v
  let nextVal := prev + req.delta
  let store ← (Storage.set req.ctx.storage authed.store .instance counterCodec () nextVal).mapError
    HostError.ofStorageError
  return (nextVal, {{ authed with store }})

/-- 1. Non-positive increments fail and roll back all ledger state atomically. -/
theorem increment_nonpositive_rollback (state : LedgerState.State) (req : IncrementReq)
    (hNonpos : req.delta ≤ 0) :
    LedgerState.runAtomic increment state req = (.error (.hostError 0 1), state) := by
  apply LedgerState.runAtomic_error
  simp [increment, hNonpos, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- 2. Unauthorized callers fail `require_auth` and roll back atomically. -/
theorem increment_unauthorized_rollback (state : LedgerState.State) (req : IncrementReq)
    (hPos : 0 < req.delta) (hNoSigned : state.signedAuthorization = none)
    (hFrames : state.auth.frames ≠ []) (hWrong : req.caller ≠ state.auth.source) :
    LedgerState.runAtomic increment state req = (.error (.hostError 9 6), state) := by
  apply LedgerState.runAtomic_error
  have hNotLe : ¬ req.delta ≤ 0 := Int.not_le.mpr hPos
  simp [increment, hNotLe, Address.require_auth_wrong_source (some req.ctx) hNoSigned hFrames hWrong,
    Bind.bind, Except.bind]

/-- 3. Arbitrary adversarial request sequences preserve any single-step state invariant. -/
theorem increment_sequence_preserves (inv : LedgerState.State → Prop)
    (hStep : ∀ s req v next, inv s → increment s req = .ok (v, next) → inv next)
    (s : LedgerState.State) (h0 : inv s) (reqs : List IncrementReq) :
    inv (LedgerState.runSequence increment s reqs).2 :=
  LedgerState.runSequence_preserves increment inv hStep s h0 reqs

/-- 4. Concrete non-vacuity witness: a valid authorized call executes end-to-end. -/
theorem increment_nonvacuous_witness :
    ∃ (state next : LedgerState.State) (req : IncrementReq),
      increment state req = .ok (5, next) := by
  let cid : Auth.ContractId := 1#256
  let caller : BitVec 256 := 7#256
  let inv : Auth.Invocation RuntimeVal := ⟨cid, "increment", []⟩
  let ctx : LedgerState.Context := {{
    storage := ⟨cid, fun _ => some .readWrite, 100, 100⟩
    source := caller
  }}
  let state : LedgerState.State := {{
    store := fun _ => none
    auth := SourceAccountAuth.State.start caller inv [.node inv []]
    contractTtl := fun _ => none
    events := #[]
    signedAuthorization := none
  }}
  exact ⟨state, _, ⟨caller, 5, ctx⟩, rfl⟩

#assert_module_standard_axioms

end {pascal_name}Proofs
"""


def render_oz_vault_proofs(pascal_name: str) -> str:
    return f"""import Audit
import SorobanLean
import SorobanLeanAeneas

/-!
# {pascal_name} Formal Verification Suite (`oz-vault` template)

OpenZeppelin Stellar `Ownable` + `Pausable` + ERC-4626 virtual-offset `FungibleVault`
starter proofs (`SorobanLean.OpenZeppelin.*` / `SorobanLeanAeneas.*`):
1. Owner-only pause rollback
2. `when_not_paused` deposit rollback
3. `VaultZeroShares` positive-deposit zero-share rejection
4. Virtual-offset (`10 ^ offset`, `+ 1` virtual asset) deposit-redeem round-trip bound
5. Underlying SAC token balance conservation
6. Concrete end-to-end non-vacuity witness
-/

namespace {pascal_name}Proofs

open SorobanLean.Host
open SorobanLean.SDK
open SorobanLeanAeneas.SacConservation

def ownerCodec : Storage.Codec Unit RuntimeVal (BitVec 256) RuntimeVal HostError where
  encodeKey _ := .symbol "Owner".toUTF8
  encodeValue who := .address who
  decodeValue
    | .address who => .ok who
    | _ => .error HostError.unexpectedType

def pausedCodec : Storage.Codec Unit RuntimeVal Bool RuntimeVal HostError where
  encodeKey _ := .symbol "Paused".toUTF8
  encodeValue flag := .bool flag
  decodeValue
    | .bool flag => .ok flag
    | _ => .error HostError.unexpectedType

def readOwner (sctx : LedgerState.StorageContext) (store : LedgerState.Store) :
    Except HostError (BitVec 256) := do
  match ← (Storage.get sctx store .instance ownerCodec ()).mapError
      (fun | .host e => HostError.ofStorageError e | .conversion e => e) with
  | some owner => return owner
  | none => throw (.hostError 0 2100)

def isPaused (sctx : LedgerState.StorageContext) (store : LedgerState.Store) :
    Except HostError Bool := do
  match ← (Storage.get sctx store .instance pausedCodec ()).mapError
      (fun | .host e => HostError.ofStorageError e | .conversion e => e) with
  | some flag => return flag
  | none => return false

/-- OpenZeppelin `Vault::preview_deposit`: `floor(assets * (supply + 10^offset) / (totalAssets + 1))`. -/
def previewDeposit (assets totalAssets totalSupply : Nat) (offset : Nat) : Nat :=
  (assets * (totalSupply + 10 ^ offset)) / (totalAssets + 1)

/-- OpenZeppelin `Vault::preview_redeem`: `floor(shares * (totalAssets + 1) / (supply + 10^offset))`. -/
def previewRedeem (shares totalAssets totalSupply : Nat) (offset : Nat) : Nat :=
  (shares * (totalAssets + 1)) / (totalSupply + 10 ^ offset)

def pauseVault (state : LedgerState.State) (ctx : LedgerState.Context) :
    Except HostError (Unit × LedgerState.State) := do
  let owner ← readOwner ctx.storage state.store
  let authed ← Address.require_auth state owner (some ctx)
  if ← isPaused ctx.storage authed.store then throw (.hostError 0 1000)
  let store ← (Storage.set ctx.storage authed.store .instance pausedCodec () true).mapError
    HostError.ofStorageError
  return ((), {{ authed with store }})

structure DepositReq where
  operator : BitVec 256
  assets : Nat
  totalAssets : Nat
  totalSupply : Nat
  offset : Nat
  ctx : LedgerState.Context

def checkVaultDeposit (state : LedgerState.State) (req : DepositReq) :
    Except HostError (Nat × LedgerState.State) := do
  if ← isPaused req.ctx.storage state.store then throw (.hostError 0 1000)
  let authed ← Address.require_auth state req.operator (some req.ctx)
  let shares := previewDeposit req.assets req.totalAssets req.totalSupply req.offset
  if shares == 0 && decide (0 < req.assets) then throw (.hostError 0 411)
  return (shares, authed)

/-- 1. Non-owner `pause` fails `enforce_owner_auth` and rolls back atomically. -/
theorem pause_unauthorized_rollback (state : LedgerState.State) (ctx : LedgerState.Context)
    (owner : BitVec 256) (hOwner : readOwner ctx.storage state.store = .ok owner)
    (hNoSigned : state.signedAuthorization = none)
    (hFrames : state.auth.frames ≠ []) (hWrong : owner ≠ state.auth.source) :
    LedgerState.runAtomic pauseVault state ctx = (.error (.hostError 9 6), state) := by
  apply LedgerState.runAtomic_error
  simp [pauseVault, hOwner, Address.require_auth_wrong_source (some ctx) hNoSigned hFrames hWrong,
    Bind.bind, Except.bind]

/-- 2. Paused vault rejects `deposit` (`EnforcedPause = 1000`) and rolls back atomically. -/
theorem deposit_when_paused_rollback (state : LedgerState.State) (req : DepositReq)
    (hPaused : isPaused req.ctx.storage state.store = .ok true) :
    LedgerState.runAtomic checkVaultDeposit state req = (.error (.hostError 0 1000), state) := by
  apply LedgerState.runAtomic_error
  simp [checkVaultDeposit, hPaused, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- 3. Positive-asset deposit minting zero shares fails with `VaultZeroShares = 411`. -/
theorem deposit_zero_shares_rejected (state authed : LedgerState.State) (req : DepositReq)
    (hUnpaused : isPaused req.ctx.storage state.store = .ok false)
    (hAuth : Address.require_auth state req.operator (some req.ctx) = .ok authed)
    (hPos : 0 < req.assets)
    (hZero : previewDeposit req.assets req.totalAssets req.totalSupply req.offset = 0) :
    LedgerState.runAtomic checkVaultDeposit state req = (.error (.hostError 0 411), state) := by
  apply LedgerState.runAtomic_error
  simp [checkVaultDeposit, hUnpaused, hAuth, hZero, hPos, Bind.bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

/-- 4. Virtual-offset deposit followed by immediate redeem never extracts free assets. -/
theorem deposit_redeem_no_free_money (assets totalAssets totalSupply offset : Nat) :
    let shares := previewDeposit assets totalAssets totalSupply offset
    previewRedeem shares (totalAssets + assets) (totalSupply + shares) offset ≤ assets := by
  intro shares
  apply Nat.div_le_of_le_mul
  have h1 : shares * (totalAssets + 1) ≤ (totalSupply + 10 ^ offset) * assets :=
    Nat.mul_comm (totalSupply + 10 ^ offset) assets ▸ Nat.div_mul_le_self _ _
  calc shares * (totalAssets + assets + 1)
      = shares * (totalAssets + 1) + shares * assets := by
        rw [show totalAssets + assets + 1 = (totalAssets + 1) + assets by omega, Nat.mul_add]
    _ ≤ (totalSupply + 10 ^ offset) * assets + shares * assets := Nat.add_le_add_right h1 _
    _ = (totalSupply + shares + 10 ^ offset) * assets := by
        rw [← Nat.add_mul, show totalSupply + 10 ^ offset + shares = totalSupply + shares + 10 ^ offset by omega]

/-- 5. Underlying SAC contract-to-contract asset movement conserves total token balances. -/
theorem vault_sac_transfer_conserves_balances {{ctx : LedgerState.Context}}
    {{st next : LedgerState.State}} {{user vault : Auth.ContractId}} {{amt : Int}}
    (hNe : user ≠ vault)
    (hTr : StellarAsset.transfer ctx st (.contract user) (.contract vault) none amt = .ok next) :
    sacBalOf ctx.contractId next.store user + sacBalOf ctx.contractId next.store vault =
      sacBalOf ctx.contractId st.store user + sacBalOf ctx.contractId st.store vault := by
  have hSum := stellarTransfer_conserves_sum (parties := [user, vault])
    (by simp [hNe]) (by simp) (by simp) hTr
  simpa [sumBalances] using hSum

/-- 6. Concrete non-vacuity witness: an authorized unpaused deposit succeeds and mints shares. -/
theorem oz_vault_nonvacuous_witness :
    ∃ (state next : LedgerState.State) (req : DepositReq) (shares : Nat),
      checkVaultDeposit state req = .ok (shares, next) ∧ 0 < shares ∧
      previewRedeem shares (req.totalAssets + req.assets) (req.totalSupply + shares) req.offset ≤
        req.assets := by
  let cid : Auth.ContractId := 11#256
  let user : BitVec 256 := 22#256
  let inv : Auth.Invocation RuntimeVal := ⟨cid, "deposit", []⟩
  let ctx : LedgerState.Context := {{
    storage := ⟨cid, fun _ => some .readWrite, 100, 100⟩
    source := user
  }}
  let state : LedgerState.State := {{
    store := fun _ => none
    auth := SourceAccountAuth.State.start user inv [.node inv []]
    contractTtl := fun _ => none
    events := #[]
    signedAuthorization := none
  }}
  let authed : LedgerState.State := {{
    state with auth := {{ state.auth with trackers := [⟨.node inv [], [[]], [⟨inv, some []⟩]⟩] }}
  }}
  let req : DepositReq := ⟨user, 10, 0, 0, 1, ctx⟩
  have hOk : checkVaultDeposit state req = .ok (100, authed) := by
    have h1 : isPaused req.ctx.storage state.store = .ok false := rfl
    have h2 : Address.require_auth state req.operator (some req.ctx) = .ok authed := rfl
    have h3 : previewDeposit req.assets req.totalAssets req.totalSupply req.offset = 100 := by
      simp [previewDeposit, req]
    simp [checkVaultDeposit, h1, h2, h3, req, Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact ⟨state, authed, req, 100, hOk, by decide, deposit_redeem_no_free_money 10 0 0 1⟩

#assert_module_standard_axioms

end {pascal_name}Proofs
"""


def render_oz_token_proofs(pascal_name: str) -> str:
    return f"""import Audit
import SorobanLean
import SorobanLeanAeneas

/-!
# {pascal_name} Formal Verification Suite (`oz-token` template)

OpenZeppelin Stellar `Ownable` + `Pausable` + `Capped` `FungibleToken` starter proofs
(`SorobanLean.OpenZeppelin.*` / `SorobanLeanAeneas.*`):
1. Unauthorized `mint` rollback
2. Paused `transfer` rollback (`when_not_paused`)
3. Supply cap enforcement (`totalSupply + amount ≤ cap`)
4. Two-party balance conservation across transfers
5. Concrete end-to-end non-vacuity witness
-/

namespace {pascal_name}Proofs

open SorobanLean.Host
open SorobanLean.SDK

def ownerCodec : Storage.Codec Unit RuntimeVal (BitVec 256) RuntimeVal HostError where
  encodeKey _ := .symbol "Owner".toUTF8
  encodeValue who := .address who
  decodeValue
    | .address who => .ok who
    | _ => .error HostError.unexpectedType

def pausedCodec : Storage.Codec Unit RuntimeVal Bool RuntimeVal HostError where
  encodeKey _ := .symbol "Paused".toUTF8
  encodeValue flag := .bool flag
  decodeValue
    | .bool flag => .ok flag
    | _ => .error HostError.unexpectedType

def supplyCodec : Storage.Codec Unit RuntimeVal Int RuntimeVal HostError where
  encodeKey _ := .symbol "TotalSupply".toUTF8
  encodeValue v := .int128 .signed (BitVec.ofInt 128 v)
  decodeValue
    | .int128 .signed raw => .ok raw.toInt
    | _ => .error HostError.unexpectedType

def balanceCodec : Storage.Codec (BitVec 256) RuntimeVal Int RuntimeVal HostError where
  encodeKey who := .vector [.symbol "Balance".toUTF8, .address who]
  encodeValue v := .int128 .signed (BitVec.ofInt 128 v)
  decodeValue
    | .int128 .signed raw => .ok raw.toInt
    | _ => .error HostError.unexpectedType

def readPaused (sctx : LedgerState.StorageContext) (store : LedgerState.Store) :
    Except HostError Bool := do
  match ← (Storage.get sctx store .instance pausedCodec ()).mapError
      (fun | .host e => HostError.ofStorageError e | .conversion e => e) with
  | some flag => return flag
  | none => return false

def readSupply (sctx : LedgerState.StorageContext) (store : LedgerState.Store) :
    Except HostError Int := do
  match ← (Storage.get sctx store .persistent supplyCodec ()).mapError
      (fun | .host e => HostError.ofStorageError e | .conversion e => e) with
  | some s => return s
  | none => return 0

def readBalance (sctx : LedgerState.StorageContext) (store : LedgerState.Store)
    (who : BitVec 256) : Except HostError Int := do
  match ← (Storage.get sctx store .persistent balanceCodec who).mapError
      (fun | .host e => HostError.ofStorageError e | .conversion e => e) with
  | some b => return b
  | none => return 0

structure MintReq where
  owner : BitVec 256
  recipient : BitVec 256
  amount : Int
  cap : Int
  ctx : LedgerState.Context

def cappedMint (state : LedgerState.State) (req : MintReq) :
    Except HostError (Int × LedgerState.State) := do
  if req.amount < 0 then throw (.hostError 0 103)
  let authed ← Address.require_auth state req.owner (some req.ctx)
  let supply ← readSupply req.ctx.storage authed.store
  let newSupply := supply + req.amount
  if req.cap < newSupply then throw (.hostError 0 106)
  let store1 ← (Storage.set req.ctx.storage authed.store .persistent supplyCodec () newSupply).mapError
    HostError.ofStorageError
  let bal ← readBalance req.ctx.storage store1 req.recipient
  let store2 ← (Storage.set req.ctx.storage store1 .persistent balanceCodec req.recipient (bal + req.amount)).mapError
    HostError.ofStorageError
  return (newSupply, {{ authed with store := store2 }})

structure TransferReq where
  fromAddr : BitVec 256
  toAddr : BitVec 256
  amount : Int
  ctx : LedgerState.Context

def guardedTransfer (state : LedgerState.State) (req : TransferReq) :
    Except HostError (Unit × LedgerState.State) := do
  if ← readPaused req.ctx.storage state.store then throw (.hostError 0 1000)
  if req.amount < 0 then throw (.hostError 0 103)
  let authed ← Address.require_auth state req.fromAddr (some req.ctx)
  let fromBal ← readBalance req.ctx.storage authed.store req.fromAddr
  if fromBal < req.amount then throw (.hostError 0 100)
  let store1 ← (Storage.set req.ctx.storage authed.store .persistent balanceCodec
    req.fromAddr (fromBal - req.amount)).mapError HostError.ofStorageError
  let toBal ← readBalance req.ctx.storage store1 req.toAddr
  let store2 ← (Storage.set req.ctx.storage store1 .persistent balanceCodec
    req.toAddr (toBal + req.amount)).mapError HostError.ofStorageError
  return ((), {{ authed with store := store2 }})

/-- 1. Unauthorized `cappedMint` fails `require_auth` and rolls back atomically. -/
theorem mint_unauthorized_rollback (state : LedgerState.State) (req : MintReq)
    (hNonneg : 0 ≤ req.amount) (hNoSigned : state.signedAuthorization = none)
    (hFrames : state.auth.frames ≠ []) (hWrong : req.owner ≠ state.auth.source) :
    LedgerState.runAtomic cappedMint state req = (.error (.hostError 9 6), state) := by
  apply LedgerState.runAtomic_error
  have hNotLt : ¬ req.amount < 0 := Int.not_lt.mpr hNonneg
  simp [cappedMint, hNotLt, Address.require_auth_wrong_source (some req.ctx) hNoSigned hFrames hWrong,
    Bind.bind, Except.bind]

/-- 2. Paused token rejects `guardedTransfer` (`EnforcedPause = 1000`) and rolls back atomically. -/
theorem transfer_when_paused_rollback (state : LedgerState.State) (req : TransferReq)
    (hPaused : readPaused req.ctx.storage state.store = .ok true) :
    LedgerState.runAtomic guardedTransfer state req = (.error (.hostError 0 1000), state) := by
  apply LedgerState.runAtomic_error
  simp [guardedTransfer, hPaused, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- 3. Any successful `cappedMint` respects the configured supply cap (`newSupply ≤ cap`). -/
theorem cappedMint_respects_cap {{state next : LedgerState.State}} {{req : MintReq}} {{newSupply : Int}}
    (hOk : cappedMint state req = .ok (newSupply, next)) :
    newSupply ≤ req.cap := by
  unfold cappedMint at hOk
  split at hOk
  · contradiction
  · obtain ⟨authed, _, hOk⟩ := SacContractBalance.successfulBind hOk
    obtain ⟨supply, _, hOk⟩ := SacContractBalance.successfulBind hOk
    dsimp only at hOk
    split at hOk
    · contradiction
    · rename_i hNotGt
      obtain ⟨_, _, hOk⟩ := SacContractBalance.successfulBind hOk
      obtain ⟨_, _, hOk⟩ := SacContractBalance.successfulBind hOk
      obtain ⟨_, _, hOk⟩ := SacContractBalance.successfulBind hOk
      cases hOk
      exact Int.not_lt.mp hNotGt

/-- 4. Pure balance conservation arithmetic for distinct-account transfers. -/
theorem transfer_balance_sum_conserved (fromBal toBal amount : Int) :
    (fromBal - amount) + (toBal + amount) = fromBal + toBal := by
  omega

/-- 5. Concrete non-vacuity witness: a valid capped mint succeeds within cap. -/
theorem oz_token_nonvacuous_witness :
    ∃ (state next : LedgerState.State) (req : MintReq),
      cappedMint state req = .ok (5, next) ∧ 5 ≤ req.cap := by
  let cid : Auth.ContractId := 31#256
  let admin : BitVec 256 := 41#256
  let recipient : BitVec 256 := 51#256
  let inv : Auth.Invocation RuntimeVal := ⟨cid, "mint", []⟩
  let ctx : LedgerState.Context := {{
    storage := ⟨cid, fun _ => some .readWrite, 100, 100⟩
    source := admin
  }}
  let state : LedgerState.State := {{
    store := fun _ => none
    auth := SourceAccountAuth.State.start admin inv [.node inv []]
    contractTtl := fun _ => none
    events := #[]
    signedAuthorization := none
  }}
  let authed : LedgerState.State := {{
    state with auth := {{ state.auth with trackers := [⟨.node inv [], [[]], [⟨inv, some []⟩]⟩] }}
  }}
  let req : MintReq := ⟨admin, recipient, 5, 100, ctx⟩
  have ⟨next, hOk⟩ : ∃ next, cappedMint state req = .ok (5, next) := by
    have hAuth : Address.require_auth state req.owner (some req.ctx) = .ok authed := rfl
    have hSup : readSupply req.ctx.storage authed.store = .ok 0 := rfl
    simp only [cappedMint, show ¬ req.amount < 0 by decide, hAuth, hSup,
      show ¬ req.cap < 0 + req.amount by decide, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp [Storage.set, Storage.putContractData, readBalance, Storage.get, Storage.has,
      Storage.hasContractData, Storage.valueAt, Storage.enforce, Storage.Access.permits,
      Storage.Context.slot, Storage.updateSlot, supplyCodec, balanceCodec, req, ctx, authed, state,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  exact ⟨state, next, req, hOk, by decide⟩

#assert_module_standard_axioms

end {pascal_name}Proofs
"""


def render_proofs_for_template(template: str, pascal_name: str) -> str:
    if template == "minimal":
        return render_minimal_proofs(pascal_name)
    if template == "oz-vault":
        return render_oz_vault_proofs(pascal_name)
    if template == "oz-token":
        return render_oz_token_proofs(pascal_name)
    raise ValueError(f"unsupported template: {template}")


def render_run_sh(pascal_name: str) -> str:
    proofs_mod = f"{pascal_name}Proofs"
    return f"""#!/usr/bin/env bash
# Verification gate for {pascal_name}: stand-in drift check, forbidden-token hygiene,
# full Lake build, and uncached `#assert_module_standard_axioms` elaboration.
set -euo pipefail

cd "$(dirname "$0")"
ROOT="$(pwd)"

if [ -f "./check_standins.py" ]; then
  echo "== checking Rust extraction stand-ins"
  python3 ./check_standins.py
fi

echo "== checking Lean proof hygiene"
for f in lean/*.lean; do
  base="$(basename "$f")"
  if [ "$base" = "Audit.lean" ]; then
    continue
  fi
  if grep -nE '^[[:space:]]*([a]xiom |[u]nsafe )|\\b([s]orry|[a]dmit|[n]ative_decide)\\b' "$f"; then
    echo "error: forbidden proof escape hatch detected in $f" >&2
    exit 1
  fi
done

if ! grep -Eq '^[[:space:]]*#assert_(module_)?standard_axioms([[:space:]]|$)' "lean/{proofs_mod}.lean"; then
  echo "error: missing #assert_module_standard_axioms in lean/{proofs_mod}.lean" >&2
  exit 1
fi

cd "$ROOT/lean"
lake exe cache get || true
echo "== building {proofs_mod}"
lake build "{proofs_mod}"
echo "== auditing standard axioms on {proofs_mod}.lean"
lake env lean "{proofs_mod}.lean"
"""


def generate_scaffold(
    contract_name: str,
    target_dir: Path,
    template: str,
    soroban_lean_rev: str,
    soroban_lean_url: str = DEFAULT_SOROBAN_LEAN_URL,
) -> list[Path]:
    pascal_name = to_pascal_name(contract_name)
    snake_name = to_snake_name(contract_name)
    toolchain = detect_lean_toolchain()

    lean_dir = target_dir / "lean"
    workflows_dir = target_dir / ".github" / "workflows"
    lean_dir.mkdir(parents=True, exist_ok=True)
    workflows_dir.mkdir(parents=True, exist_ok=True)

    created: list[Path] = []

    def write_text(path: Path, content: str) -> None:
        path.write_text(content, encoding="utf-8")
        created.append(path)

    write_text(target_dir / "lean-toolchain", f"{toolchain}\n")
    write_text(lean_dir / "lean-toolchain", f"{toolchain}\n")
    write_text(
        lean_dir / "lakefile.toml",
        render_lakefile_toml(
            snake_name=snake_name,
            pascal_name=pascal_name,
            soroban_lean_rev=soroban_lean_rev,
            soroban_lean_url=soroban_lean_url,
        ),
    )
    write_text(lean_dir / "Audit.lean", "import SorobanLeanAeneas.Audit\n")
    write_text(
        lean_dir / f"{pascal_name}Proofs.lean",
        render_proofs_for_template(template, pascal_name),
    )

    run_sh_path = target_dir / "run.sh"
    write_text(run_sh_path, render_run_sh(pascal_name))
    current_mode = os.stat(run_sh_path).st_mode
    os.chmod(run_sh_path, current_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)

    workflow_content = WORKFLOW_TEMPLATE_PATH.read_text(encoding="utf-8")
    write_text(workflows_dir / "lean-verify.yml", workflow_content)

    return created


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="soroban-lean-init",
        description="Generate a turn-key Soroban Lean formal verification directory.",
    )
    parser.add_argument(
        "--contract-name",
        required=True,
        help="Contract name (kebab-case, snake_case, or PascalCase, e.g. 'oz-vault').",
    )
    parser.add_argument(
        "--target-dir",
        required=True,
        help="Output directory for the generated verification suite.",
    )
    parser.add_argument(
        "--template",
        choices=TEMPLATES,
        default="minimal",
        help="Verification starter template to generate (default: minimal).",
    )
    parser.add_argument(
        "--soroban-lean-rev",
        default=DEFAULT_SOROBAN_LEAN_REV,
        help="Git revision (commit SHA, tag, or branch) of soroban-lean to pin in lakefile.toml.",
    )
    parser.add_argument(
        "--soroban-lean-url",
        default=DEFAULT_SOROBAN_LEAN_URL,
        help="Git URL for soroban-lean in lakefile.toml.",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)
    target_dir = Path(args.target_dir).resolve()
    created = generate_scaffold(
        contract_name=args.contract_name,
        target_dir=target_dir,
        template=args.template,
        soroban_lean_rev=args.soroban_lean_rev,
        soroban_lean_url=args.soroban_lean_url,
    )
    print(f"Initialized Soroban Lean verification scaffold ({args.template}) in {target_dir}:")
    for path in created:
        print(f"  - {path.relative_to(target_dir)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
