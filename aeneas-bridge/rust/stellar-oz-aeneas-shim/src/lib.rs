//! Aeneas-extractable `#![no_std]` OpenZeppelin Stellar (`0.8.0`) shim library.
//!
//! Provides drop-in `&Env` and stateful `&mut Env` stand-ins matching OpenZeppelin
//! `stellar-access`, `stellar-contract-utils`, `stellar-governance`, `stellar-tokens`,
//! and `stellar-macros` (`0.8.0`), written without closures so Charon + Aeneas can
//! extract contracts directly into `SorobanLean.OpenZeppelin` / `SorobanLeanAeneas`.
#![no_std]

extern crate self as stellar_oz_aeneas_shim;
#[allow(unused_imports)]
extern crate soroban_sdk_aeneas_shim as soroban_sdk;

pub use soroban_sdk_aeneas_shim::Symbol;

pub mod macros {
    pub use stellar_macros_aeneas_shim::{
        default_impl, has_any_role, has_role, only_admin, only_any_role, only_owner, only_role,
        when_not_paused, when_paused,
    };
}

// ---------------------------------------------------------------------------
// 1. Role Transfer (`stellar-access::role_transfer`)
// ---------------------------------------------------------------------------

pub mod role_transfer {
    use soroban_sdk_aeneas_shim::{
        contracterror, contracttype, panic_with_error, Address, Env, IntoVal, Val,
    };

    #[contracterror]
    #[derive(Copy, Clone, Debug, Eq, PartialEq, PartialOrd, Ord)]
    #[repr(u32)]
    pub enum RoleTransferError {
        NoPendingTransfer = 2200,
        InvalidLiveUntilLedger = 2201,
        InvalidPendingAccount = 2202,
        TransferExpired = 2203,
    }

    /// Pending 2-step role/ownership transfer stored in `.temporary()` storage.
    #[contracttype]
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct PendingTransfer {
        pub address: Address,
        pub live_until_ledger: u32,
    }

    pub fn transfer_role<T>(e: &Env, new: &Address, pending_key: &T, live_until_ledger: u32)
    where
        T: IntoVal<Env, Val>,
    {
        if live_until_ledger == 0 {
            let Some(pending) = e.storage().temporary().get::<T, PendingTransfer>(pending_key)
            else {
                panic_with_error!(e, RoleTransferError::NoPendingTransfer);
            };
            if pending.address != *new {
                panic_with_error!(e, RoleTransferError::InvalidPendingAccount);
            }
            e.storage().temporary().remove(pending_key);
            return;
        }

        let current_ledger = e.ledger().sequence();
        if live_until_ledger > e.ledger().max_live_until_ledger()
            || live_until_ledger < current_ledger
        {
            panic_with_error!(e, RoleTransferError::InvalidLiveUntilLedger);
        }

        let live_for = live_until_ledger - current_ledger;
        let pending = PendingTransfer {
            address: new.clone(),
            live_until_ledger,
        };
        e.storage().temporary().set(pending_key, &pending);
        e.storage()
            .temporary()
            .extend_ttl(pending_key, live_for, live_for);
    }

    pub fn transfer_role_mut<T>(
        e: &mut Env,
        new: &Address,
        pending_key: &T,
        live_until_ledger: u32,
    ) {
        if live_until_ledger == 0 {
            let Some(pending) = e.storage_temporary_get::<T, PendingTransfer>(pending_key) else {
                panic_with_error!(e, RoleTransferError::NoPendingTransfer);
            };
            if pending.address != *new {
                panic_with_error!(e, RoleTransferError::InvalidPendingAccount);
            }
            e.storage_temporary_remove(pending_key);
            return;
        }

        let current_ledger = e.ledger().sequence();
        if live_until_ledger > e.ledger().max_live_until_ledger()
            || live_until_ledger < current_ledger
        {
            panic_with_error!(e, RoleTransferError::InvalidLiveUntilLedger);
        }

        let pending = PendingTransfer {
            address: new.clone(),
            live_until_ledger,
        };
        e.storage_temporary_set(pending_key, &pending);
    }

    pub fn has_active_pending_transfer<T>(e: &Env, pending_key: &T) -> bool
    where
        T: IntoVal<Env, Val>,
    {
        match e.storage().temporary().get::<T, PendingTransfer>(pending_key) {
            Some(pending) => {
                if e.ledger().sequence() <= pending.live_until_ledger {
                    true
                } else {
                    e.storage().temporary().remove(pending_key);
                    false
                }
            }
            None => false,
        }
    }

    pub fn has_active_pending_transfer_mut<T>(e: &mut Env, pending_key: &T) -> bool {
        match e.storage_temporary_get::<T, PendingTransfer>(pending_key) {
            Some(pending) => {
                if e.ledger().sequence() <= pending.live_until_ledger {
                    true
                } else {
                    e.storage_temporary_remove(pending_key);
                    false
                }
            }
            None => false,
        }
    }

    pub fn accept_transfer<T, U>(e: &Env, active_key: &T, pending_key: &U) -> Address
    where
        T: IntoVal<Env, Val>,
        U: IntoVal<Env, Val>,
    {
        let Some(pending) = e.storage().temporary().get::<U, PendingTransfer>(pending_key) else {
            panic_with_error!(e, RoleTransferError::NoPendingTransfer);
        };
        if e.ledger().sequence() > pending.live_until_ledger {
            panic_with_error!(e, RoleTransferError::TransferExpired);
        }
        pending.address.require_auth();
        e.storage().temporary().remove(pending_key);
        e.storage().instance().set(active_key, &pending.address);
        pending.address
    }

    pub fn accept_transfer_mut<T, U>(e: &mut Env, active_key: &T, pending_key: &U) -> Address {
        let Some(pending) = e.storage_temporary_get::<U, PendingTransfer>(pending_key) else {
            panic_with_error!(e, RoleTransferError::NoPendingTransfer);
        };
        if e.ledger().sequence() > pending.live_until_ledger {
            panic_with_error!(e, RoleTransferError::TransferExpired);
        }
        e.require_auth(&pending.address);
        e.storage_temporary_remove(pending_key);
        e.storage_instance_set(active_key, &pending.address);
        pending.address
    }
}

// ---------------------------------------------------------------------------
// 2. Ownable (`stellar-access::ownable`)
// ---------------------------------------------------------------------------

pub mod ownable {
    use soroban_sdk_aeneas_shim::{
        contracterror, contractevent, contracttrait, contracttype, panic_with_error, Address, Env,
    };

    use crate::role_transfer::{
        accept_transfer, accept_transfer_mut, has_active_pending_transfer,
        has_active_pending_transfer_mut, transfer_role, transfer_role_mut,
    };

    #[contracterror]
    #[derive(Copy, Clone, Debug, Eq, PartialEq, PartialOrd, Ord)]
    #[repr(u32)]
    pub enum OwnableError {
        OwnerNotSet = 2100,
        TransferInProgress = 2101,
        OwnerAlreadySet = 2102,
    }

    #[contracttype]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum OwnableStorageKey {
        Owner,
        PendingOwner,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct OwnershipTransfer {
        pub old_owner: Address,
        pub new_owner: Address,
        pub live_until_ledger: u32,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct OwnershipTransferCompleted {
        pub new_owner: Address,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct OwnershipRenounced {
        pub old_owner: Address,
    }

    pub fn emit_ownership_transfer(
        e: &Env,
        old_owner: &Address,
        new_owner: &Address,
        live_until_ledger: u32,
    ) {
        OwnershipTransfer {
            old_owner: old_owner.clone(),
            new_owner: new_owner.clone(),
            live_until_ledger,
        }
        .publish(e);
    }

    pub fn emit_ownership_transfer_completed(e: &Env, new_owner: &Address) {
        OwnershipTransferCompleted {
            new_owner: new_owner.clone(),
        }
        .publish(e);
    }

    pub fn emit_ownership_renounced(e: &Env, old_owner: &Address) {
        OwnershipRenounced {
            old_owner: old_owner.clone(),
        }
        .publish(e);
    }

    pub fn get_owner(e: &Env) -> Option<Address> {
        e.storage()
            .instance()
            .get::<OwnableStorageKey, Address>(&OwnableStorageKey::Owner)
    }

    pub fn set_owner(e: &Env, owner: &Address) {
        if e.storage().instance().has(&OwnableStorageKey::Owner) {
            panic_with_error!(e, OwnableError::OwnerAlreadySet);
        }
        e.storage().instance().set(&OwnableStorageKey::Owner, owner);
    }

    pub fn set_owner_mut(e: &mut Env, owner: &Address) {
        if e.storage_instance_has(&OwnableStorageKey::Owner) {
            panic_with_error!(e, OwnableError::OwnerAlreadySet);
        }
        e.storage_instance_set(&OwnableStorageKey::Owner, owner);
    }

    pub fn enforce_owner_auth(e: &Env) -> Address {
        let Some(owner) = get_owner(e) else {
            panic_with_error!(e, OwnableError::OwnerNotSet);
        };
        owner.require_auth();
        owner
    }

    pub fn enforce_owner_auth_mut(e: &mut Env) -> Address {
        let Some(owner) = e.storage_instance_get::<OwnableStorageKey, Address>(&OwnableStorageKey::Owner)
        else {
            panic_with_error!(e, OwnableError::OwnerNotSet);
        };
        e.require_auth(&owner);
        owner
    }

    pub fn transfer_ownership(e: &Env, new_owner: &Address, live_until_ledger: u32) {
        let owner = enforce_owner_auth(e);
        transfer_role(
            e,
            new_owner,
            &OwnableStorageKey::PendingOwner,
            live_until_ledger,
        );
        emit_ownership_transfer(e, &owner, new_owner, live_until_ledger);
    }

    pub fn transfer_ownership_mut(e: &mut Env, new_owner: &Address, live_until_ledger: u32) {
        let owner = enforce_owner_auth_mut(e);
        transfer_role_mut(
            e,
            new_owner,
            &OwnableStorageKey::PendingOwner,
            live_until_ledger,
        );
        emit_ownership_transfer(e, &owner, new_owner, live_until_ledger);
    }

    pub fn accept_ownership(e: &Env) {
        let new_owner = accept_transfer(
            e,
            &OwnableStorageKey::Owner,
            &OwnableStorageKey::PendingOwner,
        );
        emit_ownership_transfer_completed(e, &new_owner);
    }

    pub fn accept_ownership_mut(e: &mut Env) {
        let new_owner = accept_transfer_mut(
            e,
            &OwnableStorageKey::Owner,
            &OwnableStorageKey::PendingOwner,
        );
        emit_ownership_transfer_completed(e, &new_owner);
    }

    pub fn renounce_ownership(e: &Env) {
        let owner = enforce_owner_auth(e);
        if has_active_pending_transfer(e, &OwnableStorageKey::PendingOwner) {
            panic_with_error!(e, OwnableError::TransferInProgress);
        }
        e.storage().instance().remove(&OwnableStorageKey::Owner);
        emit_ownership_renounced(e, &owner);
    }

    pub fn renounce_ownership_mut(e: &mut Env) {
        let owner = enforce_owner_auth_mut(e);
        if has_active_pending_transfer_mut(e, &OwnableStorageKey::PendingOwner) {
            panic_with_error!(e, OwnableError::TransferInProgress);
        }
        e.storage_instance_remove(&OwnableStorageKey::Owner);
        emit_ownership_renounced(e, &owner);
    }

    #[contracttrait]
    pub trait Ownable {
        fn get_owner(e: &Env) -> Option<Address> {
            get_owner(e)
        }
        fn transfer_ownership(e: &Env, new_owner: Address, live_until_ledger: u32) {
            transfer_ownership(e, &new_owner, live_until_ledger);
        }
        fn accept_ownership(e: &Env) {
            accept_ownership(e);
        }
        fn renounce_ownership(e: &Env) {
            renounce_ownership(e);
        }
    }
}

// ---------------------------------------------------------------------------
// 3. Access Control (`stellar-access::access_control`)
// ---------------------------------------------------------------------------

pub mod access_control {
    use soroban_sdk_aeneas_shim::{
        contracterror, contractevent, contracttrait, contracttype, panic_with_error, Address, Env,
        Symbol, Vec,
    };

    use crate::role_transfer::{
        accept_transfer, accept_transfer_mut, has_active_pending_transfer, transfer_role,
        transfer_role_mut,
    };

    const DAY_IN_LEDGERS: u32 = 17280;
    pub const ROLE_EXTEND_AMOUNT: u32 = 90 * DAY_IN_LEDGERS;
    pub const ROLE_TTL_THRESHOLD: u32 = ROLE_EXTEND_AMOUNT - DAY_IN_LEDGERS;
    pub const MAX_ROLES: u32 = 256;

    #[contracterror]
    #[derive(Copy, Clone, Debug, Eq, PartialEq, PartialOrd, Ord)]
    #[repr(u32)]
    pub enum AccessControlError {
        Unauthorized = 2000,
        AdminNotSet = 2001,
        IndexOutOfBounds = 2002,
        AdminRoleNotFound = 2003,
        RoleCountIsNotZero = 2004,
        RoleNotFound = 2005,
        AdminAlreadySet = 2006,
        RoleNotHeld = 2007,
        RoleIsEmpty = 2008,
        TransferInProgress = 2009,
        MaxRolesExceeded = 2010,
    }

    #[contracttype]
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct RoleAccountKey {
        pub role: Symbol,
        pub index: u32,
    }

    #[contracttype]
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum AccessControlStorageKey {
        ExistingRoles,
        RoleAccounts(RoleAccountKey),
        HasRole(Address, Symbol),
        RoleAccountsCount(Symbol),
        RoleAdmin(Symbol),
        Admin,
        PendingAdmin,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct RoleGranted {
        #[topic]
        pub role: Symbol,
        #[topic]
        pub account: Address,
        pub caller: Address,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct RoleRevoked {
        #[topic]
        pub role: Symbol,
        #[topic]
        pub account: Address,
        pub caller: Address,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct RoleAdminChanged {
        #[topic]
        pub role: Symbol,
        pub previous_admin_role: Symbol,
        pub new_admin_role: Symbol,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct AdminTransferInitiated {
        #[topic]
        pub current_admin: Address,
        pub new_admin: Address,
        pub live_until_ledger: u32,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct AdminTransferCompleted {
        #[topic]
        pub new_admin: Address,
        pub previous_admin: Address,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct AdminRenounced {
        #[topic]
        pub admin: Address,
    }

    pub fn fail_unauthorized(e: &Env) -> ! {
        panic_with_error!(e, AccessControlError::Unauthorized)
    }

    pub fn has_role(e: &Env, account: &Address, role: &Symbol) -> Option<u32> {
        let key = AccessControlStorageKey::HasRole(account.clone(), role.clone());
        match e.storage().persistent().get::<_, u32>(&key) {
            Some(idx) => {
                e.storage()
                    .persistent()
                    .extend_ttl(&key, ROLE_TTL_THRESHOLD, ROLE_EXTEND_AMOUNT);
                Some(idx)
            }
            None => None,
        }
    }

    pub fn get_admin(e: &Env) -> Option<Address> {
        e.storage()
            .instance()
            .get(&AccessControlStorageKey::Admin)
    }

    pub fn get_role_member_count(e: &Env, role: &Symbol) -> u32 {
        let count_key = AccessControlStorageKey::RoleAccountsCount(role.clone());
        if let Some(count) = e.storage().persistent().get(&count_key) {
            e.storage()
                .persistent()
                .extend_ttl(&count_key, ROLE_TTL_THRESHOLD, ROLE_EXTEND_AMOUNT);
            count
        } else {
            0
        }
    }

    pub fn get_role_member(e: &Env, role: &Symbol, index: u32) -> Address {
        let key = AccessControlStorageKey::RoleAccounts(RoleAccountKey {
            role: role.clone(),
            index,
        });
        if let Some(account) = e.storage().persistent().get(&key) {
            e.storage()
                .persistent()
                .extend_ttl(&key, ROLE_TTL_THRESHOLD, ROLE_EXTEND_AMOUNT);
            account
        } else {
            panic_with_error!(e, AccessControlError::IndexOutOfBounds)
        }
    }

    pub fn get_role_admin(e: &Env, role: &Symbol) -> Option<Symbol> {
        let key = AccessControlStorageKey::RoleAdmin(role.clone());
        match e.storage().persistent().get::<_, Symbol>(&key) {
            Some(admin_role) => {
                e.storage()
                    .persistent()
                    .extend_ttl(&key, ROLE_TTL_THRESHOLD, ROLE_EXTEND_AMOUNT);
                Some(admin_role)
            }
            None => None,
        }
    }

    pub fn get_existing_roles(e: &Env) -> Vec<Symbol> {
        let key = AccessControlStorageKey::ExistingRoles;
        if let Some(existing_roles) = e.storage().persistent().get(&key) {
            e.storage()
                .persistent()
                .extend_ttl(&key, ROLE_TTL_THRESHOLD, ROLE_EXTEND_AMOUNT);
            existing_roles
        } else {
            Vec::new(e)
        }
    }

    pub fn set_admin(e: &Env, admin: &Address) {
        if e.storage().instance().has(&AccessControlStorageKey::Admin) {
            panic_with_error!(e, AccessControlError::AdminAlreadySet);
        }
        e.storage()
            .instance()
            .set(&AccessControlStorageKey::Admin, admin);
    }

    pub fn set_admin_mut(e: &mut Env, admin: &Address) {
        if e.storage_instance_has(&AccessControlStorageKey::Admin) {
            panic_with_error!(e, AccessControlError::AdminAlreadySet);
        }
        e.storage_instance_set(&AccessControlStorageKey::Admin, admin);
    }

    pub fn enforce_admin_auth(e: &Env) -> Address {
        let Some(admin) = get_admin(e) else {
            panic_with_error!(e, AccessControlError::AdminNotSet);
        };
        admin.require_auth();
        admin
    }

    pub fn enforce_admin_auth_mut(e: &mut Env) -> Address {
        let Some(admin) =
            e.storage_instance_get::<AccessControlStorageKey, Address>(&AccessControlStorageKey::Admin)
        else {
            panic_with_error!(e, AccessControlError::AdminNotSet);
        };
        e.require_auth(&admin);
        admin
    }

    pub fn ensure_role(e: &Env, role: &Symbol, caller: &Address) {
        if has_role(e, caller, role).is_none() {
            panic_with_error!(e, AccessControlError::Unauthorized);
        }
    }

    pub fn ensure_if_admin_or_admin_role(e: &Env, role: &Symbol, caller: &Address) {
        let is_admin = match get_admin(e) {
            Some(admin) => caller == &admin,
            None => false,
        };
        let is_admin_role = match get_role_admin(e, role) {
            Some(admin_role) => has_role(e, caller, &admin_role).is_some(),
            None => false,
        };
        if !is_admin && !is_admin_role {
            panic_with_error!(e, AccessControlError::Unauthorized);
        }
    }

    pub fn add_to_role_enumeration(e: &Env, account: &Address, role: &Symbol) {
        let count_key = AccessControlStorageKey::RoleAccountsCount(role.clone());
        let count: u32 = e.storage().persistent().get(&count_key).unwrap_or(0);

        if count == 0 {
            let mut existing_roles = get_existing_roles(e);
            if existing_roles.len() == MAX_ROLES {
                panic_with_error!(e, AccessControlError::MaxRolesExceeded);
            }
            existing_roles.push_back(role.clone());
            e.storage()
                .persistent()
                .set(&AccessControlStorageKey::ExistingRoles, &existing_roles);
        }

        let new_key = AccessControlStorageKey::RoleAccounts(RoleAccountKey {
            role: role.clone(),
            index: count,
        });
        e.storage().persistent().set(&new_key, account);

        let has_role_key = AccessControlStorageKey::HasRole(account.clone(), role.clone());
        e.storage().persistent().set(&has_role_key, &count);
        e.storage().persistent().set(&count_key, &(count + 1));
    }

    pub fn remove_from_role_enumeration(e: &Env, account: &Address, role: &Symbol) {
        let count_key = AccessControlStorageKey::RoleAccountsCount(role.clone());
        let count: u32 = e.storage().persistent().get(&count_key).unwrap_or(0);
        if count == 0 {
            panic_with_error!(e, AccessControlError::RoleIsEmpty);
        }

        let removed_has_key = AccessControlStorageKey::HasRole(account.clone(), role.clone());
        let Some(removed_index) = e.storage().persistent().get::<_, u32>(&removed_has_key) else {
            panic_with_error!(e, AccessControlError::RoleNotHeld);
        };

        let last_index = count - 1;
        let last_key = AccessControlStorageKey::RoleAccounts(RoleAccountKey {
            role: role.clone(),
            index: last_index,
        });

        if removed_index != last_index {
            let Some(last_account) = e.storage().persistent().get::<_, Address>(&last_key) else {
                panic_with_error!(e, AccessControlError::IndexOutOfBounds);
            };
            let removed_key = AccessControlStorageKey::RoleAccounts(RoleAccountKey {
                role: role.clone(),
                index: removed_index,
            });
            e.storage().persistent().set(&removed_key, &last_account);

            let last_has_key =
                AccessControlStorageKey::HasRole(last_account.clone(), role.clone());
            e.storage()
                .persistent()
                .set(&last_has_key, &removed_index);
        }

        e.storage().persistent().remove(&last_key);
        e.storage().persistent().remove(&removed_has_key);
        e.storage().persistent().set(&count_key, &last_index);

        if last_index == 0 {
            let mut existing_roles = get_existing_roles(e);
            let len = existing_roles.len();
            let mut i = 0u32;
            while i < len {
                if let Some(r) = existing_roles.get(i) {
                    if r == *role {
                        existing_roles.remove(i);
                        e.storage()
                            .persistent()
                            .set(&AccessControlStorageKey::ExistingRoles, &existing_roles);
                        break;
                    }
                }
                i += 1;
            }
        }
    }

    pub fn grant_role_no_auth(e: &Env, account: &Address, role: &Symbol, caller: &Address) {
        if has_role(e, account, role).is_some() {
            return;
        }
        add_to_role_enumeration(e, account, role);
        RoleGranted {
            role: role.clone(),
            account: account.clone(),
            caller: caller.clone(),
        }
        .publish(e);
    }

    pub fn grant_role(e: &Env, account: &Address, role: &Symbol, caller: &Address) {
        caller.require_auth();
        ensure_if_admin_or_admin_role(e, role, caller);
        grant_role_no_auth(e, account, role, caller);
    }

    pub fn revoke_role_no_auth(e: &Env, account: &Address, role: &Symbol, caller: &Address) {
        if has_role(e, account, role).is_none() {
            panic_with_error!(e, AccessControlError::RoleNotHeld);
        }
        remove_from_role_enumeration(e, account, role);
        let key = AccessControlStorageKey::HasRole(account.clone(), role.clone());
        e.storage().persistent().remove(&key);
        RoleRevoked {
            role: role.clone(),
            account: account.clone(),
            caller: caller.clone(),
        }
        .publish(e);
    }

    pub fn revoke_role(e: &Env, account: &Address, role: &Symbol, caller: &Address) {
        caller.require_auth();
        ensure_if_admin_or_admin_role(e, role, caller);
        revoke_role_no_auth(e, account, role, caller);
    }

    pub fn renounce_role(e: &Env, role: &Symbol, caller: &Address) {
        caller.require_auth();
        if has_role(e, caller, role).is_none() {
            panic_with_error!(e, AccessControlError::RoleNotHeld);
        }
        remove_from_role_enumeration(e, caller, role);
        let key = AccessControlStorageKey::HasRole(caller.clone(), role.clone());
        e.storage().persistent().remove(&key);
        RoleRevoked {
            role: role.clone(),
            account: caller.clone(),
            caller: caller.clone(),
        }
        .publish(e);
    }

    pub fn set_role_admin_no_auth(e: &Env, role: &Symbol, admin_role: &Symbol) {
        let key = AccessControlStorageKey::RoleAdmin(role.clone());
        let previous_admin_role = match e.storage().persistent().get::<_, Symbol>(&key) {
            Some(prev) => prev,
            None => Symbol::new(e, ""),
        };
        e.storage().persistent().set(&key, admin_role);
        RoleAdminChanged {
            role: role.clone(),
            previous_admin_role,
            new_admin_role: admin_role.clone(),
        }
        .publish(e);
    }

    pub fn set_role_admin(e: &Env, role: &Symbol, admin_role: &Symbol) {
        let _ = enforce_admin_auth(e);
        set_role_admin_no_auth(e, role, admin_role);
    }

    pub fn transfer_admin_role(e: &Env, new_admin: &Address, live_until_ledger: u32) {
        let admin = enforce_admin_auth(e);
        transfer_role(
            e,
            new_admin,
            &AccessControlStorageKey::PendingAdmin,
            live_until_ledger,
        );
        AdminTransferInitiated {
            current_admin: admin,
            new_admin: new_admin.clone(),
            live_until_ledger,
        }
        .publish(e);
    }

    pub fn transfer_admin_role_mut(e: &mut Env, new_admin: &Address, live_until_ledger: u32) {
        let admin = enforce_admin_auth_mut(e);
        transfer_role_mut(
            e,
            new_admin,
            &AccessControlStorageKey::PendingAdmin,
            live_until_ledger,
        );
        AdminTransferInitiated {
            current_admin: admin,
            new_admin: new_admin.clone(),
            live_until_ledger,
        }
        .publish(e);
    }

    pub fn accept_admin_transfer(e: &Env) {
        let Some(previous_admin) = get_admin(e) else {
            panic_with_error!(e, AccessControlError::AdminNotSet);
        };
        let new_admin = accept_transfer(
            e,
            &AccessControlStorageKey::Admin,
            &AccessControlStorageKey::PendingAdmin,
        );
        AdminTransferCompleted {
            new_admin,
            previous_admin,
        }
        .publish(e);
    }

    pub fn accept_admin_transfer_mut(e: &mut Env) {
        let Some(previous_admin) =
            e.storage_instance_get::<AccessControlStorageKey, Address>(&AccessControlStorageKey::Admin)
        else {
            panic_with_error!(e, AccessControlError::AdminNotSet);
        };
        let new_admin = accept_transfer_mut(
            e,
            &AccessControlStorageKey::Admin,
            &AccessControlStorageKey::PendingAdmin,
        );
        AdminTransferCompleted {
            new_admin,
            previous_admin,
        }
        .publish(e);
    }

    pub fn renounce_admin(e: &Env) {
        let admin = enforce_admin_auth(e);
        if has_active_pending_transfer(e, &AccessControlStorageKey::PendingAdmin) {
            panic_with_error!(e, AccessControlError::TransferInProgress);
        }
        e.storage()
            .instance()
            .remove(&AccessControlStorageKey::Admin);
        AdminRenounced { admin }.publish(e);
    }

    #[contracttrait]
    pub trait AccessControl {
        fn has_role(e: &Env, account: Address, role: Symbol) -> Option<u32> {
            has_role(e, &account, &role)
        }
        fn get_existing_roles(e: &Env) -> Vec<Symbol> {
            get_existing_roles(e)
        }
        fn get_role_member_count(e: &Env, role: Symbol) -> u32 {
            get_role_member_count(e, &role)
        }
        fn get_role_member(e: &Env, role: Symbol, index: u32) -> Address {
            get_role_member(e, &role, index)
        }
        fn get_role_admin(e: &Env, role: Symbol) -> Option<Symbol> {
            get_role_admin(e, &role)
        }
        fn get_admin(e: &Env) -> Option<Address> {
            get_admin(e)
        }
        fn grant_role(e: &Env, account: Address, role: Symbol, caller: Address) {
            grant_role(e, &account, &role, &caller);
        }
        fn revoke_role(e: &Env, account: Address, role: Symbol, caller: Address) {
            revoke_role(e, &account, &role, &caller);
        }
        fn renounce_role(e: &Env, role: Symbol, caller: Address) {
            renounce_role(e, &role, &caller);
        }
        fn transfer_admin_role(e: &Env, new_admin: Address, live_until_ledger: u32) {
            transfer_admin_role(e, &new_admin, live_until_ledger);
        }
        fn accept_admin_transfer(e: &Env) {
            accept_admin_transfer(e);
        }
        fn set_role_admin(e: &Env, role: Symbol, admin_role: Symbol) {
            set_role_admin(e, &role, &admin_role);
        }
        fn renounce_admin(e: &Env) {
            renounce_admin(e);
        }
    }
}

// ---------------------------------------------------------------------------
// 4. Pausable (`stellar-contract-utils::pausable`)
// ---------------------------------------------------------------------------

pub mod pausable {
    use soroban_sdk_aeneas_shim::{
        contracterror, contractevent, contracttrait, contracttype, panic_with_error, Address, Env,
    };

    #[contracterror]
    #[derive(Copy, Clone, Debug, Eq, PartialEq, PartialOrd, Ord)]
    #[repr(u32)]
    pub enum PausableError {
        EnforcedPause = 1000,
        ExpectedPause = 1001,
    }

    #[contracttype]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum PausableStorageKey {
        Paused,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct Paused {}

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct Unpaused {}

    pub fn emit_paused(e: &Env) {
        Paused {}.publish(e);
    }

    pub fn emit_unpaused(e: &Env) {
        Unpaused {}.publish(e);
    }

    pub fn paused(e: &Env) -> bool {
        e.storage()
            .instance()
            .get(&PausableStorageKey::Paused)
            .unwrap_or(false)
    }

    pub fn when_not_paused(e: &Env) {
        if paused(e) {
            panic_with_error!(e, PausableError::EnforcedPause);
        }
    }

    pub fn when_paused(e: &Env) {
        if !paused(e) {
            panic_with_error!(e, PausableError::ExpectedPause);
        }
    }

    pub fn pause(e: &Env) {
        when_not_paused(e);
        e.storage().instance().set(&PausableStorageKey::Paused, &true);
        emit_paused(e);
    }

    pub fn pause_mut(e: &mut Env) {
        when_not_paused(e);
        e.storage_instance_set(&PausableStorageKey::Paused, &true);
        emit_paused(e);
    }

    pub fn unpause(e: &Env) {
        when_paused(e);
        e.storage()
            .instance()
            .set(&PausableStorageKey::Paused, &false);
        emit_unpaused(e);
    }

    pub fn unpause_mut(e: &mut Env) {
        when_paused(e);
        e.storage_instance_set(&PausableStorageKey::Paused, &false);
        emit_unpaused(e);
    }

    #[contracttrait]
    pub trait Pausable {
        fn paused(e: &Env) -> bool {
            paused(e)
        }
        fn pause(e: &Env, caller: Address);
        fn unpause(e: &Env, caller: Address);
    }
}

// ---------------------------------------------------------------------------
// 5. Upgradeable (`stellar-contract-utils::upgradeable`)
// ---------------------------------------------------------------------------

pub mod upgradeable {
    use soroban_sdk_aeneas_shim::{
        contractclient, contracttype, Address, BytesN, ContractExecutable, Env,
    };

    #[contractclient(name = "UpgradeableClient")]
    pub trait Upgradeable {
        fn upgrade(e: &Env, new_wasm_hash: BytesN<32>, operator: Address);
    }

    #[contracttype]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum UpgradeableStorageKey {
        SchemaVersion,
    }

    pub fn get_schema_version(e: &Env) -> u32 {
        e.storage()
            .instance()
            .get(&UpgradeableStorageKey::SchemaVersion)
            .unwrap_or(0)
    }

    pub fn set_schema_version(e: &Env, version: u32) {
        e.storage()
            .instance()
            .set(&UpgradeableStorageKey::SchemaVersion, &version);
    }

    pub fn set_schema_version_mut(e: &mut Env, version: u32) {
        e.storage_instance_set(&UpgradeableStorageKey::SchemaVersion, &version);
    }

    pub fn upgrade(e: &Env, new_wasm_hash: &BytesN<32>) {
        e.deployer()
            .update_current_contract(ContractExecutable::Wasm(new_wasm_hash.clone()));
    }

    pub fn upgrade_mut(e: &mut Env, new_wasm_hash: &BytesN<32>) {
        e.update_current_contract(ContractExecutable::Wasm(new_wasm_hash.clone()));
    }
}

// ---------------------------------------------------------------------------
// 6. Timelock (`stellar-governance::timelock`)
// ---------------------------------------------------------------------------

pub mod timelock {
    use soroban_sdk_aeneas_shim::{
        contracterror, contractevent, contracttrait, contracttype, panic_with_error, xdr::ToXdr,
        Address, Bytes, BytesN, Env, Symbol, Val, Vec,
    };

    const DAY_IN_LEDGERS: u32 = 17280;
    pub const TIMELOCK_EXTEND_AMOUNT: u32 = 30 * DAY_IN_LEDGERS;
    pub const TIMELOCK_TTL_THRESHOLD: u32 = TIMELOCK_EXTEND_AMOUNT - DAY_IN_LEDGERS;
    pub const UNSET_LEDGER: u32 = 0;
    pub const DONE_LEDGER: u32 = 1;

    #[contracterror]
    #[derive(Copy, Clone, Debug, Eq, PartialEq, PartialOrd, Ord)]
    #[repr(u32)]
    pub enum TimelockError {
        OperationAlreadyScheduled = 4000,
        InsufficientDelay = 4001,
        InvalidOperationState = 4002,
        UnexecutedPredecessor = 4003,
        Unauthorized = 4004,
        MinDelayNotSet = 4005,
        OperationNotScheduled = 4006,
    }

    #[contracttype]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct Operation {
        pub target: Address,
        pub function: Symbol,
        pub args: Vec<Val>,
        pub predecessor: BytesN<32>,
        pub salt: BytesN<32>,
    }

    #[contracttype]
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    #[repr(u32)]
    pub enum OperationState {
        Unset,
        Waiting,
        Ready,
        Done,
    }

    #[contracttype]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub enum TimelockStorageKey {
        MinDelay,
        OperationLedger(BytesN<32>),
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct MinDelayChanged {
        pub old_delay: u32,
        pub new_delay: u32,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct OperationScheduled {
        #[topic]
        pub id: BytesN<32>,
        #[topic]
        pub target: Address,
        pub function: Symbol,
        pub args: Vec<Val>,
        pub predecessor: BytesN<32>,
        pub salt: BytesN<32>,
        pub delay: u32,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct OperationExecuted {
        #[topic]
        pub id: BytesN<32>,
        #[topic]
        pub target: Address,
        pub function: Symbol,
        pub args: Vec<Val>,
        pub predecessor: BytesN<32>,
        pub salt: BytesN<32>,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct OperationCancelled {
        #[topic]
        pub id: BytesN<32>,
    }

    pub fn get_min_delay(e: &Env) -> u32 {
        match e.storage().instance().get(&TimelockStorageKey::MinDelay) {
            Some(delay) => delay,
            None => panic_with_error!(e, TimelockError::MinDelayNotSet),
        }
    }

    pub fn set_min_delay(e: &Env, min_delay: u32) {
        let old_delay = e
            .storage()
            .instance()
            .get::<_, u32>(&TimelockStorageKey::MinDelay)
            .unwrap_or(0);
        e.storage()
            .instance()
            .set(&TimelockStorageKey::MinDelay, &min_delay);
        MinDelayChanged {
            old_delay,
            new_delay: min_delay,
        }
        .publish(e);
    }

    pub fn set_min_delay_mut(e: &mut Env, min_delay: u32) {
        let old_delay = e
            .storage_instance_get::<_, u32>(&TimelockStorageKey::MinDelay)
            .unwrap_or(0);
        e.storage_instance_set(&TimelockStorageKey::MinDelay, &min_delay);
        MinDelayChanged {
            old_delay,
            new_delay: min_delay,
        }
        .publish(e);
    }

    pub fn get_operation_ledger(e: &Env, operation_id: &BytesN<32>) -> u32 {
        let key = TimelockStorageKey::OperationLedger(operation_id.clone());
        if let Some(ready_ledger) = e.storage().persistent().get::<_, u32>(&key) {
            e.storage().persistent().extend_ttl(
                &key,
                TIMELOCK_TTL_THRESHOLD,
                TIMELOCK_EXTEND_AMOUNT,
            );
            ready_ledger
        } else {
            UNSET_LEDGER
        }
    }

    pub fn get_operation_state(e: &Env, operation_id: &BytesN<32>) -> OperationState {
        let ready_ledger = get_operation_ledger(e, operation_id);
        let current_ledger = e.ledger().sequence();

        if ready_ledger == UNSET_LEDGER {
            OperationState::Unset
        } else if ready_ledger == DONE_LEDGER {
            OperationState::Done
        } else if ready_ledger > current_ledger {
            OperationState::Waiting
        } else {
            OperationState::Ready
        }
    }

    pub fn operation_exists(e: &Env, operation_id: &BytesN<32>) -> bool {
        get_operation_state(e, operation_id) != OperationState::Unset
    }

    pub fn is_operation_pending(e: &Env, operation_id: &BytesN<32>) -> bool {
        let state = get_operation_state(e, operation_id);
        state == OperationState::Waiting || state == OperationState::Ready
    }

    pub fn is_operation_ready(e: &Env, operation_id: &BytesN<32>) -> bool {
        get_operation_state(e, operation_id) == OperationState::Ready
    }

    pub fn is_operation_done(e: &Env, operation_id: &BytesN<32>) -> bool {
        get_operation_state(e, operation_id) == OperationState::Done
    }

    pub fn hash_operation(e: &Env, operation: &Operation) -> BytesN<32> {
        let mut data = Bytes::new(e);
        data.append(&operation.target.clone().to_xdr(e));
        data.append(&operation.function.clone().to_xdr(e));
        data.append(&operation.args.clone().to_xdr(e));
        data.append(&Bytes::from(&operation.predecessor));
        data.append(&Bytes::from(&operation.salt));
        e.crypto().keccak256(&data)
    }

    pub fn schedule_operation(e: &Env, operation: &Operation, delay: u32) -> BytesN<32> {
        let id = hash_operation(e, operation);
        if operation_exists(e, &id) {
            panic_with_error!(e, TimelockError::OperationAlreadyScheduled);
        }
        let min_delay = get_min_delay(e);
        if delay < min_delay {
            panic_with_error!(e, TimelockError::InsufficientDelay);
        }
        let ready_ledger = e.ledger().sequence().saturating_add(delay);
        let key = TimelockStorageKey::OperationLedger(id.clone());
        e.storage().persistent().set(&key, &ready_ledger);
        OperationScheduled {
            id: id.clone(),
            target: operation.target.clone(),
            function: operation.function.clone(),
            args: operation.args.clone(),
            predecessor: operation.predecessor.clone(),
            salt: operation.salt.clone(),
            delay,
        }
        .publish(e);
        id
    }

    pub fn schedule_operation_mut(e: &mut Env, operation: &Operation, delay: u32) -> BytesN<32> {
        let id = hash_operation(e, operation);
        if operation_exists(e, &id) {
            panic_with_error!(e, TimelockError::OperationAlreadyScheduled);
        }
        let min_delay = get_min_delay(e);
        if delay < min_delay {
            panic_with_error!(e, TimelockError::InsufficientDelay);
        }
        let ready_ledger = e.ledger().sequence().saturating_add(delay);
        let key = TimelockStorageKey::OperationLedger(id.clone());
        e.storage_persistent_set(&key, &ready_ledger);
        OperationScheduled {
            id: id.clone(),
            target: operation.target.clone(),
            function: operation.function.clone(),
            args: operation.args.clone(),
            predecessor: operation.predecessor.clone(),
            salt: operation.salt.clone(),
            delay,
        }
        .publish(e);
        id
    }

    pub fn set_execute_operation(e: &Env, operation: &Operation) {
        let id = hash_operation(e, operation);
        if !is_operation_ready(e, &id) {
            panic_with_error!(e, TimelockError::InvalidOperationState);
        }
        let no_predecessor = BytesN::<32>::from_array(e, &[0u8; 32]);
        if operation.predecessor != no_predecessor && !is_operation_done(e, &operation.predecessor)
        {
            panic_with_error!(e, TimelockError::UnexecutedPredecessor);
        }
        let key = TimelockStorageKey::OperationLedger(id.clone());
        e.storage().persistent().set(&key, &DONE_LEDGER);
        OperationExecuted {
            id,
            target: operation.target.clone(),
            function: operation.function.clone(),
            args: operation.args.clone(),
            predecessor: operation.predecessor.clone(),
            salt: operation.salt.clone(),
        }
        .publish(e);
    }

    pub fn set_execute_operation_mut(e: &mut Env, operation: &Operation) {
        let id = hash_operation(e, operation);
        if !is_operation_ready(e, &id) {
            panic_with_error!(e, TimelockError::InvalidOperationState);
        }
        let no_predecessor = BytesN::<32>::from_array(e, &[0u8; 32]);
        if operation.predecessor != no_predecessor && !is_operation_done(e, &operation.predecessor)
        {
            panic_with_error!(e, TimelockError::UnexecutedPredecessor);
        }
        let key = TimelockStorageKey::OperationLedger(id.clone());
        e.storage_persistent_set(&key, &DONE_LEDGER);
        OperationExecuted {
            id,
            target: operation.target.clone(),
            function: operation.function.clone(),
            args: operation.args.clone(),
            predecessor: operation.predecessor.clone(),
            salt: operation.salt.clone(),
        }
        .publish(e);
    }

    pub fn execute_operation(e: &Env, operation: &Operation) -> Val {
        set_execute_operation(e, operation);
        e.invoke_contract::<Val>(&operation.target, &operation.function, operation.args.clone())
    }

    pub fn cancel_operation(e: &Env, operation_id: &BytesN<32>) {
        if !is_operation_pending(e, operation_id) {
            panic_with_error!(e, TimelockError::InvalidOperationState);
        }
        let key = TimelockStorageKey::OperationLedger(operation_id.clone());
        e.storage().persistent().remove(&key);
        OperationCancelled {
            id: operation_id.clone(),
        }
        .publish(e);
    }

    pub fn cancel_operation_mut(e: &mut Env, operation_id: &BytesN<32>) {
        if !is_operation_pending(e, operation_id) {
            panic_with_error!(e, TimelockError::InvalidOperationState);
        }
        let key = TimelockStorageKey::OperationLedger(operation_id.clone());
        e.storage_persistent_remove(&key);
        OperationCancelled {
            id: operation_id.clone(),
        }
        .publish(e);
    }

    #[contracttrait]
    pub trait Timelock {
        fn get_min_delay(e: &Env) -> u32 {
            get_min_delay(e)
        }
        fn hash_operation(
            e: &Env,
            target: Address,
            function: Symbol,
            args: Vec<Val>,
            predecessor: BytesN<32>,
            salt: BytesN<32>,
        ) -> BytesN<32> {
            let operation = Operation {
                target,
                function,
                args,
                predecessor,
                salt,
            };
            hash_operation(e, &operation)
        }
        fn get_operation_ledger(e: &Env, operation_id: BytesN<32>) -> u32 {
            get_operation_ledger(e, &operation_id)
        }
        fn get_operation_state(e: &Env, operation_id: BytesN<32>) -> OperationState {
            get_operation_state(e, &operation_id)
        }
        #[allow(clippy::too_many_arguments)]
        fn schedule(
            e: &Env,
            target: Address,
            function: Symbol,
            args: Vec<Val>,
            predecessor: BytesN<32>,
            salt: BytesN<32>,
            delay: u32,
            proposer: Address,
        ) -> BytesN<32>;
        fn execute(
            e: &Env,
            target: Address,
            function: Symbol,
            args: Vec<Val>,
            predecessor: BytesN<32>,
            salt: BytesN<32>,
            executor: Option<Address>,
        ) -> Val;
        fn cancel(e: &Env, operation_id: BytesN<32>, canceller: Address);
        fn update_delay(e: &Env, new_delay: u32, operator: Address);
    }
}

// ---------------------------------------------------------------------------
// 7. Fixed-Point Math (`stellar-contract-utils::math`)
// ---------------------------------------------------------------------------

pub mod math {
    use soroban_sdk_aeneas_shim::{contracterror, contracttype};

    #[contracterror]
    #[derive(Copy, Clone, Debug, Eq, PartialEq, PartialOrd, Ord)]
    #[repr(u32)]
    pub enum SorobanFixedPointError {
        Overflow = 1500,
        DivisionByZero = 1501,
        InvalidBase = 1502,
    }

    #[contracttype]
    #[derive(Copy, Clone, Debug, Eq, PartialEq)]
    pub enum Rounding {
        Floor,
        Ceil,
        Truncate,
    }

    /// Real, closure-free `i128` fixed-point arithmetic with `I256` phantom-overflow
    /// fallback matching `stellar-contract-utils` `0.8.0` for direct Charon+Aeneas extraction.
    pub mod i128_fixed_point {
        use soroban_sdk_aeneas_shim::{panic_with_error, Env, I256};

        use super::{
            i256_fixed_point::{
                checked_mul_div as checked_mul_div_i256,
                checked_mul_div_ceil as checked_mul_div_ceil_i256,
                checked_mul_div_floor as checked_mul_div_floor_i256, mul_div as mul_div_i256,
                mul_div_ceil as mul_div_ceil_i256, mul_div_floor as mul_div_floor_i256,
            },
            Rounding, SorobanFixedPointError,
        };

        pub fn mul_div_with_rounding(
            e: &Env,
            x: i128,
            y: i128,
            denominator: i128,
            rounding: Rounding,
        ) -> i128 {
            match rounding {
                Rounding::Floor => mul_div_floor(e, &x, &y, &denominator),
                Rounding::Ceil => mul_div_ceil(e, &x, &y, &denominator),
                Rounding::Truncate => mul_div(e, &x, &y, &denominator),
            }
        }

        pub fn checked_mul_div_with_rounding(
            e: &Env,
            x: i128,
            y: i128,
            denominator: i128,
            rounding: Rounding,
        ) -> Option<i128> {
            match rounding {
                Rounding::Floor => checked_mul_div_floor(e, &x, &y, &denominator),
                Rounding::Ceil => checked_mul_div_ceil(e, &x, &y, &denominator),
                Rounding::Truncate => checked_mul_div(e, &x, &y, &denominator),
            }
        }

        pub fn mul_div_floor(e: &Env, x: &i128, y: &i128, denominator: &i128) -> i128 {
            match x.checked_mul(*y) {
                Some(r) => div_floor(r, *denominator),
                None => {
                    let x_i256 = I256::from_i128(e, *x);
                    let y_i256 = I256::from_i128(e, *y);
                    let z_i256 = I256::from_i128(e, *denominator);
                    let res = mul_div_floor_i256(&x_i256, &y_i256, &z_i256);
                    match res.to_i128() {
                        Some(v) => v,
                        None => panic_with_error!(e, SorobanFixedPointError::Overflow),
                    }
                }
            }
        }

        pub fn mul_div_ceil(e: &Env, x: &i128, y: &i128, denominator: &i128) -> i128 {
            match x.checked_mul(*y) {
                Some(r) => div_ceil(r, *denominator),
                None => {
                    let x_i256 = I256::from_i128(e, *x);
                    let y_i256 = I256::from_i128(e, *y);
                    let z_i256 = I256::from_i128(e, *denominator);
                    let res = mul_div_ceil_i256(&x_i256, &y_i256, &z_i256);
                    match res.to_i128() {
                        Some(v) => v,
                        None => panic_with_error!(e, SorobanFixedPointError::Overflow),
                    }
                }
            }
        }

        pub fn mul_div(e: &Env, x: &i128, y: &i128, denominator: &i128) -> i128 {
            match x.checked_mul(*y) {
                Some(r) => r / *denominator,
                None => {
                    let x_i256 = I256::from_i128(e, *x);
                    let y_i256 = I256::from_i128(e, *y);
                    let z_i256 = I256::from_i128(e, *denominator);
                    let res = mul_div_i256(&x_i256, &y_i256, &z_i256);
                    match res.to_i128() {
                        Some(v) => v,
                        None => panic_with_error!(e, SorobanFixedPointError::Overflow),
                    }
                }
            }
        }

        pub fn checked_mul_div_floor(
            e: &Env,
            x: &i128,
            y: &i128,
            denominator: &i128,
        ) -> Option<i128> {
            match x.checked_mul(*y) {
                Some(r) => checked_div_floor(r, *denominator),
                None => {
                    let x_i256 = I256::from_i128(e, *x);
                    let y_i256 = I256::from_i128(e, *y);
                    let z_i256 = I256::from_i128(e, *denominator);
                    match checked_mul_div_floor_i256(&x_i256, &y_i256, &z_i256) {
                        Some(r) => r.to_i128(),
                        None => None,
                    }
                }
            }
        }

        pub fn checked_mul_div_ceil(
            e: &Env,
            x: &i128,
            y: &i128,
            denominator: &i128,
        ) -> Option<i128> {
            match x.checked_mul(*y) {
                Some(r) => checked_div_ceil(r, *denominator),
                None => {
                    let x_i256 = I256::from_i128(e, *x);
                    let y_i256 = I256::from_i128(e, *y);
                    let z_i256 = I256::from_i128(e, *denominator);
                    match checked_mul_div_ceil_i256(&x_i256, &y_i256, &z_i256) {
                        Some(r) => r.to_i128(),
                        None => None,
                    }
                }
            }
        }

        pub fn checked_mul_div(e: &Env, x: &i128, y: &i128, denominator: &i128) -> Option<i128> {
            match x.checked_mul(*y) {
                Some(r) => r.checked_div(*denominator),
                None => {
                    let x_i256 = I256::from_i128(e, *x);
                    let y_i256 = I256::from_i128(e, *y);
                    let z_i256 = I256::from_i128(e, *denominator);
                    match checked_mul_div_i256(&x_i256, &y_i256, &z_i256) {
                        Some(r) => r.to_i128(),
                        None => None,
                    }
                }
            }
        }

        fn checked_div_floor(r: i128, z: i128) -> Option<i128> {
            if (r < 0 && z > 0) || (r > 0 && z < 0) {
                let remainder = r.checked_rem_euclid(z)?;
                (r / z).checked_sub(if remainder > 0 { 1 } else { 0 })
            } else {
                r.checked_div(z)
            }
        }

        fn div_floor(r: i128, z: i128) -> i128 {
            if (r < 0 && z > 0) || (r > 0 && z < 0) {
                let remainder = r.rem_euclid(z);
                (r / z) - (if remainder > 0 { 1 } else { 0 })
            } else {
                r / z
            }
        }

        fn checked_div_ceil(r: i128, z: i128) -> Option<i128> {
            if (r <= 0 && z > 0) || (r >= 0 && z < 0) {
                r.checked_div(z)
            } else {
                let remainder = r.checked_rem_euclid(z)?;
                r.checked_div(z)?.checked_add(if remainder > 0 { 1 } else { 0 })
            }
        }

        fn div_ceil(r: i128, z: i128) -> i128 {
            if (r <= 0 && z > 0) || (r >= 0 && z < 0) {
                r / z
            } else {
                let remainder = r.rem_euclid(z);
                r / z + (if remainder > 0 { 1 } else { 0 })
            }
        }
    }

    /// `I256` fixed-point arithmetic with externalized remainder-decomposition fallback.
    pub mod i256_fixed_point {
        use soroban_sdk_aeneas_shim::{panic_with_error, I256};

        use super::{Rounding, SorobanFixedPointError};

        /// External phantom-overflow remainder decomposition modeled in `SorobanLean.OpenZeppelin.Math`.
        pub fn checked_mul_div_decomposed(
            _x: &I256,
            _y: &I256,
            _denominator: &I256,
            _rounding: Rounding,
        ) -> Option<I256> {
            unimplemented!("host function")
        }

        pub fn mul_div_with_rounding(x: I256, y: I256, denominator: I256, rounding: Rounding) -> I256 {
            match rounding {
                Rounding::Floor => mul_div_floor(&x, &y, &denominator),
                Rounding::Ceil => mul_div_ceil(&x, &y, &denominator),
                Rounding::Truncate => mul_div(&x, &y, &denominator),
            }
        }

        pub fn checked_mul_div_with_rounding(
            x: I256,
            y: I256,
            denominator: I256,
            rounding: Rounding,
        ) -> Option<I256> {
            match rounding {
                Rounding::Floor => checked_mul_div_floor(&x, &y, &denominator),
                Rounding::Ceil => checked_mul_div_ceil(&x, &y, &denominator),
                Rounding::Truncate => checked_mul_div(&x, &y, &denominator),
            }
        }

        pub fn mul_div_floor(x: &I256, y: &I256, denominator: &I256) -> I256 {
            let e = x.env();
            match x.checked_mul(y) {
                Some(r) => div_floor(&r, denominator),
                None => match checked_mul_div_decomposed(x, y, denominator, Rounding::Floor) {
                    Some(v) => v,
                    None => panic_with_error!(e, SorobanFixedPointError::Overflow),
                },
            }
        }

        pub fn mul_div_ceil(x: &I256, y: &I256, denominator: &I256) -> I256 {
            let e = x.env();
            match x.checked_mul(y) {
                Some(r) => div_ceil(&r, denominator),
                None => match checked_mul_div_decomposed(x, y, denominator, Rounding::Ceil) {
                    Some(v) => v,
                    None => panic_with_error!(e, SorobanFixedPointError::Overflow),
                },
            }
        }

        pub fn mul_div(x: &I256, y: &I256, denominator: &I256) -> I256 {
            let e = x.env();
            match x.checked_mul(y) {
                Some(r) => r.div(denominator),
                None => match checked_mul_div_decomposed(x, y, denominator, Rounding::Truncate) {
                    Some(v) => v,
                    None => panic_with_error!(e, SorobanFixedPointError::Overflow),
                },
            }
        }

        pub fn checked_mul_div_floor(x: &I256, y: &I256, denominator: &I256) -> Option<I256> {
            match x.checked_mul(y) {
                Some(r) => checked_div_floor(&r, denominator),
                None => checked_mul_div_decomposed(x, y, denominator, Rounding::Floor),
            }
        }

        pub fn checked_mul_div_ceil(x: &I256, y: &I256, denominator: &I256) -> Option<I256> {
            match x.checked_mul(y) {
                Some(r) => checked_div_ceil(&r, denominator),
                None => checked_mul_div_decomposed(x, y, denominator, Rounding::Ceil),
            }
        }

        pub fn checked_mul_div(x: &I256, y: &I256, denominator: &I256) -> Option<I256> {
            match x.checked_mul(y) {
                Some(r) => r.checked_div(denominator),
                None => checked_mul_div_decomposed(x, y, denominator, Rounding::Truncate),
            }
        }

        fn checked_div_floor(r: &I256, z: &I256) -> Option<I256> {
            let env = r.env();
            let zero = I256::from_i32(env, 0);
            if (*r < zero && *z > zero) || (*r > zero && *z < zero) {
                let remainder = r.checked_rem_euclid(z)?;
                let one = I256::from_i32(env, 1);
                let quotient = r.checked_div(z)?;
                quotient.checked_sub(if remainder > zero { &one } else { &zero })
            } else {
                r.checked_div(z)
            }
        }

        fn div_floor(r: &I256, z: &I256) -> I256 {
            let env = r.env();
            let zero = I256::from_i32(env, 0);
            if (*r < zero && *z > zero) || (*r > zero && *z < zero) {
                let remainder = r.rem_euclid(z);
                let one = I256::from_i32(env, 1);
                r.div(z).sub(if remainder > zero { &one } else { &zero })
            } else {
                r.div(z)
            }
        }

        fn checked_div_ceil(r: &I256, z: &I256) -> Option<I256> {
            let env = r.env();
            let zero = I256::from_i32(env, 0);
            if (*r <= zero && *z > zero) || (*r >= zero && *z < zero) {
                r.checked_div(z)
            } else {
                let remainder = r.checked_rem_euclid(z)?;
                let one = I256::from_i32(env, 1);
                let quotient = r.checked_div(z)?;
                quotient.checked_add(if remainder > zero { &one } else { &zero })
            }
        }

        fn div_ceil(r: &I256, z: &I256) -> I256 {
            let env = r.env();
            let zero = I256::from_i32(env, 0);
            if (*r <= zero && *z > zero) || (*r >= zero && *z < zero) {
                r.div(z)
            } else {
                let remainder = r.rem_euclid(z);
                let one = I256::from_i32(env, 1);
                r.div(z).add(if remainder > zero { &one } else { &zero })
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 8. Fungible Token (`stellar-tokens::fungible`)
// ---------------------------------------------------------------------------

pub mod fungible {
    use soroban_sdk_aeneas_shim::{
        contracterror, contractevent, contracttrait, contracttype, panic_with_error, Address, Env,
        MuxedAddress, String,
    };

    const DAY_IN_LEDGERS: u32 = 17280;
    pub const BALANCE_EXTEND_AMOUNT: u32 = 30 * DAY_IN_LEDGERS;
    pub const BALANCE_TTL_THRESHOLD: u32 = BALANCE_EXTEND_AMOUNT - DAY_IN_LEDGERS;
    pub const ALLOW_BLOCK_EXTEND_AMOUNT: u32 = 30 * DAY_IN_LEDGERS;
    pub const ALLOW_BLOCK_TTL_THRESHOLD: u32 = ALLOW_BLOCK_EXTEND_AMOUNT - DAY_IN_LEDGERS;
    pub const TOTAL_SUPPLY_EXTEND_AMOUNT: u32 = 30 * DAY_IN_LEDGERS;
    pub const TOTAL_SUPPLY_TTL_THRESHOLD: u32 = TOTAL_SUPPLY_EXTEND_AMOUNT - DAY_IN_LEDGERS;
    pub const INSTANCE_EXTEND_AMOUNT: u32 = 7 * DAY_IN_LEDGERS;
    pub const INSTANCE_TTL_THRESHOLD: u32 = INSTANCE_EXTEND_AMOUNT - DAY_IN_LEDGERS;

    #[contracterror]
    #[derive(Copy, Clone, Debug, Eq, PartialEq, PartialOrd, Ord)]
    #[repr(u32)]
    pub enum FungibleTokenError {
        InsufficientBalance = 100,
        InsufficientAllowance = 101,
        InvalidLiveUntilLedger = 102,
        LessThanZero = 103,
        MathOverflow = 104,
        UnsetMetadata = 105,
        ExceededCap = 106,
        InvalidCap = 107,
        CapNotSet = 108,
        SACNotSet = 109,
        SACAddressMismatch = 110,
        SACMissingFnParam = 111,
        SACInvalidFnParam = 112,
        UserNotAllowed = 113,
        UserBlocked = 114,
    }

    #[contracttype]
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct AllowanceKey {
        pub owner: Address,
        pub spender: Address,
    }

    #[contracttype]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct AllowanceData {
        pub amount: i128,
        pub live_until_ledger: u32,
    }

    #[contracttype]
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Metadata {
        pub decimals: u32,
        pub name: String,
        pub symbol: String,
    }

    #[contracttype]
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum FungibleStorageKey {
        Meta,
        Balance(Address),
        Allowance(AllowanceKey),
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct Transfer {
        #[topic]
        pub from: Address,
        #[topic]
        pub to: Address,
        pub amount: i128,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct MuxedTransfer {
        #[topic]
        pub from: Address,
        #[topic]
        pub to: Address,
        pub to_muxed_id: Option<u64>,
        pub amount: i128,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct Approve {
        #[topic]
        pub owner: Address,
        #[topic]
        pub spender: Address,
        pub amount: i128,
        pub live_until_ledger: u32,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct Mint {
        #[topic]
        pub to: Address,
        pub amount: i128,
    }

    pub fn emit_transfer(
        e: &Env,
        from: &Address,
        to: &Address,
        to_muxed_id: Option<u64>,
        amount: i128,
    ) {
        match to_muxed_id {
            Some(_) => MuxedTransfer {
                from: from.clone(),
                to: to.clone(),
                to_muxed_id,
                amount,
            }
            .publish(e),
            None => Transfer {
                from: from.clone(),
                to: to.clone(),
                amount,
            }
            .publish(e),
        }
    }

    pub fn emit_approve(
        e: &Env,
        owner: &Address,
        spender: &Address,
        amount: i128,
        live_until_ledger: u32,
    ) {
        Approve {
            owner: owner.clone(),
            spender: spender.clone(),
            amount,
            live_until_ledger,
        }
        .publish(e);
    }

    pub fn emit_mint(e: &Env, to: &Address, amount: i128) {
        Mint {
            to: to.clone(),
            amount,
        }
        .publish(e);
    }

    pub struct Base;

    impl Base {
        pub fn balance(e: &Env, account: &Address) -> i128 {
            let key = FungibleStorageKey::Balance(account.clone());
            if let Some(balance) = e.storage().persistent().get::<_, i128>(&key) {
                e.storage().persistent().extend_ttl(
                    &key,
                    BALANCE_TTL_THRESHOLD,
                    BALANCE_EXTEND_AMOUNT,
                );
                balance
            } else {
                0
            }
        }

        pub fn allowance_data(e: &Env, owner: &Address, spender: &Address) -> AllowanceData {
            let key = AllowanceKey {
                owner: owner.clone(),
                spender: spender.clone(),
            };
            let allowance_data = e
                .storage()
                .temporary()
                .get(&FungibleStorageKey::Allowance(key))
                .unwrap_or(AllowanceData {
                    amount: 0,
                    live_until_ledger: 0,
                });
            if allowance_data.live_until_ledger < e.ledger().sequence() {
                AllowanceData {
                    amount: 0,
                    live_until_ledger: 0,
                }
            } else {
                allowance_data
            }
        }

        pub fn allowance(e: &Env, owner: &Address, spender: &Address) -> i128 {
            Base::allowance_data(e, owner, spender).amount
        }

        pub fn get_metadata(e: &Env) -> Metadata {
            match e.storage().instance().get(&FungibleStorageKey::Meta) {
                Some(meta) => meta,
                None => panic_with_error!(e, FungibleTokenError::UnsetMetadata),
            }
        }

        pub fn decimals(e: &Env) -> u32 {
            Base::get_metadata(e).decimals
        }

        pub fn name(e: &Env) -> String {
            Base::get_metadata(e).name
        }

        pub fn symbol(e: &Env) -> String {
            Base::get_metadata(e).symbol
        }

        pub fn set_metadata(e: &Env, decimals: u32, name: String, symbol: String) {
            let metadata = Metadata {
                decimals,
                name,
                symbol,
            };
            e.storage().instance().set(&FungibleStorageKey::Meta, &metadata);
        }

        pub fn set_allowance(
            e: &Env,
            owner: &Address,
            spender: &Address,
            amount: i128,
            live_until_ledger: u32,
        ) {
            if amount < 0 {
                panic_with_error!(e, FungibleTokenError::LessThanZero);
            }
            let current_ledger = e.ledger().sequence();
            if live_until_ledger > e.ledger().max_live_until_ledger()
                || (amount > 0 && live_until_ledger < current_ledger)
            {
                panic_with_error!(e, FungibleTokenError::InvalidLiveUntilLedger);
            }
            let key = FungibleStorageKey::Allowance(AllowanceKey {
                owner: owner.clone(),
                spender: spender.clone(),
            });
            let allowance = AllowanceData {
                amount,
                live_until_ledger,
            };
            e.storage().temporary().set(&key, &allowance);
            if amount > 0 {
                let live_for = live_until_ledger - current_ledger;
                e.storage().temporary().extend_ttl(&key, live_for, live_for);
            }
        }

        pub fn spend_allowance(e: &Env, owner: &Address, spender: &Address, amount: i128) {
            if amount < 0 {
                panic_with_error!(e, FungibleTokenError::LessThanZero);
            }
            let allowance = Base::allowance_data(e, owner, spender);
            if allowance.amount < amount {
                panic_with_error!(e, FungibleTokenError::InsufficientAllowance);
            }
            if amount > 0 {
                Base::set_allowance(
                    e,
                    owner,
                    spender,
                    allowance.amount - amount,
                    allowance.live_until_ledger,
                );
            }
        }

        pub fn approve(
            e: &Env,
            owner: &Address,
            spender: &Address,
            amount: i128,
            live_until_ledger: u32,
        ) {
            owner.require_auth();
            Base::set_allowance(e, owner, spender, amount, live_until_ledger);
            emit_approve(e, owner, spender, amount, live_until_ledger);
        }

        pub fn update(e: &Env, from: Option<&Address>, to: Option<&Address>, amount: i128) {
            if amount < 0 {
                panic_with_error!(e, FungibleTokenError::LessThanZero);
            }
            if let Some(account) = from {
                let from_balance = Base::balance(e, account);
                if from_balance < amount {
                    panic_with_error!(e, FungibleTokenError::InsufficientBalance);
                }
                let updated = from_balance - amount;
                e.storage()
                    .persistent()
                    .set(&FungibleStorageKey::Balance(account.clone()), &updated);
            }
            if let Some(account) = to {
                let Some(to_balance) = Base::balance(e, account).checked_add(amount) else {
                    panic_with_error!(e, FungibleTokenError::MathOverflow);
                };
                e.storage()
                    .persistent()
                    .set(&FungibleStorageKey::Balance(account.clone()), &to_balance);
            }
        }

        pub fn update_mut(e: &mut Env, from: Option<&Address>, to: Option<&Address>, amount: i128) {
            if amount < 0 {
                panic_with_error!(e, FungibleTokenError::LessThanZero);
            }
            if let Some(account) = from {
                let key = FungibleStorageKey::Balance(account.clone());
                let from_balance = e.storage_persistent_get::<_, i128>(&key).unwrap_or(0);
                if from_balance < amount {
                    panic_with_error!(e, FungibleTokenError::InsufficientBalance);
                }
                let updated = from_balance - amount;
                e.storage_persistent_set(&key, &updated);
            }
            if let Some(account) = to {
                let key = FungibleStorageKey::Balance(account.clone());
                let cur = e.storage_persistent_get::<_, i128>(&key).unwrap_or(0);
                let Some(to_balance) = cur.checked_add(amount) else {
                    panic_with_error!(e, FungibleTokenError::MathOverflow);
                };
                e.storage_persistent_set(&key, &to_balance);
            }
        }

        pub fn transfer(e: &Env, from: &Address, to: &MuxedAddress, amount: i128) {
            from.require_auth();
            Base::update(e, Some(from), Some(&to.address()), amount);
            emit_transfer(e, from, &to.address(), to.id(), amount);
        }

        pub fn transfer_from(
            e: &Env,
            spender: &Address,
            from: &Address,
            to: &Address,
            amount: i128,
        ) {
            spender.require_auth();
            Base::spend_allowance(e, from, spender, amount);
            Base::update(e, Some(from), Some(to), amount);
            emit_transfer(e, from, to, None, amount);
        }

        pub fn mint(e: &Env, to: &Address, amount: i128) {
            Base::update(e, None, Some(to), amount);
            emit_mint(e, to, amount);
        }

        pub fn burn(e: &Env, from: &Address, amount: i128) {
            from.require_auth();
            Base::update(e, Some(from), None, amount);
            burnable::emit_burn(e, from, amount);
        }

        pub fn burn_from(e: &Env, spender: &Address, from: &Address, amount: i128) {
            spender.require_auth();
            Base::spend_allowance(e, from, spender, amount);
            Base::update(e, Some(from), None, amount);
            burnable::emit_burn(e, from, amount);
        }

        pub fn total_supply(e: &Env) -> i128 {
            total_supply::total_supply(e)
        }
    }

    pub trait ContractOverrides {
        fn total_supply(e: &Env) -> i128 {
            Base::total_supply(e)
        }
        fn balance(e: &Env, account: &Address) -> i128 {
            Base::balance(e, account)
        }
        fn allowance(e: &Env, owner: &Address, spender: &Address) -> i128 {
            Base::allowance(e, owner, spender)
        }
        fn transfer(e: &Env, from: &Address, to: &MuxedAddress, amount: i128) {
            Base::transfer(e, from, to, amount);
        }
        fn transfer_from(
            e: &Env,
            spender: &Address,
            from: &Address,
            to: &Address,
            amount: i128,
        ) {
            Base::transfer_from(e, spender, from, to, amount);
        }
        fn approve(
            e: &Env,
            owner: &Address,
            spender: &Address,
            amount: i128,
            live_until_ledger: u32,
        ) {
            Base::approve(e, owner, spender, amount, live_until_ledger);
        }
        fn decimals(e: &Env) -> u32 {
            Base::decimals(e)
        }
        fn name(e: &Env) -> String {
            Base::name(e)
        }
        fn symbol(e: &Env) -> String {
            Base::symbol(e)
        }
    }

    impl ContractOverrides for Base {}

    pub mod combinations {
        use core::marker::PhantomData;
        use super::ContractOverrides;

        pub struct Compose<T>(PhantomData<T>);

        impl<T> ContractOverrides for Compose<T> {}
    }

    pub mod total_supply {
        use soroban_sdk_aeneas_shim::{
            contracttrait, contracttype, panic_with_error, Address, Env,
        };

        use super::{
            Base, FungibleTokenError, TOTAL_SUPPLY_EXTEND_AMOUNT, TOTAL_SUPPLY_TTL_THRESHOLD,
        };

        pub struct TotalSupply;

        #[contracttype]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum TotalSupplyStorageKey {
            TotalSupply,
        }

        pub fn total_supply(e: &Env) -> i128 {
            let key = TotalSupplyStorageKey::TotalSupply;
            if let Some(supply) = e.storage().persistent().get::<_, i128>(&key) {
                e.storage().persistent().extend_ttl(
                    &key,
                    TOTAL_SUPPLY_TTL_THRESHOLD,
                    TOTAL_SUPPLY_EXTEND_AMOUNT,
                );
                supply
            } else {
                0
            }
        }

        pub fn increase_total_supply(e: &Env, amount: i128) {
            if amount < 0 {
                panic_with_error!(e, FungibleTokenError::LessThanZero);
            }
            let Some(new_total_supply) = total_supply(e).checked_add(amount) else {
                panic_with_error!(e, FungibleTokenError::MathOverflow);
            };
            e.storage()
                .persistent()
                .set(&TotalSupplyStorageKey::TotalSupply, &new_total_supply);
        }

        pub fn increase_total_supply_mut(e: &mut Env, amount: i128) {
            if amount < 0 {
                panic_with_error!(e, FungibleTokenError::LessThanZero);
            }
            let cur = e
                .storage_persistent_get::<_, i128>(&TotalSupplyStorageKey::TotalSupply)
                .unwrap_or(0);
            let Some(new_total_supply) = cur.checked_add(amount) else {
                panic_with_error!(e, FungibleTokenError::MathOverflow);
            };
            e.storage_persistent_set(&TotalSupplyStorageKey::TotalSupply, &new_total_supply);
        }

        pub fn decrease_total_supply(e: &Env, amount: i128) {
            if amount < 0 {
                panic_with_error!(e, FungibleTokenError::LessThanZero);
            }
            let supply = total_supply(e);
            if amount > supply {
                panic_with_error!(e, FungibleTokenError::MathOverflow);
            }
            e.storage()
                .persistent()
                .set(&TotalSupplyStorageKey::TotalSupply, &(supply - amount));
        }

        pub fn decrease_total_supply_mut(e: &mut Env, amount: i128) {
            if amount < 0 {
                panic_with_error!(e, FungibleTokenError::LessThanZero);
            }
            let supply = e
                .storage_persistent_get::<_, i128>(&TotalSupplyStorageKey::TotalSupply)
                .unwrap_or(0);
            if amount > supply {
                panic_with_error!(e, FungibleTokenError::MathOverflow);
            }
            e.storage_persistent_set(&TotalSupplyStorageKey::TotalSupply, &(supply - amount));
        }

        pub fn mint(e: &Env, to: &Address, amount: i128) {
            increase_total_supply(e, amount);
            Base::mint(e, to, amount);
        }

        pub fn migrate_total_supply(e: &Env) -> i128 {
            let key = TotalSupplyStorageKey::TotalSupply;
            let Some(legacy_supply) = e.storage().instance().get::<_, i128>(&key) else {
                return 0;
            };
            increase_total_supply(e, legacy_supply);
            e.storage().instance().remove(&key);
            legacy_supply
        }

        impl TotalSupply {
            pub fn total_supply(e: &Env) -> i128 {
                total_supply(e)
            }
            pub fn mint(e: &Env, to: &Address, amount: i128) {
                mint(e, to, amount);
            }
            pub fn burn(e: &Env, from: &Address, amount: i128) {
                Base::burn(e, from, amount);
                decrease_total_supply(e, amount);
            }
            pub fn burn_from(e: &Env, spender: &Address, from: &Address, amount: i128) {
                Base::burn_from(e, spender, from, amount);
                decrease_total_supply(e, amount);
            }
        }

        impl super::ContractOverrides for TotalSupply {
            fn total_supply(e: &Env) -> i128 {
                total_supply(e)
            }
        }

        #[contracttrait]
        pub trait FungibleTotalSupply {
            fn total_supply(e: &Env) -> i128 {
                total_supply(e)
            }
        }
    }

    pub mod capped {
        use soroban_sdk_aeneas_shim::{
            contracttrait, contracttype, panic_with_error, Address, Env,
        };

        use super::{
            total_supply::{mint, total_supply, TotalSupply},
            FungibleTokenError,
        };

        pub struct Capped;

        #[contracttype]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum CapStorageKey {
            Cap,
        }

        pub fn set_cap(e: &Env, cap: i128) {
            if cap < 0 {
                panic_with_error!(e, FungibleTokenError::InvalidCap);
            }
            e.storage().instance().set(&CapStorageKey::Cap, &cap);
        }

        pub fn query_cap(e: &Env) -> i128 {
            match e.storage().instance().get(&CapStorageKey::Cap) {
                Some(cap) => cap,
                None => panic_with_error!(e, FungibleTokenError::CapNotSet),
            }
        }

        pub fn check_cap(e: &Env, amount: i128, current_total_supply: i128) {
            let cap = query_cap(e);
            let Some(sum) = current_total_supply.checked_add(amount) else {
                panic_with_error!(e, FungibleTokenError::MathOverflow);
            };
            if cap < sum {
                panic_with_error!(e, FungibleTokenError::ExceededCap);
            }
        }

        impl Capped {
            pub fn cap(e: &Env) -> i128 {
                query_cap(e)
            }
            pub fn set_cap(e: &Env, cap: i128) {
                set_cap(e, cap);
            }
            pub fn total_supply(e: &Env) -> i128 {
                total_supply(e)
            }
            pub fn mint(e: &Env, to: &Address, amount: i128) {
                check_cap(e, amount, total_supply(e));
                mint(e, to, amount);
            }
            pub fn burn(e: &Env, from: &Address, amount: i128) {
                TotalSupply::burn(e, from, amount);
            }
            pub fn burn_from(e: &Env, spender: &Address, from: &Address, amount: i128) {
                TotalSupply::burn_from(e, spender, from, amount);
            }
        }

        impl super::ContractOverrides for Capped {
            fn total_supply(e: &Env) -> i128 {
                total_supply(e)
            }
        }

        #[contracttrait]
        pub trait FungibleCapped {
            fn cap(e: &Env) -> i128 {
                query_cap(e)
            }
        }
    }

    pub mod burnable {
        use soroban_sdk_aeneas_shim::{contractevent, contracttrait, Address, Env};

        use super::Base;

        pub enum Burnable {}

        #[contractevent]
        #[derive(Clone, Debug, Eq, PartialEq)]
        pub struct Burn {
            #[topic]
            pub from: Address,
            pub amount: i128,
        }

        pub fn emit_burn(e: &Env, from: &Address, amount: i128) {
            Burn {
                from: from.clone(),
                amount,
            }
            .publish(e);
        }

        #[contracttrait]
        pub trait FungibleBurnable {
            fn burn(e: &Env, from: Address, amount: i128) {
                Base::burn(e, &from, amount);
            }
            fn burn_from(e: &Env, spender: Address, from: Address, amount: i128) {
                Base::burn_from(e, &spender, &from, amount);
            }
        }
    }

    pub mod allowlist {
        use soroban_sdk_aeneas_shim::{
            contractevent, contracttrait, contracttype, panic_with_error, Address, Env,
            MuxedAddress,
        };

        use super::{
            Base, FungibleTokenError, ALLOW_BLOCK_EXTEND_AMOUNT, ALLOW_BLOCK_TTL_THRESHOLD,
        };

        pub struct AllowList;

        #[contracttype]
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub enum AllowListStorageKey {
            Allowed(Address),
        }

        #[contractevent]
        #[derive(Clone, Debug, Eq, PartialEq)]
        pub struct UserAllowed {
            #[topic]
            pub user: Address,
        }

        #[contractevent]
        #[derive(Clone, Debug, Eq, PartialEq)]
        pub struct UserDisallowed {
            #[topic]
            pub user: Address,
        }

        impl AllowList {
            pub fn allowed(e: &Env, account: &Address) -> bool {
                let key = AllowListStorageKey::Allowed(account.clone());
                if e.storage().persistent().has(&key) {
                    e.storage().persistent().extend_ttl(
                        &key,
                        ALLOW_BLOCK_TTL_THRESHOLD,
                        ALLOW_BLOCK_EXTEND_AMOUNT,
                    );
                    true
                } else {
                    false
                }
            }

            pub fn allow_user(e: &Env, user: &Address) {
                let key = AllowListStorageKey::Allowed(user.clone());
                if !e.storage().persistent().has(&key) {
                    e.storage().persistent().set(&key, &());
                    UserAllowed { user: user.clone() }.publish(e);
                }
            }

            pub fn disallow_user(e: &Env, user: &Address) {
                let key = AllowListStorageKey::Allowed(user.clone());
                if e.storage().persistent().has(&key) {
                    e.storage().persistent().remove(&key);
                    UserDisallowed { user: user.clone() }.publish(e);
                }
            }

            pub fn transfer(e: &Env, from: &Address, to: &MuxedAddress, amount: i128) {
                if !AllowList::allowed(e, from) || !AllowList::allowed(e, &to.address()) {
                    panic_with_error!(e, FungibleTokenError::UserNotAllowed);
                }
                Base::transfer(e, from, to, amount);
            }

            pub fn transfer_from(
                e: &Env,
                spender: &Address,
                from: &Address,
                to: &Address,
                amount: i128,
            ) {
                if !AllowList::allowed(e, from) || !AllowList::allowed(e, to) {
                    panic_with_error!(e, FungibleTokenError::UserNotAllowed);
                }
                Base::transfer_from(e, spender, from, to, amount);
            }

            pub fn approve(
                e: &Env,
                owner: &Address,
                spender: &Address,
                amount: i128,
                live_until_ledger: u32,
            ) {
                if !AllowList::allowed(e, owner) {
                    panic_with_error!(e, FungibleTokenError::UserNotAllowed);
                }
                Base::approve(e, owner, spender, amount, live_until_ledger);
            }

            pub fn mint(e: &Env, to: &Address, amount: i128) {
                Base::mint(e, to, amount);
            }

            pub fn burn(e: &Env, from: &Address, amount: i128) {
                if !AllowList::allowed(e, from) {
                    panic_with_error!(e, FungibleTokenError::UserNotAllowed);
                }
                Base::burn(e, from, amount);
            }

            pub fn burn_from(e: &Env, spender: &Address, from: &Address, amount: i128) {
                if !AllowList::allowed(e, from) {
                    panic_with_error!(e, FungibleTokenError::UserNotAllowed);
                }
                Base::burn_from(e, spender, from, amount);
            }
        }

        impl super::ContractOverrides for AllowList {
            fn transfer(e: &Env, from: &Address, to: &MuxedAddress, amount: i128) {
                AllowList::transfer(e, from, to, amount);
            }
            fn transfer_from(
                e: &Env,
                spender: &Address,
                from: &Address,
                to: &Address,
                amount: i128,
            ) {
                AllowList::transfer_from(e, spender, from, to, amount);
            }
            fn approve(
                e: &Env,
                owner: &Address,
                spender: &Address,
                amount: i128,
                live_until_ledger: u32,
            ) {
                AllowList::approve(e, owner, spender, amount, live_until_ledger);
            }
        }

        #[contracttrait]
        pub trait FungibleAllowList {
            fn allowed(e: &Env, account: Address) -> bool {
                AllowList::allowed(e, &account)
            }
            fn allow_user(e: &Env, user: Address, operator: Address);
            fn disallow_user(e: &Env, user: Address, operator: Address);
        }
    }

    pub mod blocklist {
        use soroban_sdk_aeneas_shim::{
            contractevent, contracttrait, contracttype, panic_with_error, Address, Env,
            MuxedAddress,
        };

        use super::{
            Base, FungibleTokenError, ALLOW_BLOCK_EXTEND_AMOUNT, ALLOW_BLOCK_TTL_THRESHOLD,
        };

        pub struct BlockList;

        #[contracttype]
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub enum BlockListStorageKey {
            Blocked(Address),
        }

        #[contractevent]
        #[derive(Clone, Debug, Eq, PartialEq)]
        pub struct UserBlocked {
            #[topic]
            pub user: Address,
        }

        #[contractevent]
        #[derive(Clone, Debug, Eq, PartialEq)]
        pub struct UserUnblocked {
            #[topic]
            pub user: Address,
        }

        impl BlockList {
            pub fn blocked(e: &Env, account: &Address) -> bool {
                let key = BlockListStorageKey::Blocked(account.clone());
                if e.storage().persistent().has(&key) {
                    e.storage().persistent().extend_ttl(
                        &key,
                        ALLOW_BLOCK_TTL_THRESHOLD,
                        ALLOW_BLOCK_EXTEND_AMOUNT,
                    );
                    true
                } else {
                    false
                }
            }

            pub fn block_user(e: &Env, user: &Address) {
                let key = BlockListStorageKey::Blocked(user.clone());
                if !e.storage().persistent().has(&key) {
                    e.storage().persistent().set(&key, &());
                    UserBlocked { user: user.clone() }.publish(e);
                }
            }

            pub fn unblock_user(e: &Env, user: &Address) {
                let key = BlockListStorageKey::Blocked(user.clone());
                if e.storage().persistent().has(&key) {
                    e.storage().persistent().remove(&key);
                    UserUnblocked { user: user.clone() }.publish(e);
                }
            }

            pub fn transfer(e: &Env, from: &Address, to: &MuxedAddress, amount: i128) {
                if BlockList::blocked(e, from) || BlockList::blocked(e, &to.address()) {
                    panic_with_error!(e, FungibleTokenError::UserBlocked);
                }
                Base::transfer(e, from, to, amount);
            }

            pub fn transfer_from(
                e: &Env,
                spender: &Address,
                from: &Address,
                to: &Address,
                amount: i128,
            ) {
                if BlockList::blocked(e, from) || BlockList::blocked(e, to) {
                    panic_with_error!(e, FungibleTokenError::UserBlocked);
                }
                Base::transfer_from(e, spender, from, to, amount);
            }

            pub fn approve(
                e: &Env,
                owner: &Address,
                spender: &Address,
                amount: i128,
                live_until_ledger: u32,
            ) {
                if BlockList::blocked(e, owner) {
                    panic_with_error!(e, FungibleTokenError::UserBlocked);
                }
                Base::approve(e, owner, spender, amount, live_until_ledger);
            }

            pub fn mint(e: &Env, to: &Address, amount: i128) {
                Base::mint(e, to, amount);
            }

            pub fn burn(e: &Env, from: &Address, amount: i128) {
                if BlockList::blocked(e, from) {
                    panic_with_error!(e, FungibleTokenError::UserBlocked);
                }
                Base::burn(e, from, amount);
            }

            pub fn burn_from(e: &Env, spender: &Address, from: &Address, amount: i128) {
                if BlockList::blocked(e, from) {
                    panic_with_error!(e, FungibleTokenError::UserBlocked);
                }
                Base::burn_from(e, spender, from, amount);
            }
        }

        impl super::ContractOverrides for BlockList {
            fn transfer(e: &Env, from: &Address, to: &MuxedAddress, amount: i128) {
                BlockList::transfer(e, from, to, amount);
            }
            fn transfer_from(
                e: &Env,
                spender: &Address,
                from: &Address,
                to: &Address,
                amount: i128,
            ) {
                BlockList::transfer_from(e, spender, from, to, amount);
            }
            fn approve(
                e: &Env,
                owner: &Address,
                spender: &Address,
                amount: i128,
                live_until_ledger: u32,
            ) {
                BlockList::approve(e, owner, spender, amount, live_until_ledger);
            }
        }

        #[contracttrait]
        pub trait FungibleBlockList {
            fn blocked(e: &Env, account: Address) -> bool {
                BlockList::blocked(e, &account)
            }
            fn block_user(e: &Env, user: Address, operator: Address);
            fn unblock_user(e: &Env, user: Address, operator: Address);
        }
    }

    #[contracttrait]
    pub trait FungibleToken {
        type ContractType: ContractOverrides;

        fn total_supply(e: &Env) -> i128 {
            Self::ContractType::total_supply(e)
        }
        fn balance(e: &Env, account: Address) -> i128 {
            Self::ContractType::balance(e, &account)
        }
        fn allowance(e: &Env, owner: Address, spender: Address) -> i128 {
            Self::ContractType::allowance(e, &owner, &spender)
        }
        fn transfer(e: &Env, from: Address, to: MuxedAddress, amount: i128) {
            Self::ContractType::transfer(e, &from, &to, amount);
        }
        fn transfer_from(e: &Env, spender: Address, from: Address, to: Address, amount: i128) {
            Self::ContractType::transfer_from(e, &spender, &from, &to, amount);
        }
        fn approve(
            e: &Env,
            owner: Address,
            spender: Address,
            amount: i128,
            live_until_ledger: u32,
        ) {
            Self::ContractType::approve(e, &owner, &spender, amount, live_until_ledger);
        }
        fn decimals(e: &Env) -> u32 {
            Self::ContractType::decimals(e)
        }
        fn name(e: &Env) -> String {
            Self::ContractType::name(e)
        }
        fn symbol(e: &Env) -> String {
            Self::ContractType::symbol(e)
        }
    }
}

// ---------------------------------------------------------------------------
// 9. Non-Fungible Token (`stellar-tokens::non_fungible`)
// ---------------------------------------------------------------------------

pub mod non_fungible {
    use soroban_sdk_aeneas_shim::{
        contracterror, contractevent, contracttrait, contracttype, panic_with_error, Address, Env,
        String,
    };

    const DAY_IN_LEDGERS: u32 = 17280;
    pub const BALANCE_EXTEND_AMOUNT: u32 = 30 * DAY_IN_LEDGERS;
    pub const BALANCE_TTL_THRESHOLD: u32 = BALANCE_EXTEND_AMOUNT - DAY_IN_LEDGERS;
    pub const OWNER_EXTEND_AMOUNT: u32 = 30 * DAY_IN_LEDGERS;
    pub const OWNER_TTL_THRESHOLD: u32 = OWNER_EXTEND_AMOUNT - DAY_IN_LEDGERS;
    pub const OWNERSHIP_EXTEND_AMOUNT: u32 = 30 * DAY_IN_LEDGERS;
    pub const OWNERSHIP_TTL_THRESHOLD: u32 = OWNERSHIP_EXTEND_AMOUNT - DAY_IN_LEDGERS;
    pub const TOKEN_EXTEND_AMOUNT: u32 = 30 * DAY_IN_LEDGERS;
    pub const TOKEN_TTL_THRESHOLD: u32 = TOKEN_EXTEND_AMOUNT - DAY_IN_LEDGERS;

    pub const MAX_NUM_DIGITS: usize = 10;
    pub const MAX_BASE_URI_LEN: usize = 200;
    pub const MAX_NAME_LEN: usize = 40;
    pub const MAX_SYMBOL_LEN: usize = 10;

    #[contracterror]
    #[derive(Copy, Clone, Debug, Eq, PartialEq, PartialOrd, Ord)]
    #[repr(u32)]
    pub enum NonFungibleTokenError {
        NonExistentToken = 200,
        IncorrectOwner = 201,
        InsufficientApproval = 202,
        InvalidApprover = 203,
        InvalidLiveUntilLedger = 204,
        MathOverflow = 205,
        TokenIDsAreDepleted = 206,
        InvalidAmount = 207,
        TokenNotFoundInOwnerList = 208,
        TokenNotFoundInGlobalList = 209,
        UnsetMetadata = 210,
        BaseUriMaxLenExceeded = 211,
        InvalidRoyaltyAmount = 212,
        NameMaxLenExceeded = 213,
        SymbolMaxLenExceeded = 214,
    }

    #[contracttype]
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct ApprovalData {
        pub approved: Address,
        pub live_until_ledger: u32,
    }

    #[contracttype]
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct ApprovalForAllKey {
        pub owner: Address,
        pub operator: Address,
    }

    #[contracttype]
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Metadata {
        pub base_uri: String,
        pub name: String,
        pub symbol: String,
    }

    #[contracttype]
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum NFTStorageKey {
        Owner(u32),
        Balance(Address),
        Approval(u32),
        ApprovalForAll(Address, Address),
        Metadata,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct Transfer {
        #[topic]
        pub from: Address,
        #[topic]
        pub to: Address,
        pub token_id: u32,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct Approve {
        #[topic]
        pub approver: Address,
        #[topic]
        pub token_id: u32,
        pub approved: Address,
        pub live_until_ledger: u32,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct ApproveForAll {
        #[topic]
        pub owner: Address,
        pub operator: Address,
        pub live_until_ledger: u32,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct Mint {
        #[topic]
        pub to: Address,
        pub token_id: u32,
    }

    pub fn emit_transfer(e: &Env, from: &Address, to: &Address, token_id: u32) {
        Transfer {
            from: from.clone(),
            to: to.clone(),
            token_id,
        }
        .publish(e);
    }

    pub fn emit_approve(
        e: &Env,
        approver: &Address,
        approved: &Address,
        token_id: u32,
        live_until_ledger: u32,
    ) {
        Approve {
            approver: approver.clone(),
            token_id,
            approved: approved.clone(),
            live_until_ledger,
        }
        .publish(e);
    }

    pub fn emit_approve_for_all(
        e: &Env,
        owner: &Address,
        operator: &Address,
        live_until_ledger: u32,
    ) {
        ApproveForAll {
            owner: owner.clone(),
            operator: operator.clone(),
            live_until_ledger,
        }
        .publish(e);
    }

    pub fn emit_mint(e: &Env, to: &Address, token_id: u32) {
        Mint {
            to: to.clone(),
            token_id,
        }
        .publish(e);
    }

    pub struct Base;

    impl Base {
        pub fn balance(e: &Env, account: &Address) -> u32 {
            let key = NFTStorageKey::Balance(account.clone());
            if let Some(balance) = e.storage().persistent().get::<_, u32>(&key) {
                e.storage().persistent().extend_ttl(
                    &key,
                    BALANCE_TTL_THRESHOLD,
                    BALANCE_EXTEND_AMOUNT,
                );
                balance
            } else {
                0
            }
        }

        pub fn owner_of(e: &Env, token_id: u32) -> Address {
            let key = NFTStorageKey::Owner(token_id);
            if let Some(owner) = e.storage().persistent().get::<_, Address>(&key) {
                e.storage().persistent().extend_ttl(
                    &key,
                    OWNER_TTL_THRESHOLD,
                    OWNER_EXTEND_AMOUNT,
                );
                owner
            } else {
                panic_with_error!(e, NonFungibleTokenError::NonExistentToken);
            }
        }

        pub fn get_approval_entry(e: &Env, token_id: u32) -> Option<Address> {
            let key = NFTStorageKey::Approval(token_id);
            if let Some(approval_data) = e.storage().temporary().get::<_, ApprovalData>(&key) {
                if approval_data.live_until_ledger < e.ledger().sequence() {
                    return None;
                }
                Some(approval_data.approved)
            } else {
                None
            }
        }

        pub fn get_approved(e: &Env, token_id: u32) -> Option<Address> {
            let _ = Base::owner_of(e, token_id);
            Base::get_approval_entry(e, token_id)
        }

        pub fn is_approved_for_all(e: &Env, owner: &Address, operator: &Address) -> bool {
            let key = NFTStorageKey::ApprovalForAll(owner.clone(), operator.clone());
            if let Some(live_until_ledger) = e.storage().temporary().get::<_, u32>(&key) {
                if live_until_ledger >= e.ledger().sequence() {
                    return true;
                }
            }
            false
        }

        pub fn get_metadata(e: &Env) -> Metadata {
            match e.storage().instance().get(&NFTStorageKey::Metadata) {
                Some(meta) => meta,
                None => panic_with_error!(e, NonFungibleTokenError::UnsetMetadata),
            }
        }

        pub fn name(e: &Env) -> String {
            Base::get_metadata(e).name
        }

        pub fn symbol(e: &Env) -> String {
            Base::get_metadata(e).symbol
        }

        pub fn base_uri(e: &Env) -> String {
            Base::get_metadata(e).base_uri
        }

        pub fn set_metadata(e: &Env, base_uri: String, name: String, symbol: String) {
            if base_uri.len() as usize > MAX_BASE_URI_LEN {
                panic_with_error!(e, NonFungibleTokenError::BaseUriMaxLenExceeded);
            }
            if name.len() as usize > MAX_NAME_LEN {
                panic_with_error!(e, NonFungibleTokenError::NameMaxLenExceeded);
            }
            if symbol.len() as usize > MAX_SYMBOL_LEN {
                panic_with_error!(e, NonFungibleTokenError::SymbolMaxLenExceeded);
            }
            let metadata = Metadata {
                base_uri,
                name,
                symbol,
            };
            e.storage()
                .instance()
                .set(&NFTStorageKey::Metadata, &metadata);
        }

        pub fn token_uri(e: &Env, token_id: u32) -> String {
            let _ = Base::owner_of(e, token_id);
            let base_uri = Base::base_uri(e);
            Base::compose_uri_for_token(e, base_uri, token_id)
        }

        pub fn compose_uri_for_token(e: &Env, base_uri: String, token_id: u32) -> String {
            let len = base_uri.len() as usize;
            if len > 0 {
                let mut uri = [0u8; MAX_BASE_URI_LEN + MAX_NUM_DIGITS];
                let (id, digits) = Base::token_id_to_string(e, token_id);
                base_uri.copy_into_slice(&mut uri[..len]);
                let end = len + digits;
                id.copy_into_slice(&mut uri[len..end]);
                String::from_bytes(e, &uri[..end])
            } else {
                String::from_str(e, "")
            }
        }

        fn token_id_to_string(e: &Env, value: u32) -> (String, usize) {
            if value == 0 {
                return (String::from_str(e, "0"), 1);
            }
            let mut digits: usize = 0;
            let mut temp: u32 = value;
            while temp > 0 {
                digits += 1;
                temp /= 10;
            }
            let mut slice: [u8; MAX_NUM_DIGITS] = [0u8; MAX_NUM_DIGITS];
            let mut index = digits;
            temp = value;
            while temp > 0 {
                index -= 1;
                slice[index] = (48 + temp % 10) as u8;
                temp /= 10;
            }
            (String::from_bytes(e, &slice[..digits]), digits)
        }

        pub fn increase_balance(e: &Env, to: &Address, amount: u32) {
            let Some(balance) = Base::balance(e, to).checked_add(amount) else {
                panic_with_error!(e, NonFungibleTokenError::MathOverflow);
            };
            e.storage()
                .persistent()
                .set(&NFTStorageKey::Balance(to.clone()), &balance);
        }

        pub fn decrease_balance(e: &Env, from: &Address, amount: u32) {
            let Some(balance) = Base::balance(e, from).checked_sub(amount) else {
                panic_with_error!(e, NonFungibleTokenError::MathOverflow);
            };
            e.storage()
                .persistent()
                .set(&NFTStorageKey::Balance(from.clone()), &balance);
        }

        pub fn update(e: &Env, from: Option<&Address>, to: Option<&Address>, token_id: u32) {
            if let Some(from_address) = from {
                let owner = Base::owner_of(e, token_id);
                if owner != *from_address {
                    panic_with_error!(e, NonFungibleTokenError::IncorrectOwner);
                }
                Base::decrease_balance(e, from_address, 1);
                e.storage()
                    .temporary()
                    .remove(&NFTStorageKey::Approval(token_id));
            }
            if let Some(to_address) = to {
                Base::increase_balance(e, to_address, 1);
                e.storage()
                    .persistent()
                    .set(&NFTStorageKey::Owner(token_id), to_address);
            } else {
                e.storage()
                    .persistent()
                    .remove(&NFTStorageKey::Owner(token_id));
            }
        }

        pub fn check_spender_approval(
            e: &Env,
            spender: &Address,
            owner: &Address,
            token_id: u32,
        ) {
            let is_spender_owner = spender == owner;
            let is_spender_approved = Base::get_approved(e, token_id) == Some(spender.clone());
            let has_spender_approval_for_all = Base::is_approved_for_all(e, owner, spender);

            if !is_spender_owner && !is_spender_approved && !has_spender_approval_for_all {
                panic_with_error!(e, NonFungibleTokenError::InsufficientApproval);
            }
        }

        pub fn approve_for_owner(
            e: &Env,
            owner: &Address,
            approver: &Address,
            approved: &Address,
            token_id: u32,
            live_until_ledger: u32,
        ) {
            if approver != owner && !Base::is_approved_for_all(e, owner, approver) {
                panic_with_error!(e, NonFungibleTokenError::InvalidApprover);
            }
            let key = NFTStorageKey::Approval(token_id);
            if live_until_ledger == 0 {
                e.storage().temporary().remove(&key);
                emit_approve(e, approver, approved, token_id, live_until_ledger);
                return;
            }
            let current_ledger = e.ledger().sequence();
            if live_until_ledger > e.ledger().max_live_until_ledger()
                || live_until_ledger < current_ledger
            {
                panic_with_error!(e, NonFungibleTokenError::InvalidLiveUntilLedger);
            }
            let approval_data = ApprovalData {
                approved: approved.clone(),
                live_until_ledger,
            };
            e.storage().temporary().set(&key, &approval_data);
            let live_for = live_until_ledger - current_ledger;
            e.storage().temporary().extend_ttl(&key, live_for, live_for);
            emit_approve(e, approver, approved, token_id, live_until_ledger);
        }

        pub fn approve(
            e: &Env,
            approver: &Address,
            approved: &Address,
            token_id: u32,
            live_until_ledger: u32,
        ) {
            approver.require_auth();
            let owner = Base::owner_of(e, token_id);
            Base::approve_for_owner(e, &owner, approver, approved, token_id, live_until_ledger);
        }

        pub fn approve_for_all(
            e: &Env,
            owner: &Address,
            operator: &Address,
            live_until_ledger: u32,
        ) {
            owner.require_auth();
            let key = NFTStorageKey::ApprovalForAll(owner.clone(), operator.clone());
            if live_until_ledger == 0 {
                e.storage().temporary().remove(&key);
                emit_approve_for_all(e, owner, operator, live_until_ledger);
                return;
            }
            let current_ledger = e.ledger().sequence();
            if live_until_ledger > e.ledger().max_live_until_ledger()
                || live_until_ledger < current_ledger
            {
                panic_with_error!(e, NonFungibleTokenError::InvalidLiveUntilLedger);
            }
            e.storage().temporary().set(&key, &live_until_ledger);
            let live_for = live_until_ledger - current_ledger;
            e.storage().temporary().extend_ttl(&key, live_for, live_for);
            emit_approve_for_all(e, owner, operator, live_until_ledger);
        }

        pub fn transfer(e: &Env, from: &Address, to: &Address, token_id: u32) {
            from.require_auth();
            Base::update(e, Some(from), Some(to), token_id);
            emit_transfer(e, from, to, token_id);
        }

        pub fn transfer_from(
            e: &Env,
            spender: &Address,
            from: &Address,
            to: &Address,
            token_id: u32,
        ) {
            spender.require_auth();
            Base::check_spender_approval(e, spender, from, token_id);
            Base::update(e, Some(from), Some(to), token_id);
            emit_transfer(e, from, to, token_id);
        }

        pub fn mint(e: &Env, to: &Address) -> u32 {
            let token_id = sequential::increment_token_id(e, 1);
            Base::update(e, None, Some(to), token_id);
            emit_mint(e, to, token_id);
            token_id
        }

        pub fn mint_with_id(e: &Env, to: &Address, token_id: u32) {
            Base::update(e, None, Some(to), token_id);
            emit_mint(e, to, token_id);
        }

        pub fn burn(e: &Env, from: &Address, token_id: u32) {
            from.require_auth();
            Base::update(e, Some(from), None, token_id);
            burnable::emit_burn(e, from, token_id);
        }

        pub fn burn_from(e: &Env, spender: &Address, from: &Address, token_id: u32) {
            spender.require_auth();
            Base::check_spender_approval(e, spender, from, token_id);
            Base::update(e, Some(from), None, token_id);
            burnable::emit_burn(e, from, token_id);
        }
    }

    pub mod sequential {
        use soroban_sdk_aeneas_shim::{contracttype, panic_with_error, Env};

        use super::NonFungibleTokenError;

        #[contracttype]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum NFTSequentialStorageKey {
            TokenIdCounter,
        }

        pub fn next_token_id(e: &Env) -> u32 {
            e.storage()
                .instance()
                .get(&NFTSequentialStorageKey::TokenIdCounter)
                .unwrap_or(0)
        }

        pub fn increment_token_id(e: &Env, amount: u32) -> u32 {
            let current_id = next_token_id(e);
            let Some(next_id) = current_id.checked_add(amount) else {
                panic_with_error!(e, NonFungibleTokenError::TokenIDsAreDepleted);
            };
            e.storage()
                .instance()
                .set(&NFTSequentialStorageKey::TokenIdCounter, &next_id);
            current_id
        }
    }

    pub mod burnable {
        use soroban_sdk_aeneas_shim::{contractevent, contracttrait, Address, Env};

        use super::Base;

        pub enum Burnable {}

        #[contractevent]
        #[derive(Clone, Debug, Eq, PartialEq)]
        pub struct Burn {
            #[topic]
            pub from: Address,
            pub token_id: u32,
        }

        pub fn emit_burn(e: &Env, from: &Address, token_id: u32) {
            Burn {
                from: from.clone(),
                token_id,
            }
            .publish(e);
        }

        #[contracttrait]
        pub trait NonFungibleBurnable {
            fn burn(e: &Env, from: Address, token_id: u32) {
                Base::burn(e, &from, token_id);
            }
            fn burn_from(e: &Env, spender: Address, from: Address, token_id: u32) {
                Base::burn_from(e, &spender, &from, token_id);
            }
        }
    }

    pub mod enumerable {
        use soroban_sdk_aeneas_shim::{
            contracttrait, contracttype, panic_with_error, Address, Env,
        };

        use super::{
            emit_mint, Base, NonFungibleTokenError, OWNER_EXTEND_AMOUNT, OWNER_TTL_THRESHOLD,
            TOKEN_EXTEND_AMOUNT, TOKEN_TTL_THRESHOLD,
        };

        pub struct Enumerable;

        #[contracttype]
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct OwnerTokensKey {
            pub owner: Address,
            pub index: u32,
        }

        #[contracttype]
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub enum NFTEnumerableStorageKey {
            TotalSupply,
            OwnerTokens(OwnerTokensKey),
            OwnerTokensIndex(u32),
            GlobalTokens(u32),
            GlobalTokensIndex(u32),
        }

        impl Enumerable {
            pub fn total_supply(e: &Env) -> u32 {
                e.storage()
                    .instance()
                    .get(&NFTEnumerableStorageKey::TotalSupply)
                    .unwrap_or(0)
            }

            pub fn get_owner_token_id(e: &Env, owner: &Address, index: u32) -> u32 {
                let key = NFTEnumerableStorageKey::OwnerTokens(OwnerTokensKey {
                    owner: owner.clone(),
                    index,
                });
                let Some(token_id) = e.storage().persistent().get::<_, u32>(&key) else {
                    panic_with_error!(e, NonFungibleTokenError::TokenNotFoundInOwnerList);
                };
                e.storage()
                    .persistent()
                    .extend_ttl(&key, OWNER_TTL_THRESHOLD, OWNER_EXTEND_AMOUNT);
                token_id
            }

            pub fn get_token_id(e: &Env, index: u32) -> u32 {
                let key = NFTEnumerableStorageKey::GlobalTokens(index);
                let Some(token_id) = e.storage().persistent().get::<_, u32>(&key) else {
                    panic_with_error!(e, NonFungibleTokenError::TokenNotFoundInGlobalList);
                };
                e.storage()
                    .persistent()
                    .extend_ttl(&key, TOKEN_TTL_THRESHOLD, TOKEN_EXTEND_AMOUNT);
                token_id
            }

            pub fn increment_total_supply(e: &Env) -> u32 {
                let total_supply = Enumerable::total_supply(e);
                let Some(new_total_supply) = total_supply.checked_add(1) else {
                    panic_with_error!(e, NonFungibleTokenError::TokenIDsAreDepleted);
                };
                e.storage()
                    .instance()
                    .set(&NFTEnumerableStorageKey::TotalSupply, &new_total_supply);
                total_supply
            }

            pub fn decrement_total_supply(e: &Env) -> u32 {
                let total_supply = Enumerable::total_supply(e);
                let Some(new_total_supply) = total_supply.checked_sub(1) else {
                    panic_with_error!(e, NonFungibleTokenError::MathOverflow);
                };
                e.storage()
                    .instance()
                    .set(&NFTEnumerableStorageKey::TotalSupply, &new_total_supply);
                new_total_supply
            }

            pub fn add_to_owner_enumeration(e: &Env, owner: &Address, token_id: u32) {
                let Some(owner_balance) = Base::balance(e, owner).checked_sub(1) else {
                    panic_with_error!(e, NonFungibleTokenError::MathOverflow);
                };
                e.storage().persistent().set(
                    &NFTEnumerableStorageKey::OwnerTokens(OwnerTokensKey {
                        owner: owner.clone(),
                        index: owner_balance,
                    }),
                    &token_id,
                );
                e.storage().persistent().set(
                    &NFTEnumerableStorageKey::OwnerTokensIndex(token_id),
                    &owner_balance,
                );
            }

            pub fn remove_from_owner_enumeration(
                e: &Env,
                owner: &Address,
                to_be_removed_id: u32,
            ) {
                let key = NFTEnumerableStorageKey::OwnerTokensIndex(to_be_removed_id);
                let Some(to_be_removed_index) = e.storage().persistent().get::<_, u32>(&key) else {
                    panic_with_error!(e, NonFungibleTokenError::TokenNotFoundInOwnerList);
                };
                e.storage()
                    .persistent()
                    .extend_ttl(&key, TOKEN_TTL_THRESHOLD, TOKEN_EXTEND_AMOUNT);

                let last_token_index = Base::balance(e, owner);
                if to_be_removed_index != last_token_index {
                    let last_token_id = Enumerable::get_owner_token_id(e, owner, last_token_index);
                    e.storage().persistent().set(
                        &NFTEnumerableStorageKey::OwnerTokens(OwnerTokensKey {
                            owner: owner.clone(),
                            index: to_be_removed_index,
                        }),
                        &last_token_id,
                    );
                    e.storage().persistent().set(
                        &NFTEnumerableStorageKey::OwnerTokensIndex(last_token_id),
                        &to_be_removed_index,
                    );
                }
                e.storage().persistent().remove(
                    &NFTEnumerableStorageKey::OwnerTokens(OwnerTokensKey {
                        owner: owner.clone(),
                        index: last_token_index,
                    }),
                );
                e.storage()
                    .persistent()
                    .remove(&NFTEnumerableStorageKey::OwnerTokensIndex(to_be_removed_id));
            }

            pub fn add_to_global_enumeration(e: &Env, token_id: u32, total_supply: u32) {
                e.storage().persistent().set(
                    &NFTEnumerableStorageKey::GlobalTokens(total_supply),
                    &token_id,
                );
                e.storage().persistent().set(
                    &NFTEnumerableStorageKey::GlobalTokensIndex(token_id),
                    &total_supply,
                );
            }

            pub fn remove_from_global_enumeration(
                e: &Env,
                to_be_removed_id: u32,
                last_token_index: u32,
            ) {
                let key = NFTEnumerableStorageKey::GlobalTokensIndex(to_be_removed_id);
                let Some(to_be_removed_index) = e.storage().persistent().get::<_, u32>(&key) else {
                    panic_with_error!(e, NonFungibleTokenError::TokenNotFoundInGlobalList);
                };
                e.storage()
                    .persistent()
                    .extend_ttl(&key, TOKEN_TTL_THRESHOLD, TOKEN_EXTEND_AMOUNT);

                let last_token_id = Enumerable::get_token_id(e, last_token_index);
                e.storage().persistent().set(
                    &NFTEnumerableStorageKey::GlobalTokens(to_be_removed_index),
                    &last_token_id,
                );
                e.storage().persistent().set(
                    &NFTEnumerableStorageKey::GlobalTokensIndex(last_token_id),
                    &to_be_removed_index,
                );
                e.storage()
                    .persistent()
                    .remove(&NFTEnumerableStorageKey::GlobalTokens(last_token_index));
                e.storage()
                    .persistent()
                    .remove(&NFTEnumerableStorageKey::GlobalTokensIndex(to_be_removed_id));
            }

            pub fn add_to_enumerations(e: &Env, owner: &Address, token_id: u32) {
                Enumerable::add_to_owner_enumeration(e, owner, token_id);
                let total_supply = Enumerable::increment_total_supply(e);
                Enumerable::add_to_global_enumeration(e, token_id, total_supply);
            }

            pub fn remove_from_enumerations(e: &Env, owner: &Address, token_id: u32) {
                Enumerable::remove_from_owner_enumeration(e, owner, token_id);
                let total_supply = Enumerable::decrement_total_supply(e);
                Enumerable::remove_from_global_enumeration(e, token_id, total_supply);
            }

            pub fn mint(e: &Env, to: &Address) -> u32 {
                let token_id = Base::mint(e, to);
                Enumerable::add_to_enumerations(e, to, token_id);
                token_id
            }

            pub fn mint_with_id(e: &Env, to: &Address, token_id: u32) {
                Base::update(e, None, Some(to), token_id);
                emit_mint(e, to, token_id);
                Enumerable::add_to_enumerations(e, to, token_id);
            }

            pub fn burn(e: &Env, from: &Address, token_id: u32) {
                Base::burn(e, from, token_id);
                Enumerable::remove_from_enumerations(e, from, token_id);
            }

            pub fn burn_from(e: &Env, spender: &Address, from: &Address, token_id: u32) {
                Base::burn_from(e, spender, from, token_id);
                Enumerable::remove_from_enumerations(e, from, token_id);
            }

            pub fn transfer(e: &Env, from: &Address, to: &Address, token_id: u32) {
                Base::transfer(e, from, to, token_id);
                if from != to {
                    Enumerable::remove_from_owner_enumeration(e, from, token_id);
                    Enumerable::add_to_owner_enumeration(e, to, token_id);
                }
            }

            pub fn transfer_from(
                e: &Env,
                spender: &Address,
                from: &Address,
                to: &Address,
                token_id: u32,
            ) {
                Base::transfer_from(e, spender, from, to, token_id);
                if from != to {
                    Enumerable::remove_from_owner_enumeration(e, from, token_id);
                    Enumerable::add_to_owner_enumeration(e, to, token_id);
                }
            }
        }

        #[contracttrait]
        pub trait NonFungibleEnumerable {
            fn total_supply(e: &Env) -> u32 {
                Enumerable::total_supply(e)
            }
            fn get_owner_token_id(e: &Env, owner: Address, index: u32) -> u32 {
                Enumerable::get_owner_token_id(e, &owner, index)
            }
            fn get_token_id(e: &Env, index: u32) -> u32 {
                Enumerable::get_token_id(e, index)
            }
        }
    }

    #[contracttrait]
    pub trait NonFungibleToken {
        type ContractType;

        fn balance(e: &Env, account: Address) -> u32 {
            Base::balance(e, &account)
        }
        fn owner_of(e: &Env, token_id: u32) -> Address {
            Base::owner_of(e, token_id)
        }
        fn transfer(e: &Env, from: Address, to: Address, token_id: u32) {
            Base::transfer(e, &from, &to, token_id);
        }
        fn transfer_from(e: &Env, spender: Address, from: Address, to: Address, token_id: u32) {
            Base::transfer_from(e, &spender, &from, &to, token_id);
        }
        fn approve(
            e: &Env,
            approver: Address,
            approved: Address,
            token_id: u32,
            live_until_ledger: u32,
        ) {
            Base::approve(e, &approver, &approved, token_id, live_until_ledger);
        }
        fn approve_for_all(
            e: &Env,
            owner: Address,
            operator: Address,
            live_until_ledger: u32,
        ) {
            Base::approve_for_all(e, &owner, &operator, live_until_ledger);
        }
        fn get_approved(e: &Env, token_id: u32) -> Option<Address> {
            Base::get_approved(e, token_id)
        }
        fn is_approved_for_all(e: &Env, owner: Address, operator: Address) -> bool {
            Base::is_approved_for_all(e, &owner, &operator)
        }
        fn name(e: &Env) -> String {
            Base::name(e)
        }
        fn symbol(e: &Env) -> String {
            Base::symbol(e)
        }
        fn token_uri(e: &Env, token_id: u32) -> String {
            Base::token_uri(e, token_id)
        }
    }
}

// ---------------------------------------------------------------------------
// 10. ERC-4626 Fungible Vault (`stellar-tokens::vault`)
// ---------------------------------------------------------------------------

pub mod vault {
    use soroban_sdk_aeneas_shim::{
        contracterror, contractevent, contracttrait, contracttype, panic_with_error, token,
        Address, Env,
    };

    use crate::{
        fungible::{
            capped::{check_cap, query_cap},
            total_supply::{decrease_total_supply, increase_total_supply, total_supply},
            Base,
        },
        math::{
            i128_fixed_point::{checked_mul_div_with_rounding, mul_div_with_rounding},
            Rounding,
        },
    };

    pub const MAX_DECIMALS_OFFSET: u32 = 10;

    #[contracterror]
    #[derive(Copy, Clone, Debug, Eq, PartialEq, PartialOrd, Ord)]
    #[repr(u32)]
    pub enum VaultTokenError {
        VaultAssetAddressNotSet = 400,
        VaultAssetAddressAlreadySet = 401,
        VaultVirtualDecimalsOffsetAlreadySet = 402,
        VaultInvalidAssetsAmount = 403,
        VaultInvalidSharesAmount = 404,
        VaultExceededMaxDeposit = 405,
        VaultExceededMaxMint = 406,
        VaultExceededMaxWithdraw = 407,
        VaultExceededMaxRedeem = 408,
        VaultMaxDecimalsOffsetExceeded = 409,
        MathOverflow = 410,
        VaultZeroShares = 411,
        VaultZeroAssets = 412,
    }

    #[contracttype]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum VaultStorageKey {
        AssetAddress,
        VirtualDecimalsOffset,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct Deposit {
        #[topic]
        pub operator: Address,
        #[topic]
        pub from: Address,
        #[topic]
        pub receiver: Address,
        pub assets: i128,
        pub shares: i128,
    }

    #[contractevent]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct Withdraw {
        #[topic]
        pub operator: Address,
        #[topic]
        pub receiver: Address,
        #[topic]
        pub owner: Address,
        pub assets: i128,
        pub shares: i128,
    }

    pub fn emit_deposit(
        e: &Env,
        operator: &Address,
        from: &Address,
        receiver: &Address,
        assets: i128,
        shares: i128,
    ) {
        Deposit {
            operator: operator.clone(),
            from: from.clone(),
            receiver: receiver.clone(),
            assets,
            shares,
        }
        .publish(e);
    }

    pub fn emit_withdraw(
        e: &Env,
        operator: &Address,
        receiver: &Address,
        owner: &Address,
        assets: i128,
        shares: i128,
    ) {
        Withdraw {
            operator: operator.clone(),
            receiver: receiver.clone(),
            owner: owner.clone(),
            assets,
            shares,
        }
        .publish(e);
    }

    pub struct Vault;

    impl Vault {
        pub fn balance(e: &Env, account: &Address) -> i128 {
            Base::balance(e, account)
        }

        pub fn total_supply(e: &Env) -> i128 {
            total_supply(e)
        }

        pub fn query_asset(e: &Env) -> Address {
            match e.storage().instance().get(&VaultStorageKey::AssetAddress) {
                Some(asset) => asset,
                None => panic_with_error!(e, VaultTokenError::VaultAssetAddressNotSet),
            }
        }

        pub fn set_asset(e: &Env, asset: Address) {
            if e.storage().instance().has(&VaultStorageKey::AssetAddress) {
                panic_with_error!(e, VaultTokenError::VaultAssetAddressAlreadySet);
            }
            e.storage()
                .instance()
                .set(&VaultStorageKey::AssetAddress, &asset);
        }

        pub fn get_decimals_offset(e: &Env) -> u32 {
            e.storage()
                .instance()
                .get(&VaultStorageKey::VirtualDecimalsOffset)
                .unwrap_or(0)
        }

        pub fn set_decimals_offset(e: &Env, offset: u32) {
            if offset > MAX_DECIMALS_OFFSET {
                panic_with_error!(e, VaultTokenError::VaultMaxDecimalsOffsetExceeded);
            }
            if e.storage()
                .instance()
                .has(&VaultStorageKey::VirtualDecimalsOffset)
            {
                panic_with_error!(e, VaultTokenError::VaultVirtualDecimalsOffsetAlreadySet);
            }
            e.storage()
                .instance()
                .set(&VaultStorageKey::VirtualDecimalsOffset, &offset);
        }

        pub fn get_underlying_asset_decimals(e: &Env) -> u32 {
            let token_client = token::Client::new(e, &Self::query_asset(e));
            token_client.decimals()
        }

        pub fn decimals(e: &Env) -> u32 {
            match Self::get_underlying_asset_decimals(e).checked_add(Self::get_decimals_offset(e)) {
                Some(d) => d,
                None => panic_with_error!(e, VaultTokenError::MathOverflow),
            }
        }

        pub fn total_assets(e: &Env) -> i128 {
            let token_client = token::Client::new(e, &Self::query_asset(e));
            token_client.balance(&e.current_contract_address())
        }

        pub fn convert_to_shares(e: &Env, assets: i128) -> i128 {
            Self::convert_to_shares_with_rounding(e, assets, Rounding::Floor)
        }

        pub fn convert_to_assets(e: &Env, shares: i128) -> i128 {
            Self::convert_to_assets_with_rounding(e, shares, Rounding::Floor)
        }

        pub fn convert_to_shares_with_rounding(e: &Env, assets: i128, rounding: Rounding) -> i128 {
            if assets < 0 {
                panic_with_error!(e, VaultTokenError::VaultInvalidAssetsAmount);
            }
            if assets == 0 {
                return 0;
            }
            let Some(pow) = 10_i128.checked_pow(Self::get_decimals_offset(e)) else {
                panic_with_error!(e, VaultTokenError::MathOverflow);
            };
            let Some(y) = Self::total_supply(e).checked_add(pow) else {
                panic_with_error!(e, VaultTokenError::MathOverflow);
            };
            let Some(denominator) = Self::total_assets(e).checked_add(1_i128) else {
                panic_with_error!(e, VaultTokenError::MathOverflow);
            };
            mul_div_with_rounding(e, assets, y, denominator, rounding)
        }

        pub fn convert_to_assets_with_rounding(e: &Env, shares: i128, rounding: Rounding) -> i128 {
            if shares < 0 {
                panic_with_error!(e, VaultTokenError::VaultInvalidSharesAmount);
            }
            if shares == 0 {
                return 0;
            }
            let Some(y) = Self::total_assets(e).checked_add(1_i128) else {
                panic_with_error!(e, VaultTokenError::MathOverflow);
            };
            let Some(pow) = 10_i128.checked_pow(Self::get_decimals_offset(e)) else {
                panic_with_error!(e, VaultTokenError::MathOverflow);
            };
            let Some(denominator) = Self::total_supply(e).checked_add(pow) else {
                panic_with_error!(e, VaultTokenError::MathOverflow);
            };
            mul_div_with_rounding(e, shares, y, denominator, rounding)
        }

        pub fn max_mint_under_supply_bound(e: &Env) -> i128 {
            let Some(virtual_shares) = 10_i128.checked_pow(Self::get_decimals_offset(e)) else {
                return 0;
            };
            let remaining = i128::MAX - virtual_shares - Self::total_supply(e);
            if remaining > 0 {
                remaining
            } else {
                0
            }
        }

        pub fn max_assets_for_shares(e: &Env, shares: i128) -> i128 {
            if shares <= 0 {
                return 0;
            }
            let Some(y) = Self::total_assets(e).checked_add(1) else {
                return 0;
            };
            let Some(pow) = 10_i128.checked_pow(Self::get_decimals_offset(e)) else {
                return 0;
            };
            let Some(denominator) = Self::total_supply(e).checked_add(pow) else {
                return 0;
            };
            checked_mul_div_with_rounding(e, shares, y, denominator, Rounding::Floor)
                .unwrap_or(i128::MAX)
        }

        pub fn max_mint(e: &Env, _receiver: Address) -> i128 {
            let supply_limit = Self::max_mint_under_supply_bound(e);
            if supply_limit == 0 {
                return 0;
            }
            let Some(assets_plus_one) = Self::total_assets(e).checked_add(1) else {
                return 0;
            };
            let effective_supply = i128::MAX - supply_limit;
            let payable = checked_mul_div_with_rounding(
                e,
                i128::MAX,
                effective_supply,
                assets_plus_one,
                Rounding::Floor,
            )
            .unwrap_or(i128::MAX);
            if supply_limit < payable {
                supply_limit
            } else {
                payable
            }
        }

        pub fn max_deposit(e: &Env, receiver: Address) -> i128 {
            Self::max_assets_for_shares(e, Self::max_mint(e, receiver))
        }

        pub fn preview_deposit(e: &Env, assets: i128) -> i128 {
            Self::convert_to_shares_with_rounding(e, assets, Rounding::Floor)
        }

        pub fn preview_mint(e: &Env, shares: i128) -> i128 {
            Self::convert_to_assets_with_rounding(e, shares, Rounding::Ceil)
        }

        pub fn max_withdraw(e: &Env, owner: Address) -> i128 {
            Self::convert_to_assets_with_rounding(e, Self::balance(e, &owner), Rounding::Floor)
        }

        pub fn preview_withdraw(e: &Env, assets: i128) -> i128 {
            Self::convert_to_shares_with_rounding(e, assets, Rounding::Ceil)
        }

        pub fn max_redeem(e: &Env, owner: Address) -> i128 {
            let shares = Self::balance(e, &owner);
            if Self::convert_to_assets(e, shares) == 0 {
                return 0;
            }
            shares
        }

        pub fn preview_redeem(e: &Env, shares: i128) -> i128 {
            Self::convert_to_assets_with_rounding(e, shares, Rounding::Floor)
        }

        pub fn deposit_internal(
            e: &Env,
            receiver: &Address,
            assets: i128,
            shares: i128,
            from: &Address,
            operator: &Address,
        ) {
            let Some(pow) = 10_i128.checked_pow(Self::get_decimals_offset(e)) else {
                panic_with_error!(e, VaultTokenError::MathOverflow);
            };
            let Some(new_supply) = Self::total_supply(e).checked_add(shares) else {
                panic_with_error!(e, VaultTokenError::MathOverflow);
            };
            if new_supply.checked_add(pow).is_none() {
                panic_with_error!(e, VaultTokenError::MathOverflow);
            }

            let token_client = token::Client::new(e, &Self::query_asset(e));
            if operator == from {
                token_client.transfer(from, e.current_contract_address(), &assets);
            } else {
                token_client.transfer_from(
                    operator,
                    from,
                    &e.current_contract_address(),
                    &assets,
                );
            }

            increase_total_supply(e, shares);
            Base::update(e, None, Some(receiver), shares);
        }

        pub fn withdraw_internal(
            e: &Env,
            receiver: &Address,
            owner: &Address,
            assets: i128,
            shares: i128,
            operator: &Address,
        ) {
            if operator != owner {
                Base::spend_allowance(e, owner, operator, shares);
            }
            Base::update(e, Some(owner), None, shares);
            decrease_total_supply(e, shares);
            let token_client = token::Client::new(e, &Self::query_asset(e));
            token_client.transfer(&e.current_contract_address(), receiver, &assets);
        }

        pub fn deposit(
            e: &Env,
            assets: i128,
            receiver: Address,
            from: Address,
            operator: Address,
        ) -> i128 {
            operator.require_auth();
            let shares = Self::preview_deposit(e, assets);
            if shares > Self::max_mint_under_supply_bound(e) {
                panic_with_error!(e, VaultTokenError::VaultExceededMaxDeposit);
            }
            if shares == 0 && assets > 0 {
                panic_with_error!(e, VaultTokenError::VaultZeroShares);
            }
            Self::deposit_internal(e, &receiver, assets, shares, &from, &operator);
            emit_deposit(e, &operator, &from, &receiver, assets, shares);
            shares
        }

        pub fn mint(
            e: &Env,
            shares: i128,
            receiver: Address,
            from: Address,
            operator: Address,
        ) -> i128 {
            operator.require_auth();
            let max_shares = Self::max_mint(e, receiver.clone());
            if shares > max_shares {
                panic_with_error!(e, VaultTokenError::VaultExceededMaxMint);
            }
            let assets = Self::preview_mint(e, shares);
            Self::deposit_internal(e, &receiver, assets, shares, &from, &operator);
            emit_deposit(e, &operator, &from, &receiver, assets, shares);
            assets
        }

        pub fn withdraw(
            e: &Env,
            assets: i128,
            receiver: Address,
            owner: Address,
            operator: Address,
        ) -> i128 {
            operator.require_auth();
            let max_assets = Self::max_withdraw(e, owner.clone());
            if assets > max_assets {
                panic_with_error!(e, VaultTokenError::VaultExceededMaxWithdraw);
            }
            let shares = Self::preview_withdraw(e, assets);
            Self::withdraw_internal(e, &receiver, &owner, assets, shares, &operator);
            emit_withdraw(e, &operator, &receiver, &owner, assets, shares);
            shares
        }

        pub fn redeem(
            e: &Env,
            shares: i128,
            receiver: Address,
            owner: Address,
            operator: Address,
        ) -> i128 {
            operator.require_auth();
            let max_shares = Self::max_redeem(e, owner.clone());
            if shares > max_shares {
                panic_with_error!(e, VaultTokenError::VaultExceededMaxRedeem);
            }
            let assets = Self::preview_redeem(e, shares);
            if assets == 0 && shares > 0 {
                panic_with_error!(e, VaultTokenError::VaultZeroAssets);
            }
            Self::withdraw_internal(e, &receiver, &owner, assets, shares, &operator);
            emit_withdraw(e, &operator, &receiver, &owner, assets, shares);
            assets
        }
    }

    impl crate::fungible::ContractOverrides for Vault {
        fn total_supply(e: &Env) -> i128 {
            Vault::total_supply(e)
        }
        fn decimals(e: &Env) -> u32 {
            Vault::decimals(e)
        }
    }

    pub struct CappedVault;

    impl CappedVault {
        pub fn max_mint(e: &Env, receiver: Address) -> i128 {
            let remaining_raw = query_cap(e).saturating_sub(total_supply(e));
            let remaining = if remaining_raw > 0 { remaining_raw } else { 0 };
            let vault_limit = Vault::max_mint(e, receiver);
            if remaining < vault_limit {
                remaining
            } else {
                vault_limit
            }
        }

        pub fn max_deposit(e: &Env, receiver: Address) -> i128 {
            Vault::max_assets_for_shares(e, CappedVault::max_mint(e, receiver))
        }

        pub fn deposit(
            e: &Env,
            assets: i128,
            receiver: Address,
            from: Address,
            operator: Address,
        ) -> i128 {
            check_cap(e, Vault::preview_deposit(e, assets), total_supply(e));
            Vault::deposit(e, assets, receiver, from, operator)
        }

        pub fn mint(
            e: &Env,
            shares: i128,
            receiver: Address,
            from: Address,
            operator: Address,
        ) -> i128 {
            check_cap(e, shares, total_supply(e));
            Vault::mint(e, shares, receiver, from, operator)
        }
    }

    #[contracttrait]
    pub trait FungibleVault {
        fn query_asset(e: &Env) -> Address {
            Vault::query_asset(e)
        }
        fn total_assets(e: &Env) -> i128 {
            Vault::total_assets(e)
        }
        fn convert_to_shares(e: &Env, assets: i128) -> i128 {
            Vault::convert_to_shares(e, assets)
        }
        fn convert_to_assets(e: &Env, shares: i128) -> i128 {
            Vault::convert_to_assets(e, shares)
        }
        fn max_deposit(e: &Env, receiver: Address) -> i128 {
            Vault::max_deposit(e, receiver)
        }
        fn preview_deposit(e: &Env, assets: i128) -> i128 {
            Vault::preview_deposit(e, assets)
        }
        fn deposit(
            e: &Env,
            assets: i128,
            receiver: Address,
            from: Address,
            operator: Address,
        ) -> i128 {
            Vault::deposit(e, assets, receiver, from, operator)
        }
        fn max_mint(e: &Env, receiver: Address) -> i128 {
            Vault::max_mint(e, receiver)
        }
        fn preview_mint(e: &Env, shares: i128) -> i128 {
            Vault::preview_mint(e, shares)
        }
        fn mint(
            e: &Env,
            shares: i128,
            receiver: Address,
            from: Address,
            operator: Address,
        ) -> i128 {
            Vault::mint(e, shares, receiver, from, operator)
        }
        fn max_withdraw(e: &Env, owner: Address) -> i128 {
            Vault::max_withdraw(e, owner)
        }
        fn preview_withdraw(e: &Env, assets: i128) -> i128 {
            Vault::preview_withdraw(e, assets)
        }
        fn withdraw(
            e: &Env,
            assets: i128,
            receiver: Address,
            owner: Address,
            operator: Address,
        ) -> i128 {
            Vault::withdraw(e, assets, receiver, owner, operator)
        }
        fn max_redeem(e: &Env, owner: Address) -> i128 {
            Vault::max_redeem(e, owner)
        }
        fn preview_redeem(e: &Env, shares: i128) -> i128 {
            Vault::preview_redeem(e, shares)
        }
        fn redeem(
            e: &Env,
            shares: i128,
            receiver: Address,
            owner: Address,
            operator: Address,
        ) -> i128 {
            Vault::redeem(e, shares, receiver, owner, operator)
        }
    }
}

// ---------------------------------------------------------------------------
// 11. Macro Expansion & NFT / OZ Contract Compile-Time Verification
// ---------------------------------------------------------------------------

#[doc(hidden)]
pub mod _macro_compile_smoke {
    use soroban_sdk_aeneas_shim::{
        contract, contractimpl, Address, BytesN, Env, String,
    };

    use crate::{
        macros::{
            default_impl, has_any_role, has_role, only_admin, only_any_role, only_owner,
            only_role, when_not_paused, when_paused,
        },
        non_fungible::{enumerable::Enumerable, sequential, Base as NftBase, NonFungibleToken},
        ownable::Ownable,
        pausable,
        upgradeable,
    };

    #[contract]
    pub struct SmokeOzContract;

    #[contractimpl]
    impl SmokeOzContract {
        #[only_owner]
        pub fn owner_action(e: &Env, x: u32) -> u32 {
            x + 1
        }

        #[only_owner]
        pub fn owner_action_mut(e: &mut Env, new_wasm: BytesN<32>) {
            upgradeable::upgrade_mut(e, &new_wasm);
        }

        #[only_admin]
        #[when_not_paused]
        pub fn admin_unpaused_action(e: &Env, v: i128) -> i128 {
            v
        }

        #[only_owner]
        #[when_paused]
        pub fn emergency_unpause(e: &mut Env) {
            pausable::unpause_mut(e);
        }

        #[only_role(caller, "minter")]
        pub fn mint_nft(e: &Env, caller: Address, to: Address) -> u32 {
            let _ = &caller;
            Enumerable::mint(e, &to)
        }

        #[has_role(caller, "operator")]
        pub fn check_operator(e: &Env, caller: &Address) -> u32 {
            let _ = caller;
            sequential::next_token_id(e)
        }

        #[only_any_role(caller, ["pauser", "guardian"])]
        pub fn pause_contract(e: &Env, caller: Address) {
            let _ = &caller;
            pausable::pause(e);
        }

        // OpenZeppelin passes a by-value `Env` to the guard as `&env`. These
        // must keep their guards exactly like the reference forms above.
        #[only_owner]
        pub fn owner_action_by_value(env: Env, x: u32) -> u32 {
            let _ = &env;
            x + 1
        }

        #[when_not_paused]
        pub fn unpaused_action_by_value(env: Env, v: i128) -> i128 {
            let _ = &env;
            v
        }

        #[only_role(caller, "minter")]
        pub fn role_action_by_value(env: Env, caller: Address) -> u32 {
            let _ = (&env, &caller);
            7
        }

        #[has_any_role(caller, ["auditor", "viewer"])]
        pub fn format_token_uri(e: &Env, caller: &Address, token_id: u32) -> String {
            let _ = caller;
            NftBase::token_uri(e, token_id)
        }
    }

    #[default_impl]
    #[contractimpl(contracttrait)]
    impl Ownable for SmokeOzContract {}

    #[default_impl]
    #[contractimpl(contracttrait)]
    impl NonFungibleToken for SmokeOzContract {
        type ContractType = Enumerable;
    }

    #[contract]
    pub struct SmokeVaultContract;

    #[contractimpl(contracttrait)]
    impl crate::fungible::FungibleToken for SmokeVaultContract {
        type ContractType = crate::vault::Vault;
    }

    #[soroban_sdk_aeneas_shim::contractevent]
    #[derive(Clone, Debug)]
    pub enum SmokeEnumEvent<T> {
        Ping(#[topic] Address, T),
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        _macro_compile_smoke::SmokeOzContract,
        math::{i128_fixed_point, Rounding},
    };
    use soroban_sdk_aeneas_shim::Env;

    #[test]
    fn i128_fixed_point_rounding_modes_match_oz() {
        let env = Env::default();
        assert_eq!(
            i128_fixed_point::mul_div_with_rounding(&env, 7, 5, 3, Rounding::Floor),
            11
        );
        assert_eq!(
            i128_fixed_point::mul_div_with_rounding(&env, 7, 5, 3, Rounding::Ceil),
            12
        );
        assert_eq!(
            i128_fixed_point::mul_div_with_rounding(&env, -7, 5, 3, Rounding::Floor),
            -12
        );
        assert_eq!(
            i128_fixed_point::mul_div_with_rounding(&env, -7, 5, 3, Rounding::Ceil),
            -11
        );
        assert_eq!(
            i128_fixed_point::mul_div_with_rounding(&env, -7, 5, 3, Rounding::Truncate),
            -11
        );
        assert_eq!(
            i128_fixed_point::checked_mul_div_with_rounding(&env, 7, 5, 0, Rounding::Floor),
            None
        );
    }

    #[test]
    #[should_panic(expected = "host function")]
    fn only_owner_macro_injects_enforce_owner_auth() {
        let env = Env::default();
        // Without macro injection this would return 6; with injection it invokes get_owner(&env).
        let _ = SmokeOzContract::owner_action(&env, 5);
    }

    #[test]
    #[should_panic(expected = "host function")]
    fn only_admin_and_when_not_paused_macros_inject_guards() {
        let env = Env::default();
        let _ = SmokeOzContract::admin_unpaused_action(&env, 42);
    }

    #[test]
    #[should_panic(expected = "host function")]
    fn by_value_env_only_owner_keeps_guard() {
        // A pass-through expansion would return 6 without touching the host.
        let _ = SmokeOzContract::owner_action_by_value(Env::default(), 5);
    }

    #[test]
    #[should_panic(expected = "host function")]
    fn by_value_env_when_not_paused_keeps_guard() {
        let _ = SmokeOzContract::unpaused_action_by_value(Env::default(), 42);
    }

    #[test]
    #[should_panic(expected = "host function")]
    fn mut_env_macros_inject_guards() {
        let mut env = Env::default();
        SmokeOzContract::emergency_unpause(&mut env);
    }
}
