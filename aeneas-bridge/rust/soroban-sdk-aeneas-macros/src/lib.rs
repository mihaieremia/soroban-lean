extern crate proc_macro;
use proc_macro::TokenStream;

/// Stub `#[contracttype]` for Aeneas extraction (passes item through unchanged).
#[proc_macro_attribute]
pub fn contracttype(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}

/// Stub `#[contracterror]` for Aeneas extraction (passes item through unchanged).
#[proc_macro_attribute]
pub fn contracterror(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}

/// Stub `#[contract]` for Aeneas extraction.
#[proc_macro_attribute]
pub fn contract(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}

/// Stub `#[contractimpl]` for Aeneas extraction.
#[proc_macro_attribute]
pub fn contractimpl(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}

/// Stub `#[contractmeta]` for Aeneas extraction.
#[proc_macro_attribute]
pub fn contractmeta(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}

/// Stub `#[contractclient]` for Aeneas extraction.
#[proc_macro_attribute]
pub fn contractclient(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}
