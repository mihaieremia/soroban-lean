//! Pure `proc_macro` stand-ins for OpenZeppelin `stellar-macros` (`0.8.0`).
//!
//! Injects explicit guard calls (`enforce_owner_auth`, `enforce_admin_auth`,
//! `when_not_paused`, `when_paused`, `ensure_role`, `has_role`) at the start of
//! functions whose first argument is `e: Env`, `e: &Env` or `e: &mut Env`, so
//! Charon and Aeneas can extract every guarded entrypoint without external
//! macro crates. As in OpenZeppelin's `parse_env_arg`, a by-value `Env` is
//! passed as `&e`. Every other shape (trait declarations, missing or unnamed
//! `Env`, malformed role arguments) is a `compile_error!`: a guard is never
//! dropped by passing the item through unchanged.

extern crate proc_macro;
use proc_macro::{Delimiter, Group, Ident, Literal, Span, TokenStream, TokenTree};

fn split_top_level_commas(stream: TokenStream) -> Vec<Vec<TokenTree>> {
    let mut parts: Vec<Vec<TokenTree>> = Vec::new();
    let mut current: Vec<TokenTree> = Vec::new();
    let mut angle_depth: usize = 0;

    for tt in stream {
        match &tt {
            TokenTree::Punct(p) if p.as_char() == '<' => {
                angle_depth += 1;
                current.push(tt);
            }
            TokenTree::Punct(p) if p.as_char() == '>' => {
                angle_depth = angle_depth.saturating_sub(1);
                current.push(tt);
            }
            TokenTree::Punct(p) if p.as_char() == ',' && angle_depth == 0 => {
                if !current.is_empty() {
                    parts.push(current);
                    current = Vec::new();
                }
            }
            _ => current.push(tt),
        }
    }
    if !current.is_empty() {
        parts.push(current);
    }
    parts
}

fn skip_leading_param_attrs(tokens: &[TokenTree]) -> usize {
    let mut idx = 0;
    while idx + 1 < tokens.len() {
        match (&tokens[idx], &tokens[idx + 1]) {
            (TokenTree::Punct(p), TokenTree::Group(g))
                if p.as_char() == '#' && g.delimiter() == Delimiter::Bracket =>
            {
                idx += 2;
            }
            _ => break,
        }
    }
    idx
}

/// Checks if `ty_tokens` matches `&Env`, `&mut Env`, `&'a Env`, `&'a mut path::Env`, etc.
fn is_ref_to_type_named(ty_tokens: &[TokenTree], expected_last_ident: &str) -> Option<bool> {
    if ty_tokens.is_empty() {
        return None;
    }
    let mut i = 0;
    let is_ref = match &ty_tokens[i] {
        TokenTree::Punct(p) if p.as_char() == '&' => {
            i += 1;
            if i + 1 < ty_tokens.len() {
                if let (TokenTree::Punct(ap), TokenTree::Ident(_)) =
                    (&ty_tokens[i], &ty_tokens[i + 1])
                {
                    if ap.as_char() == '\'' {
                        i += 2;
                    }
                }
            }
            if i < ty_tokens.len() {
                if let TokenTree::Ident(id) = &ty_tokens[i] {
                    if id.to_string() == "mut" {
                        i += 1;
                    }
                }
            }
            true
        }
        _ => false,
    };

    if i >= ty_tokens.len() {
        return None;
    }
    if i + 1 < ty_tokens.len() {
        if let (TokenTree::Punct(c1), TokenTree::Punct(c2)) = (&ty_tokens[i], &ty_tokens[i + 1]) {
            if c1.as_char() == ':' && c2.as_char() == ':' {
                i += 2;
            }
        }
    }

    let mut last_ident: Option<String> = None;
    while i < ty_tokens.len() {
        match &ty_tokens[i] {
            TokenTree::Ident(id) => {
                last_ident = Some(id.to_string());
                i += 1;
                if i < ty_tokens.len() {
                    if i + 1 < ty_tokens.len() {
                        if let (TokenTree::Punct(c1), TokenTree::Punct(c2)) =
                            (&ty_tokens[i], &ty_tokens[i + 1])
                        {
                            if c1.as_char() == ':' && c2.as_char() == ':' {
                                i += 2;
                                continue;
                            }
                        }
                    }
                    return None;
                }
            }
            _ => return None,
        }
    }

    match last_ident {
        Some(name) if name == expected_last_ident => Some(is_ref),
        _ => None,
    }
}

fn parse_typed_param(param: &[TokenTree]) -> Option<(Ident, &[TokenTree])> {
    let mut i = skip_leading_param_attrs(param);
    if i < param.len() {
        if let TokenTree::Ident(id) = &param[i] {
            if id.to_string() == "mut" {
                i += 1;
            }
        }
    }
    if i + 1 >= param.len() {
        return None;
    }
    let ident = match &param[i] {
        TokenTree::Ident(id) if id.to_string() != "self" => id.clone(),
        _ => return None,
    };
    match &param[i + 1] {
        TokenTree::Punct(p) if p.as_char() == ':' => Some((ident, &param[i + 2..])),
        _ => None,
    }
}

struct ParsedFn {
    tokens: Vec<TokenTree>,
    params: Vec<Vec<TokenTree>>,
    env_ident: Ident,
    env_is_ref: bool,
    body_stream: TokenStream,
    body_span: Span,
}

impl ParsedFn {
    /// The `&Env` expression for the guard call: `e` for references, `&e` by value.
    fn env_arg(&self) -> String {
        if self.env_is_ref {
            self.env_ident.to_string()
        } else {
            format!("&{}", self.env_ident)
        }
    }
}

/// Emit a compile error at the attribute and keep the item so the build reports
/// only this cause. The build still fails, so the guard cannot be lost.
fn reject(macro_name: &str, reason: &str, item: TokenStream) -> TokenStream {
    let message = format!("#[{macro_name}] (stellar-macros-aeneas-shim): {reason}");
    let mut out: TokenStream = format!("::core::compile_error!({message:?});")
        .parse()
        .expect("compile_error! invocation");
    out.extend(item);
    out
}

fn parse_fn_with_env(item: &TokenStream) -> Option<ParsedFn> {
    let tokens: Vec<TokenTree> = item.clone().into_iter().collect();
    if tokens.len() < 4 {
        return None;
    }

    let (body_stream, body_span) = match tokens.last()? {
        TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => (g.stream(), g.span()),
        _ => return None,
    };

    let mut idx = 0;
    let mut found_fn = false;
    while idx < tokens.len() - 1 {
        if let TokenTree::Ident(id) = &tokens[idx] {
            if id.to_string() == "fn" {
                found_fn = true;
                idx += 1;
                break;
            }
        }
        idx += 1;
    }
    if !found_fn || idx >= tokens.len() - 1 {
        return None;
    }

    // Function identifier
    match &tokens[idx] {
        TokenTree::Ident(_) => idx += 1,
        _ => return None,
    }

    // Optional `<...>` generics
    if idx < tokens.len() - 1 {
        if let TokenTree::Punct(p) = &tokens[idx] {
            if p.as_char() == '<' {
                let mut depth = 0usize;
                while idx < tokens.len() - 1 {
                    match &tokens[idx] {
                        TokenTree::Punct(q) if q.as_char() == '<' => depth += 1,
                        TokenTree::Punct(q) if q.as_char() == '>' => {
                            depth = depth.saturating_sub(1);
                            if depth == 0 {
                                idx += 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                    idx += 1;
                }
            }
        }
    }

    let params_group = match tokens.get(idx)? {
        TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis => g,
        _ => return None,
    };

    let params = split_top_level_commas(params_group.stream());
    let first_param = params.first()?;
    let (env_ident, env_ty) = parse_typed_param(first_param)?;
    let env_is_ref = is_ref_to_type_named(env_ty, "Env")?;

    Some(ParsedFn {
        tokens,
        params,
        env_ident,
        env_is_ref,
        body_stream,
        body_span,
    })
}

fn find_address_param_is_ref(params: &[Vec<TokenTree>], target_name: &str) -> Option<bool> {
    for param in params {
        if let Some((ident, ty)) = parse_typed_param(param) {
            if ident.to_string() == target_name {
                return is_ref_to_type_named(ty, "Address");
            }
        }
    }
    None
}

fn prepend_to_fn_body(parsed: ParsedFn, prefix_code: &str) -> Option<TokenStream> {
    let mut new_body: Vec<TokenTree> = prefix_code.parse::<TokenStream>().ok()?.into_iter().collect();
    let mut inner_block = Group::new(Delimiter::Brace, parsed.body_stream);
    inner_block.set_span(parsed.body_span);
    new_body.push(TokenTree::Group(inner_block));

    let mut outer_block = Group::new(Delimiter::Brace, new_body.into_iter().collect());
    outer_block.set_span(parsed.body_span);

    let mut out = parsed.tokens;
    let last_idx = out.len() - 1;
    out[last_idx] = TokenTree::Group(outer_block);
    Some(out.into_iter().collect())
}

const FN_SHAPE: &str = "expected a function with a body whose first parameter is `name: Env`, \
                        `name: &Env` or `name: &mut Env`";

fn inject_env_guard(
    macro_name: &str,
    attr: TokenStream,
    item: TokenStream,
    call_template: &str,
    discard_result: bool,
) -> TokenStream {
    if !attr.is_empty() {
        return reject(macro_name, "this macro does not accept any arguments", item);
    }
    let Some(parsed) = parse_fn_with_env(&item) else {
        return reject(macro_name, FN_SHAPE, item);
    };
    let env_arg = parsed.env_arg();
    let stmt = if discard_result {
        format!("let _ = {call_template}({env_arg});")
    } else {
        format!("{call_template}({env_arg});")
    };
    match prepend_to_fn_body(parsed, &stmt) {
        Some(out) => out,
        None => reject(macro_name, "could not inject the guard call", item),
    }
}

fn is_string_literal(lit: &Literal) -> bool {
    let s = lit.to_string();
    s.starts_with('"') && s.ends_with('"')
}

const ROLE_ADDRESS: &str = "the named account must be a parameter of type `Address` or `&Address`";

fn inject_single_role_guard(
    macro_name: &str,
    attr: TokenStream,
    item: TokenStream,
    require_auth: bool,
) -> TokenStream {
    let raw_attr: Vec<TokenTree> = attr.into_iter().collect();
    let attr_tokens = if matches!(raw_attr.last(), Some(TokenTree::Punct(p)) if p.as_char() == ',') {
        &raw_attr[..raw_attr.len() - 1]
    } else {
        &raw_attr[..]
    };
    let shape = "expected `(account, \"role\")`";
    if attr_tokens.len() != 3 {
        return reject(macro_name, shape, item);
    }
    let (account_ident, role_lit) = match (&attr_tokens[0], &attr_tokens[1], &attr_tokens[2]) {
        (TokenTree::Ident(id), TokenTree::Punct(p), TokenTree::Literal(lit))
            if p.as_char() == ',' && is_string_literal(lit) =>
        {
            (id.to_string(), lit.to_string())
        }
        _ => return reject(macro_name, shape, item),
    };

    let Some(parsed) = parse_fn_with_env(&item) else {
        return reject(macro_name, FN_SHAPE, item);
    };
    let Some(is_addr_ref) = find_address_param_is_ref(&parsed.params, &account_ident) else {
        return reject(macro_name, ROLE_ADDRESS, item);
    };
    let env_name = parsed.env_arg();
    let addr_arg = if is_addr_ref {
        account_ident.clone()
    } else {
        format!("&{account_ident}")
    };
    let auth_stmt = if require_auth {
        format!("{account_ident}.require_auth();")
    } else {
        String::new()
    };
    let prefix = format!(
        "::stellar_oz_aeneas_shim::access_control::ensure_role({env_name}, &::stellar_oz_aeneas_shim::Symbol::new({env_name}, {role_lit}), {addr_arg}); {auth_stmt}"
    );
    match prepend_to_fn_body(parsed, &prefix) {
        Some(out) => out,
        None => reject(macro_name, "could not inject the guard call", item),
    }
}

fn inject_any_role_guard(
    macro_name: &str,
    attr: TokenStream,
    item: TokenStream,
    require_auth: bool,
) -> TokenStream {
    let raw_attr: Vec<TokenTree> = attr.into_iter().collect();
    let attr_tokens = if matches!(raw_attr.last(), Some(TokenTree::Punct(p)) if p.as_char() == ',') {
        &raw_attr[..raw_attr.len() - 1]
    } else {
        &raw_attr[..]
    };
    let shape = "expected `(account, [\"role\", ...])` with at least one string literal role";
    if attr_tokens.len() != 3 {
        return reject(macro_name, shape, item);
    }
    let (account_ident, roles_group) = match (&attr_tokens[0], &attr_tokens[1], &attr_tokens[2]) {
        (TokenTree::Ident(id), TokenTree::Punct(p), TokenTree::Group(g))
            if p.as_char() == ',' && g.delimiter() == Delimiter::Bracket =>
        {
            (id.to_string(), g)
        }
        _ => return reject(macro_name, shape, item),
    };

    let role_items = split_top_level_commas(roles_group.stream());
    if role_items.is_empty() {
        return reject(macro_name, shape, item);
    }
    let mut role_lits: Vec<String> = Vec::with_capacity(role_items.len());
    for entry in role_items {
        if entry.len() != 1 {
            return reject(macro_name, shape, item);
        }
        match &entry[0] {
            TokenTree::Literal(lit) if is_string_literal(lit) => role_lits.push(lit.to_string()),
            _ => return reject(macro_name, shape, item),
        }
    }

    let Some(parsed) = parse_fn_with_env(&item) else {
        return reject(macro_name, FN_SHAPE, item);
    };
    let Some(is_addr_ref) = find_address_param_is_ref(&parsed.params, &account_ident) else {
        return reject(macro_name, ROLE_ADDRESS, item);
    };
    let env_name = parsed.env_arg();
    let addr_arg = if is_addr_ref {
        account_ident.clone()
    } else {
        format!("&{account_ident}")
    };

    let mut cond = String::new();
    for (idx, lit) in role_lits.iter().enumerate() {
        if idx > 0 {
            cond.push_str(" || ");
        }
        cond.push_str(&format!(
            "::stellar_oz_aeneas_shim::access_control::has_role({env_name}, {addr_arg}, &::stellar_oz_aeneas_shim::Symbol::new({env_name}, {lit})).is_some()"
        ));
    }
    let auth_stmt = if require_auth {
        format!("{account_ident}.require_auth();")
    } else {
        String::new()
    };
    let prefix = format!(
        "if !({cond}) {{ ::stellar_oz_aeneas_shim::access_control::fail_unauthorized({env_name}); }} {auth_stmt}"
    );
    match prepend_to_fn_body(parsed, &prefix) {
        Some(out) => out,
        None => reject(macro_name, "could not inject the guard call", item),
    }
}

/// Enforces owner authorization via `stellar_oz_aeneas_shim::ownable::enforce_owner_auth(e)`.
#[proc_macro_attribute]
pub fn only_owner(attr: TokenStream, item: TokenStream) -> TokenStream {
    inject_env_guard(
        "only_owner",
        attr,
        item,
        "::stellar_oz_aeneas_shim::ownable::enforce_owner_auth",
        true,
    )
}

/// Enforces admin authorization via `stellar_oz_aeneas_shim::access_control::enforce_admin_auth(e)`.
#[proc_macro_attribute]
pub fn only_admin(attr: TokenStream, item: TokenStream) -> TokenStream {
    inject_env_guard(
        "only_admin",
        attr,
        item,
        "::stellar_oz_aeneas_shim::access_control::enforce_admin_auth",
        true,
    )
}

/// Enforces role membership and `account.require_auth()` before executing the body.
#[proc_macro_attribute]
pub fn only_role(attr: TokenStream, item: TokenStream) -> TokenStream {
    inject_single_role_guard("only_role", attr, item, true)
}

/// Enforces role membership without calling `account.require_auth()`.
#[proc_macro_attribute]
pub fn has_role(attr: TokenStream, item: TokenStream) -> TokenStream {
    inject_single_role_guard("has_role", attr, item, false)
}

/// Enforces membership in at least one listed role and calls `account.require_auth()`.
#[proc_macro_attribute]
pub fn only_any_role(attr: TokenStream, item: TokenStream) -> TokenStream {
    inject_any_role_guard("only_any_role", attr, item, true)
}

/// Enforces membership in at least one listed role without calling `account.require_auth()`.
#[proc_macro_attribute]
pub fn has_any_role(attr: TokenStream, item: TokenStream) -> TokenStream {
    inject_any_role_guard("has_any_role", attr, item, false)
}

/// Enforces unpaused state via `stellar_oz_aeneas_shim::pausable::when_not_paused(e)`.
#[proc_macro_attribute]
pub fn when_not_paused(attr: TokenStream, item: TokenStream) -> TokenStream {
    inject_env_guard(
        "when_not_paused",
        attr,
        item,
        "::stellar_oz_aeneas_shim::pausable::when_not_paused",
        false,
    )
}

/// Enforces paused state via `stellar_oz_aeneas_shim::pausable::when_paused(e)`.
#[proc_macro_attribute]
pub fn when_paused(attr: TokenStream, item: TokenStream) -> TokenStream {
    inject_env_guard(
        "when_paused",
        attr,
        item,
        "::stellar_oz_aeneas_shim::pausable::when_paused",
        false,
    )
}

/// Passthrough `#[default_impl]` attribute for OpenZeppelin trait `impl` blocks.
#[proc_macro_attribute]
pub fn default_impl(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}
