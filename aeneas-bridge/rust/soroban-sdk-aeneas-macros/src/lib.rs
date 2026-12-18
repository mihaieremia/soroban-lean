extern crate proc_macro;
use proc_macro::{Delimiter, Group, Ident, TokenStream, TokenTree};
use std::path::{Path, PathBuf};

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

fn is_ident(token: &TokenTree, name: &str) -> bool {
    matches!(token, TokenTree::Ident(id) if id.to_string() == name)
}

fn is_punct(token: &TokenTree, ch: char) -> bool {
    matches!(token, TokenTree::Punct(p) if p.as_char() == ch)
}

fn tokens_to_string(tokens: &[TokenTree]) -> String {
    tokens.iter().cloned().collect::<TokenStream>().to_string()
}

fn compile_err(msg: &str) -> TokenStream {
    format!("::core::compile_error!({msg:?});")
        .parse()
        .unwrap()
}

fn mark_contract_methods(body: Group) -> (Group, Vec<String>) {
    let tokens: Vec<_> = body.stream().into_iter().collect();
    let mut starts = Vec::new();
    let mut fn_names = Vec::new();
    for (index, pair) in tokens.windows(2).enumerate() {
        // A function pointer type is followed by a parenthesis, not a name.
        if !is_ident(&pair[0], "fn") {
            continue;
        }
        let TokenTree::Ident(fn_id) = &pair[1] else {
            continue;
        };
        fn_names.push(fn_id.to_string());
        let mut start = index;
        while let Some(previous) = start.checked_sub(1) {
            let token = &tokens[previous];
            if ["pub", "const", "async", "unsafe", "extern", "default"]
                .iter()
                .any(|qualifier| is_ident(token, qualifier))
            {
                start = previous;
            } else if previous > 0
                && (matches!(token, TokenTree::Literal(_))
                    && is_ident(&tokens[previous - 1], "extern")
                    || matches!(token, TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis)
                        && is_ident(&tokens[previous - 1], "pub"))
            {
                start = previous - 1;
            } else {
                break;
            }
        }
        starts.push(start);
    }
    let marker: TokenStream = r##"#[doc = "srbl:soroban-entrypoint"]"##.parse().unwrap();
    let mut marked = TokenStream::new();
    let mut starts = starts.into_iter().peekable();
    for (index, token) in tokens.into_iter().enumerate() {
        if starts.peek() == Some(&index) {
            marked.extend(marker.clone());
            starts.next();
        }
        marked.extend([token]);
    }
    let mut group = Group::new(Delimiter::Brace, marked);
    group.set_span(body.span());
    (group, fn_names)
}

fn has_contracttrait_attr(attr: TokenStream) -> bool {
    let tokens: Vec<_> = attr.into_iter().collect();
    tokens.iter().any(|t| is_ident(t, "contracttrait"))
}

fn parse_impl_header(tokens: &[TokenTree]) -> (Option<String>, Option<String>) {
    // Locate `impl [<...>] [TraitPath for] SelfTy [where ...] { ... }`
    let Some(impl_idx) = tokens.iter().position(|t| is_ident(t, "impl")) else {
        return (None, None);
    };
    let header_end = tokens
        .len()
        .checked_sub(1)
        .unwrap_or(tokens.len());
    let header = &tokens[impl_idx + 1..header_end];
    // Skip optional `impl<...>` generic parameter list.
    let mut pos = 0;
    if header.first().is_some_and(|t| is_punct(t, '<')) {
        let mut depth = 0usize;
        while pos < header.len() {
            if is_punct(&header[pos], '<') {
                depth += 1;
            } else if is_punct(&header[pos], '>') {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    pos += 1;
                    break;
                }
            }
            pos += 1;
        }
    }
    let rest = &header[pos..];
    // Stop at `where` if present.
    let where_idx = rest.iter().position(|t| is_ident(t, "where")).unwrap_or(rest.len());
    let head = &rest[..where_idx];
    // Look for top-level `for` separating TraitPath and SelfTy.
    let mut angle = 0usize;
    let mut for_idx = None;
    for (idx, tok) in head.iter().enumerate() {
        if is_punct(tok, '<') {
            angle += 1;
        } else if is_punct(tok, '>') && !(idx > 0 && is_punct(&head[idx - 1], '-')) {
            angle = angle.saturating_sub(1);
        } else if angle == 0 && is_ident(tok, "for") {
            for_idx = Some(idx);
            break;
        }
    }
    if let Some(fi) = for_idx {
        let trait_toks = &head[..fi];
        // Strip generic args `<...>` from TraitPath when invoking the trait macro.
        let mut macro_path_toks = Vec::new();
        let mut d = 0usize;
        for (idx, tok) in trait_toks.iter().enumerate() {
            if is_punct(tok, '<') {
                d += 1;
            } else if is_punct(tok, '>') && !(idx > 0 && is_punct(&trait_toks[idx - 1], '-')) {
                d = d.saturating_sub(1);
            } else if d == 0 {
                macro_path_toks.push(tok.clone());
            }
        }
        let trait_path = tokens_to_string(&macro_path_toks);
        let self_ty = tokens_to_string(&head[fi + 1..]);
        (Some(trait_path), Some(self_ty))
    } else {
        (None, Some(tokens_to_string(head)))
    }
}

/// Stub `#[contractimpl]` that retains contract method identity in Charon and
/// expands `#[contractimpl(contracttrait)]` trait default methods.
#[proc_macro_attribute]
pub fn contractimpl(attr: TokenStream, item: TokenStream) -> TokenStream {
    let is_contracttrait = has_contracttrait_attr(attr);
    let mut tokens: Vec<_> = item.into_iter().collect();
    let mut overridden = Vec::new();
    if let Some(TokenTree::Group(body)) = tokens.last_mut() {
        if body.delimiter() == Delimiter::Brace {
            let (marked, names) = mark_contract_methods(body.clone());
            *body = marked;
            overridden = names;
        }
    }
    let mut out: TokenStream = tokens.iter().cloned().collect();
    if is_contracttrait {
        let (trait_path, self_ty) = parse_impl_header(&tokens);
        if let (Some(tp), Some(st)) = (trait_path, self_ty) {
            let overridden_lits = overridden
                .iter()
                .map(|n| format!("{n:?}"))
                .collect::<Vec<_>>()
                .join(", ");
            let invoke = format!("{tp}!({tp}, {st}, [{overridden_lits}]);");
            match invoke.parse::<TokenStream>() {
                Ok(ts) => out.extend(ts),
                Err(_) => return compile_err("contractimpl(contracttrait): invalid trait invocation"),
            }
        }
    }
    out
}

/// Stub `contractmeta!(key = "...", val = "...")` for Aeneas extraction.
#[proc_macro]
pub fn contractmeta(_input: TokenStream) -> TokenStream {
    TokenStream::new()
}

/// `#[contractclient(name = "FooClient")]` for Aeneas extraction.
///
/// Keeps the trait and generates the SDK's client shape: `FooClient<'a>` with public `env` and
/// `address`, `new(&Env, &Address)`, and for every trait method `m` a method `m` and a `try_m`.
#[proc_macro_attribute]
pub fn contractclient(attr: TokenStream, item: TokenStream) -> TokenStream {
    let Some(client) = client_name(attr) else {
        return item;
    };
    let methods = trait_methods(item.clone(), false);
    let code = render_client(&client, &methods);
    let mut out = item;
    match code.parse::<TokenStream>() {
        Ok(generated) => out.extend(generated),
        Err(_) => return compile_err(&format!("contractclient: cannot generate {client}")),
    }
    out
}

fn render_client(client: &str, methods: &[ClientMethod]) -> String {
    let mut code = format!(
        "pub struct {client}<'a> {{\n\
         pub env: soroban_sdk::Env,\n\
         pub address: soroban_sdk::Address,\n\
         _lifetime: core::marker::PhantomData<&'a ()>,\n\
         }}\n\
         impl<'a> {client}<'a> {{\n\
         pub fn new(env: &soroban_sdk::Env, address: &soroban_sdk::Address) -> Self {{\n\
         Self {{ env: env.clone(), address: address.clone(), _lifetime: core::marker::PhantomData }}\n\
         }}\n"
    );
    for method in methods {
        code.push_str(&client_method(method));
    }
    code.push_str("}\n");
    code
}

struct ClientMethod {
    name: String,
    params: Vec<(String, String)>,
    ret: Option<String>,
    has_default: bool,
    raw_params: Vec<(String, String)>,
}

fn client_name(attr: TokenStream) -> Option<String> {
    let tokens: Vec<_> = attr.into_iter().collect();
    for window in tokens.windows(3) {
        if is_ident(&window[0], "name") && is_punct(&window[1], '=') {
            if let TokenTree::Literal(lit) = &window[2] {
                let text = lit.to_string();
                return text.strip_prefix('"')?.strip_suffix('"').map(str::to_string);
            }
        }
    }
    None
}

/// Splits on top-level commas, treating `<`/`>` as brackets (they are not token groups).
fn split_commas(tokens: &[TokenTree]) -> Vec<Vec<TokenTree>> {
    let mut parts = vec![Vec::new()];
    let mut depth = 0usize;
    for (index, token) in tokens.iter().enumerate() {
        if is_punct(token, '<') {
            depth += 1;
        } else if is_punct(token, '>') && !(index > 0 && is_punct(&tokens[index - 1], '-')) {
            depth = depth.saturating_sub(1);
        } else if is_punct(token, ',') && depth == 0 {
            parts.push(Vec::new());
            continue;
        }
        parts.last_mut().unwrap().push(token.clone());
    }
    parts.retain(|part| !part.is_empty());
    parts
}

fn strip_attributes(tokens: Vec<TokenTree>) -> Vec<TokenTree> {
    let mut out = Vec::new();
    let mut index = 0;
    while index < tokens.len() {
        if is_punct(&tokens[index], '#')
            && matches!(tokens.get(index + 1), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Bracket)
        {
            index += 2;
            continue;
        }
        out.push(tokens[index].clone());
        index += 1;
    }
    out
}

fn parse_param(tokens: &[TokenTree]) -> Option<(String, String)> {
    // `pattern : type`; the first lone `:` (not part of `::`) separates them.
    let colon = (0..tokens.len()).find(|&i| {
        is_punct(&tokens[i], ':')
            && !(i + 1 < tokens.len() && is_punct(&tokens[i + 1], ':'))
            && !(i > 0 && is_punct(&tokens[i - 1], ':'))
    })?;
    let pattern = tokens[..colon]
        .iter()
        .filter(|t| !is_ident(t, "mut"))
        .cloned()
        .collect::<Vec<_>>();
    Some((tokens_to_string(&pattern), tokens_to_string(&tokens[colon + 1..])))
}

fn is_env_type(ty: &str) -> bool {
    let ty = ty.replace(' ', "");
    let ty = ty.trim_start_matches('&');
    ty == "Env" || ty.ends_with("::Env")
}

fn trait_methods(item: TokenStream, _require_default: bool) -> Vec<ClientMethod> {
    let Some(body) = item.into_iter().find_map(|t| match t {
        TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => Some(g.stream()),
        _ => None,
    }) else {
        return Vec::new();
    };
    let tokens = strip_attributes(body.into_iter().collect());
    let mut methods = Vec::new();
    let mut index = 0;
    while index < tokens.len() {
        if !(is_ident(&tokens[index], "fn") && matches!(tokens.get(index + 1), Some(TokenTree::Ident(_)))) {
            index += 1;
            continue;
        }
        let name = tokens[index + 1].to_string();
        let Some(TokenTree::Group(args)) = tokens.get(index + 2) else {
            index += 2;
            continue;
        };
        let arg_tokens: Vec<_> = args.stream().into_iter().collect();
        let raw_params: Vec<_> = split_commas(&arg_tokens)
            .iter()
            .filter_map(|p| parse_param(&strip_attributes(p.clone())))
            .collect();
        let mut params = raw_params.clone();
        if params.first().is_some_and(|(_, ty)| is_env_type(ty)) {
            params.remove(0);
        }
        let mut end = index + 3;
        let mut ret = None;
        if end + 1 < tokens.len() && is_punct(&tokens[end], '-') && is_punct(&tokens[end + 1], '>') {
            let start = end + 2;
            end = start;
            while end < tokens.len()
                && !is_punct(&tokens[end], ';')
                && !is_ident(&tokens[end], "where")
                && !matches!(&tokens[end], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace)
            {
                end += 1;
            }
            ret = Some(tokens_to_string(&tokens[start..end]));
        }
        // Skip optional `where ...` before `;` or `{ ... }`.
        while end < tokens.len()
            && !is_punct(&tokens[end], ';')
            && !matches!(&tokens[end], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace)
        {
            end += 1;
        }
        let has_default = matches!(tokens.get(end), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace);
        methods.push(ClientMethod {
            name,
            params,
            ret,
            has_default,
            raw_params,
        });
        index = end;
    }
    methods
}

/// `Result<T, E>` (possibly path-qualified) -> `(T, E)`.
fn split_result(ty: &str) -> Option<(String, String)> {
    let tokens: Vec<_> = ty.parse::<TokenStream>().ok()?.into_iter().collect();
    let pos = tokens.iter().position(|t| is_ident(t, "Result"))?;
    let path_prefix = tokens[..pos]
        .iter()
        .all(|t| matches!(t, TokenTree::Ident(_)) || is_punct(t, ':'));
    if !path_prefix || !is_punct(tokens.get(pos + 1)?, '<') || !is_punct(tokens.last()?, '>') {
        return None;
    }
    match split_commas(&tokens[pos + 2..tokens.len() - 1]).as_slice() {
        [ok, err] => Some((tokens_to_string(ok), tokens_to_string(err))),
        _ => None,
    }
}

fn client_method(method: &ClientMethod) -> String {
    let name = &method.name;
    let params = method
        .params
        .iter()
        .map(|(pattern, ty)| {
            if ty.trim_start().starts_with('&') {
                format!("{pattern}: {ty}")
            } else {
                format!("{pattern}: &{ty}")
            }
        })
        .collect::<Vec<_>>()
        .join(", ");
    let args = if method.params.is_empty() {
        "soroban_sdk::Vec::<soroban_sdk::Val>::new(&self.env)".to_string()
    } else {
        let names = method
            .params
            .iter()
            .map(|(p, _)| p.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "<_ as soroban_sdk::IntoVal<soroban_sdk::Env, soroban_sdk::Vec<soroban_sdk::Val>>>::into_val(&({names},), &self.env)"
        )
    };
    let declared = method.ret.clone().unwrap_or_else(|| "()".to_string());
    let (ok, err) = split_result(&declared).unwrap_or((declared, "soroban_sdk::Error".to_string()));
    let symbol = format!("soroban_sdk::Symbol::new(&self.env, \"{name}\")");
    format!(
        "pub fn {name}(&self, {params}) -> {ok} {{\n\
         self.env.invoke_contract::<{ok}>(&self.address, &{symbol}, {args})\n\
         }}\n\
         pub fn try_{name}(&self, {params}) -> core::result::Result<core::result::Result<{ok}, soroban_sdk::ConversionError>, core::result::Result<{err}, soroban_sdk::InvokeError>> {{\n\
         self.env.try_invoke_contract::<{ok}, {err}>(&self.address, &{symbol}, {args})\n\
         }}\n"
    )
}

fn to_snake_case(s: &str) -> String {
    let mut out = String::new();
    for (i, ch) in s.chars().enumerate() {
        if ch.is_uppercase() {
            if i > 0 {
                out.push('_');
            }
            for lc in ch.to_lowercase() {
                out.push(lc);
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn trait_ident_name(tokens: &[TokenTree]) -> Option<String> {
    let idx = tokens.iter().position(|t| is_ident(t, "trait"))?;
    match tokens.get(idx + 1) {
        Some(TokenTree::Ident(id)) => Some(id.to_string()),
        _ => None,
    }
}

fn qualify_sdk_type(ty: &str) -> String {
    const SDK_TYPES: &[&str] = &[
        "Env",
        "Address",
        "MuxedAddress",
        "String",
        "Symbol",
        "Bytes",
        "BytesN",
        "Vec",
        "Map",
        "I256",
        "U256",
        "Val",
        "Error",
        "Duration",
        "Timepoint",
    ];
    let Ok(ts) = ty.parse::<TokenStream>() else {
        return ty.to_string();
    };
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let mut out = Vec::with_capacity(toks.len() * 2);
    for (i, tt) in toks.iter().enumerate() {
        if let TokenTree::Ident(id) = tt {
            let name = id.to_string();
            let prev_colon = i > 0 && is_punct(&toks[i - 1], ':');
            if !prev_colon && SDK_TYPES.contains(&name.as_str()) {
                out.push(format!("soroban_sdk::{name}"));
                continue;
            }
        }
        out.push(tt.to_string());
    }
    out.join(" ")
}

/// `#[contracttrait]` for OpenZeppelin / Soroban trait default method expansion.
///
/// Generates `macro_rules! __contractimpl_for_<snake>` and `pub use __contractimpl_for_<snake> as <Trait>;`
/// matching `soroban-sdk`'s `#[contracttrait]` macro machinery so
/// `#[contractimpl(contracttrait)] impl Trait for Contract {}` exposes every non-overridden
/// default method as a `srbl:soroban-entrypoint`.
#[proc_macro_attribute]
pub fn contracttrait(_attr: TokenStream, item: TokenStream) -> TokenStream {
    let tokens: Vec<TokenTree> = item.clone().into_iter().collect();
    let Some(trait_name) = trait_ident_name(&tokens) else {
        return item;
    };
    let macro_ident = format!("__contractimpl_for_{}", to_snake_case(&trait_name));
    let methods = trait_methods(item.clone(), true);
    let mut sig_lits = Vec::new();
    for m in methods {
        if !m.has_default {
            continue;
        }
        let params_str = m
            .raw_params
            .iter()
            .map(|(p, t)| format!("{p}: {}", qualify_sdk_type(t)))
            .collect::<Vec<_>>()
            .join(", ");
        let ret_str = m
            .ret
            .as_ref()
            .map(|r| format!(" -> {}", qualify_sdk_type(r)))
            .unwrap_or_default();
        let sig = format!("fn {}({params_str}){ret_str}", m.name);
        sig_lits.push(format!("{sig:?}"));
    }
    let fns_list = sig_lits.join(", ");
    let macro_code = format!(
        "#[doc(hidden)]\n\
         #[allow(unused_macros)]\n\
         #[macro_export]\n\
         macro_rules! {macro_ident} {{\n\
             ($trait_ident:path, $impl_ident:ty, $impl_fns:tt $(,)?) => {{\n\
                 soroban_sdk::contractimpl_trait_default_fns_not_overridden!(\n\
                     trait_ident = $trait_ident,\n\
                     trait_default_fns = [{fns_list}],\n\
                     impl_ident = $impl_ident,\n\
                     impl_fns = $impl_fns\n\
                 );\n\
             }}\n\
         }}\n\
         pub use {macro_ident} as {trait_name};\n"
    );
    let mut out = item;
    match macro_code.parse::<TokenStream>() {
        Ok(ts) => out.extend(ts),
        Err(_) => return compile_err("contracttrait: failed to emit trait macro"),
    }
    out
}

fn parse_string_list_group(group: &Group) -> Vec<String> {
    let mut out = Vec::new();
    for tt in group.stream() {
        if let TokenTree::Literal(lit) = tt {
            let s = lit.to_string();
            if let Some(inner) = s.strip_prefix('"').and_then(|x| x.strip_suffix('"')) {
                out.push(unescape_rust_str(inner));
            }
        }
    }
    out
}

fn unescape_rust_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// Internal expansion helper invoked by `#[contracttrait]` macros.
#[proc_macro]
pub fn contractimpl_trait_default_fns_not_overridden(input: TokenStream) -> TokenStream {
    let tokens: Vec<TokenTree> = input.into_iter().collect();
    let mut trait_ident: Option<String> = None;
    let mut impl_ident: Option<String> = None;
    let mut trait_default_fns: Vec<String> = Vec::new();
    let mut impl_fns: Vec<String> = Vec::new();

    let mut i = 0;
    while i < tokens.len() {
        let Some(TokenTree::Ident(key)) = tokens.get(i) else {
            i += 1;
            continue;
        };
        if !tokens.get(i + 1).is_some_and(|t| is_punct(t, '=')) {
            i += 1;
            continue;
        }
        let key_name = key.to_string();
        let val_start = i + 2;
        let mut val_end = val_start;
        while val_end < tokens.len() && !is_punct(&tokens[val_end], ',') {
            val_end += 1;
        }
        match key_name.as_str() {
            "trait_ident" => trait_ident = Some(tokens_to_string(&tokens[val_start..val_end])),
            "impl_ident" => impl_ident = Some(tokens_to_string(&tokens[val_start..val_end])),
            "trait_default_fns" => {
                if let Some(TokenTree::Group(g)) = tokens.get(val_start) {
                    trait_default_fns = parse_string_list_group(g);
                }
            }
            "impl_fns" => {
                if let Some(TokenTree::Group(g)) = tokens.get(val_start) {
                    impl_fns = parse_string_list_group(g);
                }
            }
            _ => {}
        }
        i = val_end + 1;
    }

    let (Some(trait_ident), Some(impl_ident)) = (trait_ident, impl_ident) else {
        return compile_err("contractimpl_trait_default_fns_not_overridden: missing trait_ident or impl_ident");
    };

    let mut methods_code = String::new();
    for sig in trait_default_fns {
        let Ok(ts) = sig.parse::<TokenStream>() else {
            continue;
        };
        let toks: Vec<TokenTree> = ts.into_iter().collect();
        if toks.len() < 3 || !is_ident(&toks[0], "fn") {
            continue;
        }
        let fn_name = toks[1].to_string();
        if impl_fns.iter().any(|overridden| overridden == &fn_name) {
            continue;
        }
        let Some(TokenTree::Group(args)) = toks.get(2) else {
            continue;
        };
        let arg_tokens: Vec<TokenTree> = args.stream().into_iter().collect();
        let params: Vec<(String, String)> = split_commas(&arg_tokens)
            .iter()
            .filter_map(|p| parse_param(p))
            .collect();
        let call_args = params
            .iter()
            .map(|(p, _)| p.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let param_list = tokens_to_string(&arg_tokens);
        let ret = if toks.len() > 3 {
            tokens_to_string(&toks[3..])
        } else {
            String::new()
        };
        methods_code.push_str(&format!(
            "#[doc = \"srbl:soroban-entrypoint\"]\n\
             pub fn {fn_name}({param_list}) {ret} {{\n\
                 <{impl_ident} as {trait_ident}>::{fn_name}({call_args})\n\
             }}\n"
        ));
    }
    if methods_code.is_empty() {
        return TokenStream::new();
    }
    let code = format!("impl {impl_ident} {{\n{methods_code}}}\n");
    code.parse::<TokenStream>()
        .unwrap_or_else(|_| compile_err("contractimpl_trait_default_fns_not_overridden: invalid generated impl"))
}

fn is_event_field_attr(group: &Group) -> bool {
    if group.delimiter() != Delimiter::Bracket {
        return false;
    }
    let mut iter = group.stream().into_iter();
    match (iter.next(), iter.next()) {
        (Some(TokenTree::Ident(id)), None) => {
            let s = id.to_string();
            s == "topic" || s == "data"
        }
        _ => false,
    }
}

fn strip_event_attrs_recursive(stream: TokenStream) -> TokenStream {
    let tokens: Vec<TokenTree> = stream.into_iter().collect();
    let mut out: Vec<TokenTree> = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        if i + 1 < tokens.len() {
            if let (TokenTree::Punct(p), TokenTree::Group(g)) = (&tokens[i], &tokens[i + 1]) {
                if p.as_char() == '#' && is_event_field_attr(g) {
                    i += 2;
                    continue;
                }
            }
        }
        match &tokens[i] {
            TokenTree::Group(g) => {
                let mut cleaned = Group::new(g.delimiter(), strip_event_attrs_recursive(g.stream()));
                cleaned.set_span(g.span());
                out.push(TokenTree::Group(cleaned));
            }
            other => out.push(other.clone()),
        }
        i += 1;
    }
    out.into_iter().collect()
}

fn extract_generic_arg_names(generic_tokens: &[TokenTree]) -> String {
    // Strip outer `<` `>` and split by top-level commas.
    let inner = if generic_tokens.len() >= 2
        && is_punct(&generic_tokens[0], '<')
        && is_punct(generic_tokens.last().unwrap(), '>')
    {
        &generic_tokens[1..generic_tokens.len() - 1]
    } else {
        generic_tokens
    };
    let mut names = Vec::new();
    for part in split_commas(inner) {
        if part.is_empty() {
            continue;
        }
        // `const N: usize` -> `N`
        if is_ident(&part[0], "const") {
            if let Some(TokenTree::Ident(id)) = part.get(1) {
                names.push(id.to_string());
            }
            continue;
        }
        // `'a` or `'a: 'b` -> `'a`
        if is_punct(&part[0], '\'') {
            if let Some(TokenTree::Ident(id)) = part.get(1) {
                names.push(format!("'{id}"));
            }
            continue;
        }
        // `T` or `T: Bound` -> `T`
        if let TokenTree::Ident(id) = &part[0] {
            names.push(id.to_string());
        }
    }
    if names.is_empty() {
        String::new()
    } else {
        format!("<{}>", names.join(", "))
    }
}

/// Stub `#[contractevent]` for Aeneas extraction: strips `#[topic]` / `#[data]` markers
/// and provides a no-op `.publish(&env)` method on structs, enums, and generic events.
#[proc_macro_attribute]
pub fn contractevent(_attr: TokenStream, item: TokenStream) -> TokenStream {
    let cleaned_stream = strip_event_attrs_recursive(item);
    let tokens: Vec<TokenTree> = cleaned_stream.clone().into_iter().collect();

    let mut item_name: Option<Ident> = None;
    let mut generics_decl = String::new();
    let mut generics_args = String::new();
    let mut where_clause = String::new();

    if let Some(kw_idx) = tokens
        .iter()
        .position(|t| is_ident(t, "struct") || is_ident(t, "enum"))
    {
        if let Some(TokenTree::Ident(id)) = tokens.get(kw_idx + 1) {
            item_name = Some(id.clone());
            let mut idx = kw_idx + 2;
            if tokens.get(idx).is_some_and(|t| is_punct(t, '<')) {
                let start = idx;
                let mut depth = 0usize;
                while idx < tokens.len() {
                    if is_punct(&tokens[idx], '<') {
                        depth += 1;
                    } else if is_punct(&tokens[idx], '>')
                        && !(idx > 0 && is_punct(&tokens[idx - 1], '-'))
                    {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            idx += 1;
                            break;
                        }
                    }
                    idx += 1;
                }
                let gen_slice = &tokens[start..idx];
                generics_decl = tokens_to_string(gen_slice);
                generics_args = extract_generic_arg_names(gen_slice);
            }
            if tokens.get(idx).is_some_and(|t| is_ident(t, "where")) {
                let start = idx;
                while idx < tokens.len()
                    && !is_punct(&tokens[idx], ';')
                    && !matches!(&tokens[idx], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace || g.delimiter() == Delimiter::Parenthesis)
                {
                    idx += 1;
                }
                where_clause = tokens_to_string(&tokens[start..idx]);
            }
        }
    }

    let mut out = cleaned_stream;
    if let Some(name) = item_name {
        let impl_code = format!(
            "impl{generics_decl} {name}{generics_args} {where_clause} {{\n\
             pub fn publish<E>(&self, _env: &E) {{}}\n\
             }}\n"
        );
        if let Ok(ts) = impl_code.parse::<TokenStream>() {
            out.extend(ts);
        }
    }
    out
}

// ---------------------------------------------------------------------------
// `contractimport!` — pure-Rust Wasm custom section (`contractspecv0`) XDR decoder
// ---------------------------------------------------------------------------

struct XdrReader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> XdrReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.data.len().saturating_sub(self.pos)
    }

    fn read_u32(&mut self) -> Result<u32, &'static str> {
        if self.remaining() < 4 {
            return Err("unexpected EOF reading u32");
        }
        let bytes: [u8; 4] = self.data[self.pos..self.pos + 4].try_into().unwrap();
        self.pos += 4;
        Ok(u32::from_be_bytes(bytes))
    }

    fn read_string(&mut self) -> Result<String, &'static str> {
        let len = self.read_u32()? as usize;
        if self.remaining() < len {
            return Err("unexpected EOF reading string");
        }
        let s = std::str::from_utf8(&self.data[self.pos..self.pos + len])
            .map_err(|_| "invalid UTF-8 in contract spec")?
            .to_string();
        self.pos += len;
        let pad = (4 - (len % 4)) % 4;
        if self.remaining() < pad {
            return Err("unexpected EOF reading XDR padding");
        }
        self.pos += pad;
        Ok(s)
    }

    fn read_vec<T>(&mut self, mut f: impl FnMut(&mut Self) -> Result<T, &'static str>) -> Result<Vec<T>, &'static str> {
        let count = self.read_u32()? as usize;
        if count > 4096 {
            return Err("spec vector exceeds limit");
        }
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            out.push(f(self)?);
        }
        Ok(out)
    }
}

#[derive(Clone)]
enum SpecType {
    Val,
    Bool,
    Void,
    Error,
    U32,
    I32,
    U64,
    I64,
    Timepoint,
    Duration,
    U128,
    I128,
    U256,
    I256,
    Bytes,
    String,
    Symbol,
    Address,
    MuxedAddress,
    Option(Box<SpecType>),
    Result(Box<SpecType>, Box<SpecType>),
    Vec(Box<SpecType>),
    Map(Box<SpecType>, Box<SpecType>),
    Tuple(Vec<SpecType>),
    BytesN(u32),
    Udt(String),
}

impl SpecType {
    fn to_rust(&self) -> String {
        match self {
            SpecType::Val => "soroban_sdk::Val".to_string(),
            SpecType::Bool => "bool".to_string(),
            SpecType::Void => "()".to_string(),
            SpecType::Error => "soroban_sdk::Error".to_string(),
            SpecType::U32 => "u32".to_string(),
            SpecType::I32 => "i32".to_string(),
            SpecType::U64 => "u64".to_string(),
            SpecType::I64 => "i64".to_string(),
            SpecType::Timepoint => "soroban_sdk::Timepoint".to_string(),
            SpecType::Duration => "soroban_sdk::Duration".to_string(),
            SpecType::U128 => "u128".to_string(),
            SpecType::I128 => "i128".to_string(),
            SpecType::U256 => "soroban_sdk::U256".to_string(),
            SpecType::I256 => "soroban_sdk::I256".to_string(),
            SpecType::Bytes => "soroban_sdk::Bytes".to_string(),
            SpecType::String => "soroban_sdk::String".to_string(),
            SpecType::Symbol => "soroban_sdk::Symbol".to_string(),
            SpecType::Address => "soroban_sdk::Address".to_string(),
            SpecType::MuxedAddress => "soroban_sdk::MuxedAddress".to_string(),
            SpecType::Option(inner) => format!("core::option::Option<{}>", inner.to_rust()),
            SpecType::Result(ok, err) => format!("core::result::Result<{}, {}>", ok.to_rust(), err.to_rust()),
            SpecType::Vec(elem) => format!("soroban_sdk::Vec<{}>", elem.to_rust()),
            SpecType::Map(k, v) => format!("soroban_sdk::Map<{}, {}>", k.to_rust(), v.to_rust()),
            SpecType::Tuple(elems) => {
                if elems.is_empty() {
                    "()".to_string()
                } else {
                    let inner = elems.iter().map(SpecType::to_rust).collect::<Vec<_>>().join(", ");
                    if elems.len() == 1 {
                        format!("({inner},)")
                    } else {
                        format!("({inner})")
                    }
                }
            }
            SpecType::BytesN(n) => format!("soroban_sdk::BytesN<{n}>"),
            SpecType::Udt(name) => name.clone(),
        }
    }
}

fn read_spec_type(r: &mut XdrReader) -> Result<SpecType, &'static str> {
    match r.read_u32()? {
        0 => Ok(SpecType::Val),
        1 => Ok(SpecType::Bool),
        2 => Ok(SpecType::Void),
        3 => Ok(SpecType::Error),
        4 => Ok(SpecType::U32),
        5 => Ok(SpecType::I32),
        6 => Ok(SpecType::U64),
        7 => Ok(SpecType::I64),
        8 => Ok(SpecType::Timepoint),
        9 => Ok(SpecType::Duration),
        10 => Ok(SpecType::U128),
        11 => Ok(SpecType::I128),
        12 => Ok(SpecType::U256),
        13 => Ok(SpecType::I256),
        14 => Ok(SpecType::Bytes),
        16 => Ok(SpecType::String),
        17 => Ok(SpecType::Symbol),
        19 => Ok(SpecType::Address),
        20 => Ok(SpecType::MuxedAddress),
        1000 => Ok(SpecType::Option(Box::new(read_spec_type(r)?))),
        1001 => Ok(SpecType::Result(
            Box::new(read_spec_type(r)?),
            Box::new(read_spec_type(r)?),
        )),
        1002 => Ok(SpecType::Vec(Box::new(read_spec_type(r)?))),
        1004 => Ok(SpecType::Map(
            Box::new(read_spec_type(r)?),
            Box::new(read_spec_type(r)?),
        )),
        1005 => Ok(SpecType::Tuple(r.read_vec(read_spec_type)?)),
        1006 => Ok(SpecType::BytesN(r.read_u32()?)),
        2000 => Ok(SpecType::Udt(r.read_string()?)),
        _ => Err("unsupported ScSpecType"),
    }
}

enum SpecEntry {
    Function {
        name: String,
        inputs: Vec<(String, SpecType)>,
        outputs: Vec<SpecType>,
    },
    UdtStruct {
        lib: String,
        name: String,
        fields: Vec<(String, SpecType)>,
    },
    UdtUnion {
        lib: String,
        name: String,
        cases: Vec<(String, Vec<SpecType>)>,
    },
    UdtEnum {
        lib: String,
        name: String,
        cases: Vec<(String, u32)>,
    },
    UdtErrorEnum {
        lib: String,
        name: String,
        cases: Vec<(String, u32)>,
    },
    Event,
}

fn read_leb128_u32(bytes: &[u8], pos: &mut usize) -> Result<u32, &'static str> {
    let mut result = 0u32;
    let mut shift = 0u32;
    loop {
        if *pos >= bytes.len() || shift >= 35 {
            return Err("invalid LEB128 in wasm");
        }
        let byte = bytes[*pos];
        *pos += 1;
        result |= ((byte & 0x7f) as u32) << shift;
        if (byte & 0x80) == 0 {
            return Ok(result);
        }
        shift += 7;
    }
}

fn extract_contractspecv0(wasm: &[u8]) -> Result<Vec<u8>, &'static str> {
    if wasm.len() < 8 || &wasm[0..4] != b"\0asm" {
        return Err("invalid wasm header");
    }
    let mut pos = 8usize;
    let mut spec = Vec::new();
    while pos < wasm.len() {
        let section_id = wasm[pos];
        pos += 1;
        let payload_len = read_leb128_u32(wasm, &mut pos)? as usize;
        if pos + payload_len > wasm.len() {
            return Err("truncated wasm section");
        }
        let payload = &wasm[pos..pos + payload_len];
        pos += payload_len;
        if section_id == 0 {
            let mut s_pos = 0usize;
            let name_len = read_leb128_u32(payload, &mut s_pos)? as usize;
            if s_pos + name_len <= payload.len() && &payload[s_pos..s_pos + name_len] == b"contractspecv0" {
                spec.extend_from_slice(&payload[s_pos + name_len..]);
            }
        }
    }
    if spec.is_empty() {
        return Err("wasm has no contractspecv0 custom section");
    }
    Ok(spec)
}

fn decode_spec_entries(spec: &[u8]) -> Result<Vec<SpecEntry>, &'static str> {
    let mut r = XdrReader::new(spec);
    let mut entries = Vec::new();
    while r.remaining() > 0 {
        let kind = r.read_u32()?;
        match kind {
            0 => {
                let _doc = r.read_string()?;
                let name = r.read_string()?;
                let inputs = r.read_vec(|r| {
                    let _doc = r.read_string()?;
                    let in_name = r.read_string()?;
                    let ty = read_spec_type(r)?;
                    Ok((in_name, ty))
                })?;
                let outputs = r.read_vec(read_spec_type)?;
                entries.push(SpecEntry::Function { name, inputs, outputs });
            }
            1 => {
                let _doc = r.read_string()?;
                let lib = r.read_string()?;
                let name = r.read_string()?;
                let fields = r.read_vec(|r| {
                    let _doc = r.read_string()?;
                    let fname = r.read_string()?;
                    let ty = read_spec_type(r)?;
                    Ok((fname, ty))
                })?;
                entries.push(SpecEntry::UdtStruct { lib, name, fields });
            }
            2 => {
                let _doc = r.read_string()?;
                let lib = r.read_string()?;
                let name = r.read_string()?;
                let cases = r.read_vec(|r| {
                    let ckind = r.read_u32()?;
                    let _doc = r.read_string()?;
                    let cname = r.read_string()?;
                    match ckind {
                        0 => Ok((cname, Vec::new())),
                        1 => Ok((cname, r.read_vec(read_spec_type)?)),
                        _ => Err("unsupported UdtUnionCaseV0"),
                    }
                })?;
                entries.push(SpecEntry::UdtUnion { lib, name, cases });
            }
            3 => {
                let _doc = r.read_string()?;
                let lib = r.read_string()?;
                let name = r.read_string()?;
                let cases = r.read_vec(|r| {
                    let _doc = r.read_string()?;
                    let cname = r.read_string()?;
                    let val = r.read_u32()?;
                    Ok((cname, val))
                })?;
                entries.push(SpecEntry::UdtEnum { lib, name, cases });
            }
            4 => {
                let _doc = r.read_string()?;
                let lib = r.read_string()?;
                let name = r.read_string()?;
                let cases = r.read_vec(|r| {
                    let _doc = r.read_string()?;
                    let cname = r.read_string()?;
                    let val = r.read_u32()?;
                    Ok((cname, val))
                })?;
                entries.push(SpecEntry::UdtErrorEnum { lib, name, cases });
            }
            5 => {
                let _doc = r.read_string()?;
                let _lib = r.read_string()?;
                let _name = r.read_string()?;
                let _prefix_topics = r.read_vec(|r| r.read_string())?;
                let _params = r.read_vec(|r| {
                    let _doc = r.read_string()?;
                    let _pname = r.read_string()?;
                    let _ty = read_spec_type(r)?;
                    let _loc = r.read_u32()?;
                    Ok(())
                })?;
                let _data_format = r.read_u32()?;
                entries.push(SpecEntry::Event);
            }
            _ => return Err("unsupported ScSpecEntryKind"),
        }
    }
    Ok(entries)
}

fn sanitize_ident(name: &str) -> String {
    match name {
        "self" | "Self" | "super" | "crate" => format!("_{name}"),
        "type" | "match" | "in" | "ref" | "loop" | "move" | "mod" | "fn" | "let" | "mut"
        | "const" | "static" | "struct" | "enum" | "trait" | "impl" | "for" | "if" | "else"
        | "while" | "return" | "break" | "continue" | "pub" | "use" | "as" | "where"
        | "unsafe" | "async" | "await" | "dyn" => {
            format!("r#{name}")
        }
        _ => name.to_string(),
    }
}

fn parse_contractimport_file(input: TokenStream) -> Option<String> {
    let tokens: Vec<TokenTree> = input.into_iter().collect();
    for window in tokens.windows(3) {
        if is_ident(&window[0], "file") && is_punct(&window[1], '=') {
            if let TokenTree::Literal(lit) = &window[2] {
                let text = lit.to_string();
                return text
                    .strip_prefix('"')
                    .and_then(|s| s.strip_suffix('"'))
                    .map(unescape_rust_str);
            }
        }
    }
    None
}

fn resolve_manifest_relative(rel: &str) -> PathBuf {
    let path = Path::new(rel);
    if path.is_absolute() {
        path.to_path_buf()
    } else if let Ok(manifest_dir) = std::env::var("CARGO_MANIFEST_DIR") {
        PathBuf::from(manifest_dir).join(path)
    } else {
        path.to_path_buf()
    }
}

/// Pure-Rust `contractimport!(file = "...")` macro for Aeneas extraction.
///
/// Decodes the Wasm `contractspecv0` XDR section and generates `pub struct Client<'a>`,
/// `impl<'a> Client<'a>`, and imported `#[contracttype]` / `#[contracterror]` items
/// backed by `soroban_sdk::Env::invoke_contract` / `try_invoke_contract`.
#[proc_macro]
pub fn contractimport(input: TokenStream) -> TokenStream {
    let Some(file) = parse_contractimport_file(input) else {
        return compile_err("contractimport!: expected `file = \"...\"`");
    };
    let abs = resolve_manifest_relative(&file);
    let wasm = match std::fs::read(&abs) {
        Ok(bytes) => bytes,
        Err(err) => return compile_err(&format!("contractimport!: failed to read {}: {err}", abs.display())),
    };
    let spec_bytes = match extract_contractspecv0(&wasm) {
        Ok(bytes) => bytes,
        Err(err) => return compile_err(&format!("contractimport!: {err}")),
    };
    let entries = match decode_spec_entries(&spec_bytes) {
        Ok(entries) => entries,
        Err(err) => return compile_err(&format!("contractimport!: {err}")),
    };

    let mut code = String::new();
    let mut methods = Vec::new();

    for entry in entries {
        match entry {
            SpecEntry::Function {
                name,
                inputs,
                outputs,
            } => {
                if name == "__constructor" {
                    continue;
                }
                let params = inputs
                    .into_iter()
                    .map(|(n, ty)| (sanitize_ident(&n), ty.to_rust()))
                    .collect();
                let ret = outputs.first().map(SpecType::to_rust);
                methods.push(ClientMethod {
                    name,
                    params,
                    ret,
                    has_default: false,
                    raw_params: Vec::new(),
                });
            }
            SpecEntry::UdtStruct { lib, name, fields } => {
                if !lib.is_empty() {
                    let mod_path = lib.replace('-', "_");
                    code.push_str(&format!("pub type {name} = ::{mod_path}::{name};\n"));
                } else if fields.iter().all(|(n, _)| n.parse::<usize>().is_ok()) {
                    let fs = fields
                        .iter()
                        .map(|(_, ty)| format!("pub {}", ty.to_rust()))
                        .collect::<Vec<_>>()
                        .join(", ");
                    code.push_str(&format!(
                        "#[soroban_sdk::contracttype]\n#[derive(Clone, Debug, Eq, PartialEq)]\npub struct {name}({fs});\n"
                    ));
                } else {
                    let fs = fields
                        .iter()
                        .map(|(n, ty)| format!("pub {}: {}", sanitize_ident(n), ty.to_rust()))
                        .collect::<Vec<_>>()
                        .join(", ");
                    code.push_str(&format!(
                        "#[soroban_sdk::contracttype]\n#[derive(Clone, Debug, Eq, PartialEq)]\npub struct {name} {{ {fs} }}\n"
                    ));
                }
            }
            SpecEntry::UdtUnion { lib, name, cases } => {
                if !lib.is_empty() {
                    let mod_path = lib.replace('-', "_");
                    code.push_str(&format!("pub type {name} = ::{mod_path}::{name};\n"));
                } else {
                    let cs = cases
                        .iter()
                        .map(|(cname, tys)| {
                            if tys.is_empty() {
                                cname.clone()
                            } else {
                                let ts = tys.iter().map(SpecType::to_rust).collect::<Vec<_>>().join(", ");
                                format!("{cname}({ts})")
                            }
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    code.push_str(&format!(
                        "#[soroban_sdk::contracttype]\n#[derive(Clone, Debug, Eq, PartialEq)]\npub enum {name} {{ {cs} }}\n"
                    ));
                }
            }
            SpecEntry::UdtEnum { lib, name, cases } => {
                if !lib.is_empty() {
                    let mod_path = lib.replace('-', "_");
                    code.push_str(&format!("pub type {name} = ::{mod_path}::{name};\n"));
                } else {
                    let cs = cases
                        .iter()
                        .map(|(cname, val)| format!("{cname} = {val}"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    code.push_str(&format!(
                        "#[soroban_sdk::contracttype]\n#[derive(Copy, Clone, Debug, Eq, PartialEq)]\n#[repr(u32)]\npub enum {name} {{ {cs} }}\n"
                    ));
                }
            }
            SpecEntry::UdtErrorEnum { lib, name, cases } => {
                if !lib.is_empty() {
                    let mod_path = lib.replace('-', "_");
                    code.push_str(&format!("pub type {name} = ::{mod_path}::{name};\n"));
                } else {
                    let cs = cases
                        .iter()
                        .map(|(cname, val)| format!("{cname} = {val}"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    code.push_str(&format!(
                        "#[soroban_sdk::contracterror]\n#[derive(Copy, Clone, Debug, Eq, PartialEq)]\n#[repr(u32)]\npub enum {name} {{ {cs} }}\n"
                    ));
                }
            }
            SpecEntry::Event => {}
        }
    }

    code.push_str(&render_client("Client", &methods));
    code.parse::<TokenStream>()
        .unwrap_or_else(|_| compile_err("contractimport!: failed to parse generated client"))
}
