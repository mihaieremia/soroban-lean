extern crate proc_macro;
use proc_macro::{Delimiter, Group, Ident, Punct, Spacing, Span, TokenStream, TokenTree};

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

fn mark_contract_methods(body: Group) -> Group {
    let tokens: Vec<_> = body.stream().into_iter().collect();
    let mut starts = Vec::new();
    for (index, pair) in tokens.windows(2).enumerate() {
        // A function pointer type is followed by a parenthesis, not a name.
        if !is_ident(&pair[0], "fn") || !matches!(pair[1], TokenTree::Ident(_)) {
            continue;
        }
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
    group
}

/// Stub `#[contractimpl]` that retains the contract method identity in Charon.
#[proc_macro_attribute]
pub fn contractimpl(_attr: TokenStream, item: TokenStream) -> TokenStream {
    let mut tokens: Vec<_> = item.into_iter().collect();
    if let Some(TokenTree::Group(body)) = tokens.last_mut() {
        if body.delimiter() == Delimiter::Brace {
            *body = mark_contract_methods(body.clone());
        }
    }
    tokens.into_iter().collect()
}

/// Stub `#[contractmeta]` for Aeneas extraction.
#[proc_macro_attribute]
pub fn contractmeta(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}

/// `#[contractclient(name = "FooClient")]` for Aeneas extraction.
///
/// Keeps the trait and generates the SDK's client shape: `FooClient<'a>` with public `env` and
/// `address`, `new(&Env, &Address)`, and for every trait method `m` a method `m` and a `try_m`.
/// A leading `Env` / `&Env` parameter is dropped and the remaining parameters are taken by
/// reference. A method declared `-> Result<T, E>` returns `T` (the SDK panics on `Err`), and
/// `try_m` returns `Result<Result<T, ConversionError>, Result<E, InvokeError>>` (`E` is
/// `soroban_sdk::Error` for methods that do not return a `Result`).
///
/// Bodies call `Env::invoke_contract` / `Env::try_invoke_contract` with the arguments packed
/// by the shim's tuple `IntoVal<Env, Vec<Val>>`, so Charon sees the same opaque host calls
/// as hand-written cross-contract code, not a panicking stub. Generated paths use
/// `soroban_sdk::`, the name under which crates depend on the shim. Without a `name`, the item
/// is returned unchanged.
#[proc_macro_attribute]
pub fn contractclient(attr: TokenStream, item: TokenStream) -> TokenStream {
    let Some(client) = client_name(attr) else {
        return item;
    };
    let methods = trait_methods(item.clone());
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
        code.push_str(&client_method(&method));
    }
    code.push_str("}\n");
    let mut out = item;
    match code.parse::<TokenStream>() {
        Ok(generated) => out.extend(generated),
        Err(_) => {
            return format!("compile_error!(\"contractclient: cannot generate {client}\");")
                .parse()
                .unwrap()
        }
    }
    out
}

struct ClientMethod {
    name: String,
    params: Vec<(String, String)>,
    ret: Option<String>,
}

fn client_name(attr: TokenStream) -> Option<String> {
    let tokens: Vec<_> = attr.into_iter().collect();
    for window in tokens.windows(3) {
        if is_ident(&window[0], "name") && matches!(&window[1], TokenTree::Punct(p) if p.as_char() == '=') {
            if let TokenTree::Literal(lit) = &window[2] {
                let text = lit.to_string();
                return text.strip_prefix('"')?.strip_suffix('"').map(str::to_string);
            }
        }
    }
    None
}

fn is_punct(token: &TokenTree, ch: char) -> bool {
    matches!(token, TokenTree::Punct(p) if p.as_char() == ch)
}

fn tokens_to_string(tokens: &[TokenTree]) -> String {
    tokens.iter().cloned().collect::<TokenStream>().to_string()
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

fn trait_methods(item: TokenStream) -> Vec<ClientMethod> {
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
        let mut params: Vec<_> = split_commas(&arg_tokens)
            .iter()
            .filter_map(|p| parse_param(&strip_attributes(p.clone())))
            .collect();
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
        methods.push(ClientMethod { name, params, ret });
        index = end;
    }
    methods
}

/// `Result<T, E>` (possibly path-qualified) → `(T, E)`.
fn split_result(ty: &str) -> Option<(String, String)> {
    let tokens: Vec<_> = ty.parse::<TokenStream>().ok()?.into_iter().collect();
    let pos = tokens.iter().position(|t| is_ident(t, "Result"))?;
    let path_prefix = tokens[..pos].iter().all(|t| matches!(t, TokenTree::Ident(_)) || is_punct(t, ':'));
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
        let names = method.params.iter().map(|(p, _)| p.as_str()).collect::<Vec<_>>().join(", ");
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

/// Stub `#[contracttrait]` for OpenZeppelin / Soroban trait extraction.
#[proc_macro_attribute]
pub fn contracttrait(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}

fn is_topic_attr(group: &Group) -> bool {
    if group.delimiter() != Delimiter::Bracket {
        return false;
    }
    let mut iter = group.stream().into_iter();
    match (iter.next(), iter.next()) {
        (Some(TokenTree::Ident(id)), None) => id.to_string() == "topic",
        _ => false,
    }
}

fn strip_topic_attrs(stream: TokenStream) -> TokenStream {
    let tokens: Vec<TokenTree> = stream.into_iter().collect();
    let mut out: Vec<TokenTree> = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        if i + 1 < tokens.len() {
            if let (TokenTree::Punct(p), TokenTree::Group(g)) = (&tokens[i], &tokens[i + 1]) {
                if p.as_char() == '#' && is_topic_attr(g) {
                    i += 2;
                    continue;
                }
            }
        }
        out.push(tokens[i].clone());
        i += 1;
    }
    out.into_iter().collect()
}

/// Stub `#[contractevent]` for Aeneas extraction: strips `#[topic]` field markers
/// and provides a no-op `.publish(&env)` method on simple event structs.
#[proc_macro_attribute]
pub fn contractevent(_attr: TokenStream, item: TokenStream) -> TokenStream {
    let tokens: Vec<TokenTree> = item.clone().into_iter().collect();
    let mut struct_name: Option<Ident> = None;
    let mut has_generics = false;
    let mut saw_struct = false;
    let mut out: Vec<TokenTree> = Vec::with_capacity(tokens.len() + 8);

    for tt in tokens {
        match &tt {
            TokenTree::Ident(id) if !saw_struct && id.to_string() == "struct" => {
                saw_struct = true;
                out.push(tt);
            }
            TokenTree::Ident(id) if saw_struct && struct_name.is_none() => {
                struct_name = Some(id.clone());
                out.push(tt);
            }
            TokenTree::Punct(p) if saw_struct && struct_name.is_some() && p.as_char() == '<' => {
                has_generics = true;
                out.push(tt);
            }
            TokenTree::Group(g) if saw_struct && g.delimiter() == Delimiter::Brace => {
                let mut cleaned = Group::new(Delimiter::Brace, strip_topic_attrs(g.stream()));
                cleaned.set_span(g.span());
                out.push(TokenTree::Group(cleaned));
            }
            _ => out.push(tt),
        }
    }

    if let (Some(name), false) = (struct_name, has_generics) {
        let span = Span::call_site();
        // Append: impl <Name> { pub fn publish<E>(&self, _env: &E) {} }
        let mut method_params = Vec::new();
        method_params.push(TokenTree::Punct(Punct::new('&', Spacing::Alone)));
        method_params.push(TokenTree::Ident(Ident::new("self", span)));
        method_params.push(TokenTree::Punct(Punct::new(',', Spacing::Alone)));
        method_params.push(TokenTree::Ident(Ident::new("_env", span)));
        method_params.push(TokenTree::Punct(Punct::new(':', Spacing::Alone)));
        method_params.push(TokenTree::Punct(Punct::new('&', Spacing::Alone)));
        method_params.push(TokenTree::Ident(Ident::new("E", span)));

        let mut impl_body = Vec::new();
        impl_body.push(TokenTree::Ident(Ident::new("pub", span)));
        impl_body.push(TokenTree::Ident(Ident::new("fn", span)));
        impl_body.push(TokenTree::Ident(Ident::new("publish", span)));
        impl_body.push(TokenTree::Punct(Punct::new('<', Spacing::Alone)));
        impl_body.push(TokenTree::Ident(Ident::new("E", span)));
        impl_body.push(TokenTree::Punct(Punct::new('>', Spacing::Alone)));
        impl_body.push(TokenTree::Group(Group::new(
            Delimiter::Parenthesis,
            method_params.into_iter().collect(),
        )));
        impl_body.push(TokenTree::Group(Group::new(Delimiter::Brace, TokenStream::new())));

        out.push(TokenTree::Ident(Ident::new("impl", span)));
        out.push(TokenTree::Ident(name));
        out.push(TokenTree::Group(Group::new(
            Delimiter::Brace,
            impl_body.into_iter().collect(),
        )));
    }

    out.into_iter().collect()
}
