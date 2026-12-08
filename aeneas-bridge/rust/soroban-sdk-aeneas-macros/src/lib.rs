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
