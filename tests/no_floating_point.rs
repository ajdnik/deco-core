//! The library computes in integers. This reads its source and rejects `f32`,
//! `f64` and floating-point literals anywhere outside the `float` feature.
//!
//! It works on tokens rather than syntax, so it also sees inside macros, and it
//! ignores comments and documentation. `tools/mcu/check_soft_float.sh` checks
//! the same thing in the compiled code.

// Panicking with a report is how a test fails.
#![allow(clippy::panic, clippy::expect_used, unused_results)]

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use std::fs;
use std::path::{Path, PathBuf};

/// Conditions whose code is not in a default build of the library.
const SKIPPED: [&str; 3] = ["cfg (feature = \"float\")", "cfg (test)", "cfg (kani)"];

/// Whether a literal is a floating-point number.
fn is_float(literal: &proc_macro2::Literal) -> bool {
    match syn::parse_str::<syn::Lit>(&literal.to_string()) {
        Ok(syn::Lit::Float(_)) => true,
        // `1f64` is a whole number with a suffix.
        Ok(syn::Lit::Int(int)) => matches!(int.suffix(), "f32" | "f64"),
        _ => false,
    }
}

/// Whether an attribute's contents are one of [`SKIPPED`].
fn is_skipped(attribute: &TokenStream) -> bool {
    let spaced = |text: &str| text.split_whitespace().collect::<String>();
    let attribute = spaced(&attribute.to_string());
    SKIPPED.iter().any(|skipped| spaced(skipped) == attribute)
}

/// Collects `line: token` for every floating-point token in `tokens`.
fn floats(tokens: TokenStream, found: &mut Vec<String>) {
    let mut skipping = false;
    let mut after_hash = false;
    for token in tokens {
        let hash = matches!(&token, TokenTree::Punct(p) if p.as_char() == '#');
        let line = token.span().start().line;
        match token {
            TokenTree::Group(group) => {
                let attribute = after_hash && group.delimiter() == Delimiter::Bracket;
                if attribute && is_skipped(&group.stream()) {
                    skipping = true;
                } else if !skipping {
                    floats(group.stream(), found);
                } else if group.delimiter() == Delimiter::Brace {
                    // The body is the end of a skipped item.
                    skipping = false;
                }
            }
            // So is a semicolon, or a comma after a field or an argument.
            TokenTree::Punct(p) if matches!(p.as_char(), ';' | ',') => skipping = false,
            TokenTree::Ident(ident) if !skipping && (ident == "f32" || ident == "f64") => {
                found.push(format!("{line}: {ident}"));
            }
            TokenTree::Literal(literal) if !skipping && is_float(&literal) => {
                found.push(format!("{line}: {literal}"));
            }
            _ => {}
        }
        after_hash = hash;
    }
}

fn floats_in(source: &str) -> Vec<String> {
    let mut found = Vec::new();
    floats(source.parse().expect("source is Rust"), &mut found);
    found
}

/// Every Rust file under `dir`, Kani harnesses included.
fn rust_files(dir: &Path, files: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).expect("src is readable") {
        let path = entry.expect("directory entry").path();
        if path.is_dir() {
            rust_files(&path, files);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            files.push(path);
        }
    }
}

#[test]
fn the_library_has_no_floating_point() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut files = Vec::new();
    rust_files(&root, &mut files);
    files.sort();
    assert!(files.len() > 15, "the walker should find the library");

    let mut stray = Vec::new();
    for path in files {
        let source = fs::read_to_string(&path).expect("source is UTF-8");
        for found in floats_in(&source) {
            stray.push(format!("{}:{found}", path.display()));
        }
    }
    assert!(
        stray.is_empty(),
        "floating point outside the `float` feature:\n  {}",
        stray.join("\n  ")
    );
}

/// The check must catch what it claims to: feed it known violations.
#[test]
fn planted_floats_are_found() {
    for (source, expected) in [
        ("fn f(x: f64) {}", "1: f64"),
        ("fn f() { let x = 1 as f32; }", "1: f32"),
        ("const X: u32 = g(1.5);", "1: 1.5"),
        ("const X: u32 = g(1e6);", "1: 1e6"),
        ("const X: u32 = g(1f64);", "1: 1f64"),
        ("macro_rules! m { () => { 2.0 } }", "1: 2.0"),
        (
            "#[cfg(feature = \"float\")]\nfn a() -> f64 { 1.0 }\nfn b() -> f64 { 0 }",
            "3: f64",
        ),
        ("#[cfg(kani)]\nmod p;\nconst X: f32 = 0;", "3: f32"),
        (
            "#[cfg(not(feature = \"float\"))]\nfn a(x: f64) {}",
            "2: f64",
        ),
    ] {
        assert_eq!(floats_in(source), [expected], "in {source}");
    }
}

#[test]
fn integers_and_gated_code_are_left_alone() {
    for source in [
        "const X: u32 = 0xF32 + 1_000; fn f(x: (i64, i64)) -> i64 { x.0 }",
        "/// Half is 0.5 of an f64.\nfn f() {} // 1.5",
        "fn f() -> &'static str { \"f64 1.5\" }",
        "#[cfg(feature = \"float\")]\n#[must_use]\npub fn f(x: f64) -> [f64; 2] { [x, 1.0] }",
        "#[cfg(test)]\nmod tests { const X: f64 = 1.0; }",
    ] {
        assert!(floats_in(source).is_empty(), "in {source}");
    }
}
