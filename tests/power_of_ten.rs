//! Checks for the Power of 10 rules (Holzmann, NASA/JPL) that neither rustc
//! nor clippy enforce. The lint-backed rules live in `Cargo.toml`.
//!
//! These read the library source with `syn`, so they see syntax, not types.
//! The recursion check follows calls to free functions, `Self::`/`Type::`
//! paths, `self.method()`, and other receivers' inherent methods. It does not
//! follow trait dispatch (`Display::fmt` calling an inner error's `fmt`),
//! generics or closures. That is acceptable here because the crate's trait
//! impls are thin formatting and conversion shims; revisit if that changes.
//!
//! Exemptions are explicit comments in the source, so each one is reviewed
//! where it lives:
//! - `// bound: <why>` within three lines above a `loop` or `while`.
//! - `// p10-exempt(rule5): <why>` within three lines above a function.

// Panicking with a report is how a test fails.
#![allow(
    clippy::panic,
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    clippy::too_many_lines,
    unused_results
)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use syn::visit::{self, Visit};
use syn::{Expr, ImplItemFn, ItemFn, Macro, Type};

/// Rule 5: functions with more code lines than this need an assertion.
const ASSERT_THRESHOLD_LINES: usize = 15;

/// Rule 8: the only macros the library may define.
const ALLOWED_MACROS: &[&str] = &["scalar_newtype"];

/// Rule 9: `dyn` and function-pointer types, as `file:function`.
const ALLOWED_INDIRECTION: &[&str] = &["error.rs:source"];

/// Library source, excluding Kani harnesses (verification code, not shipped).
fn library_files() -> Vec<(PathBuf, String, syn::File)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut files: Vec<_> = fs::read_dir(&root)
        .expect("src is readable")
        .map(|entry| entry.expect("directory entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "rs"))
        .collect();
    files.sort();
    files
        .into_iter()
        .map(|path| {
            let text = fs::read_to_string(&path).expect("source is UTF-8");
            let ast = syn::parse_file(&text).expect("source parses");
            (path, text, ast)
        })
        .collect()
}

fn file_name(path: &Path) -> String {
    path.file_name().unwrap().to_string_lossy().into_owned()
}

/// `#[cfg(test)]` or `#[cfg(kani)]`: not part of the shipped library.
fn is_test_or_proof(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        attr.path().is_ident("cfg")
            && attr
                .parse_args::<syn::Ident>()
                .is_ok_and(|ident| ident == "test" || ident == "kani")
    })
}

/// Whether one of the three lines above `line` (1-based) contains `marker`.
fn marked_above(text: &str, line: usize, marker: &str) -> bool {
    let lines: Vec<&str> = text.lines().collect();
    (line.saturating_sub(4)..line.saturating_sub(1))
        .filter_map(|i| lines.get(i))
        .any(|l| l.contains(marker))
}

/// Non-blank, non-comment lines of a function, its signature included.
fn code_lines(text: &str, start: usize, end: usize) -> usize {
    text.lines()
        .skip(start.saturating_sub(1))
        .take(end + 1 - start)
        .filter(|l| {
            let t = l.trim();
            !t.is_empty() && !t.starts_with("//")
        })
        .count()
}

/// One function or method, as the rules see it.
struct Function {
    file: String,
    owner: String,
    name: String,
    start: usize,
    end: usize,
    calls: BTreeSet<(String, String)>,
    asserts: usize,
    only_match: bool,
    loops: Vec<(usize, &'static str)>,
    indirection: usize,
    trait_impl: bool,
}

impl Function {
    fn label(&self) -> String {
        if self.owner.is_empty() {
            format!("{}:{}", self.file, self.name)
        } else {
            format!("{}:{}::{}", self.file, self.owner, self.name)
        }
    }
}

/// Collects calls, assertions, loops and indirection inside one body.
struct BodyVisitor<'a> {
    owner: &'a str,
    modules: &'a BTreeSet<String>,
    calls: BTreeSet<(String, String)>,
    asserts: usize,
    loops: Vec<(usize, &'static str)>,
    indirection: usize,
}

impl BodyVisitor<'_> {
    /// Resolve a path call to a crate-internal function, if it is one.
    fn path_call(&mut self, path: &syn::Path) {
        let segments: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
        let Some((name, prefix)) = segments.split_last() else {
            return;
        };
        let prefix: Vec<&str> = prefix
            .iter()
            .map(String::as_str)
            .filter(|s| !matches!(*s, "crate" | "self" | "super"))
            .collect();
        let owner = match prefix.as_slice() {
            [] => String::new(),
            ["Self"] => self.owner.to_owned(),
            [module] if self.modules.contains(*module) => String::new(),
            [ty] if ty.starts_with(char::is_uppercase) => (*ty).to_owned(),
            [module, ty] if self.modules.contains(*module) => (*ty).to_owned(),
            // External crates (libm::exp2) and anything else.
            _ => return,
        };
        self.calls.insert((owner, name.clone()));
    }
}

impl<'ast> Visit<'ast> for BodyVisitor<'_> {
    fn visit_expr(&mut self, expr: &'ast Expr) {
        match expr {
            Expr::Call(call) => {
                if let Expr::Path(path) = &*call.func {
                    self.path_call(&path.path);
                }
            }
            Expr::MethodCall(call) => {
                let receiver_is_self = matches!(&*call.receiver,
                    Expr::Path(p) if p.path.is_ident("self"));
                // `self.m()` stays on this type. Another receiver could be any
                // type with that method name except, for this syntactic check,
                // the current one: `self.tissues.validate()` inside
                // `DecoModel::validate` is not recursion.
                let owner = if receiver_is_self {
                    self.owner.to_owned()
                } else {
                    format!("!{}", self.owner)
                };
                self.calls.insert((owner, call.method.to_string()));
            }
            Expr::Loop(l) => self.loops.push((l.loop_token.span.start().line, "loop")),
            Expr::While(w) => self.loops.push((w.while_token.span.start().line, "while")),
            Expr::ForLoop(f) => {
                // `for` over an open range or an endless iterator is unbounded.
                let iter = quote_free_string(&f.expr);
                let open_range = matches!(&*f.expr, Expr::Range(r) if r.end.is_none());
                let endless = ["repeat", "cycle", "successors", "from_fn"]
                    .iter()
                    .any(|name| iter.contains(name));
                if open_range || endless {
                    self.loops
                        .push((f.for_token.span.start().line, "unbounded for"));
                }
            }
            _ => {}
        }
        visit::visit_expr(self, expr);
    }

    fn visit_macro(&mut self, mac: &'ast Macro) {
        let name = mac.path.segments.last().map(|s| s.ident.to_string());
        if name.as_deref().is_some_and(|n| {
            matches!(
                n,
                "assert"
                    | "assert_eq"
                    | "assert_ne"
                    | "debug_assert"
                    | "debug_assert_eq"
                    | "debug_assert_ne"
            )
        }) {
            self.asserts += 1;
        }
        visit::visit_macro(self, mac);
    }

    fn visit_type(&mut self, ty: &'ast Type) {
        if matches!(ty, Type::BareFn(_) | Type::TraitObject(_)) {
            self.indirection += 1;
        }
        visit::visit_type(self, ty);
    }

    // Closures are bodies of their own: their loops and calls still count,
    // which `visit::visit_expr_closure` handles by default.
}

/// Identifiers in an expression, for spotting iterator adaptors by name.
fn quote_free_string(expr: &Expr) -> String {
    struct Idents(String);
    impl<'ast> Visit<'ast> for Idents {
        fn visit_ident(&mut self, ident: &'ast proc_macro2::Ident) {
            self.0.push_str(&ident.to_string());
            self.0.push(' ');
        }
    }
    let mut idents = Idents(String::new());
    idents.visit_expr(expr);
    idents.0
}

/// Kani function contracts count as assertions for rule 5.
fn contract_count(attrs: &[syn::Attribute]) -> usize {
    attrs
        .iter()
        .filter(|attr| {
            attr.path().is_ident("cfg_attr") && {
                let text = attr.meta.require_list().map(|l| l.tokens.to_string());
                text.is_ok_and(|t| t.contains("requires") || t.contains("ensures"))
            }
        })
        .count()
}

fn body_is_only_match(block: &syn::Block) -> bool {
    matches!(
        block.stmts.as_slice(),
        [syn::Stmt::Expr(Expr::Match(_), None)]
    )
}

/// Walks a file, recording every function outside test and proof code.
struct FileVisitor<'a> {
    file: String,
    modules: &'a BTreeSet<String>,
    owner: Option<String>,
    in_trait_impl: bool,
    functions: Vec<Function>,
    macros: Vec<String>,
}

impl FileVisitor<'_> {
    fn record(
        &mut self,
        name: &syn::Ident,
        attrs: &[syn::Attribute],
        block: &syn::Block,
        span_end: usize,
    ) {
        let owner = self.owner.clone().unwrap_or_default();
        let mut body = BodyVisitor {
            owner: &owner,
            modules: self.modules,
            calls: BTreeSet::new(),
            asserts: contract_count(attrs),
            loops: Vec::new(),
            indirection: 0,
        };
        body.visit_block(block);
        self.functions.push(Function {
            file: self.file.clone(),
            owner: owner.clone(),
            name: name.to_string(),
            start: name.span().start().line,
            end: span_end,
            calls: body.calls,
            asserts: body.asserts,
            only_match: body_is_only_match(block),
            loops: body.loops,
            indirection: body.indirection,
            trait_impl: self.in_trait_impl,
        });
    }
}

impl<'ast> Visit<'ast> for FileVisitor<'_> {
    fn visit_item_mod(&mut self, module: &'ast syn::ItemMod) {
        if !is_test_or_proof(&module.attrs) {
            visit::visit_item_mod(self, module);
        }
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        if is_test_or_proof(&item.attrs) {
            return;
        }
        let owner = match &*item.self_ty {
            Type::Path(path) => path.path.segments.last().map(|s| s.ident.to_string()),
            _ => None,
        };
        let outer = std::mem::replace(&mut self.owner, owner);
        let outer_trait = std::mem::replace(&mut self.in_trait_impl, item.trait_.is_some());
        visit::visit_item_impl(self, item);
        self.owner = outer;
        self.in_trait_impl = outer_trait;
    }

    fn visit_item_fn(&mut self, item: &'ast ItemFn) {
        if !is_test_or_proof(&item.attrs) {
            let end = item.block.brace_token.span.close().start().line;
            self.record(&item.sig.ident, &item.attrs, &item.block, end);
            // Signatures can hold indirection too.
            let mut sig = BodyVisitor {
                owner: "",
                modules: self.modules,
                calls: BTreeSet::new(),
                asserts: 0,
                loops: Vec::new(),
                indirection: 0,
            };
            sig.visit_signature(&item.sig);
            if let Some(f) = self.functions.last_mut() {
                f.indirection += sig.indirection;
            }
        }
    }

    fn visit_impl_item_fn(&mut self, item: &'ast ImplItemFn) {
        if !is_test_or_proof(&item.attrs) {
            let end = item.block.brace_token.span.close().start().line;
            self.record(&item.sig.ident, &item.attrs, &item.block, end);
            let mut sig = BodyVisitor {
                owner: "",
                modules: self.modules,
                calls: BTreeSet::new(),
                asserts: 0,
                loops: Vec::new(),
                indirection: 0,
            };
            sig.visit_signature(&item.sig);
            if let Some(f) = self.functions.last_mut() {
                f.indirection += sig.indirection;
            }
        }
    }

    fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
        if item.mac.path.is_ident("macro_rules") {
            if let Some(ident) = &item.ident {
                self.macros.push(ident.to_string());
            }
        }
    }
}

struct Crate {
    texts: BTreeMap<String, String>,
    functions: Vec<Function>,
    macros: Vec<(String, String)>,
}

fn analyse() -> Crate {
    let files = library_files();
    let modules: BTreeSet<String> = files
        .iter()
        .map(|(path, _, _)| path.file_stem().unwrap().to_string_lossy().into_owned())
        .collect();
    let mut functions = Vec::new();
    let mut macros = Vec::new();
    let mut texts = BTreeMap::new();
    for (path, text, ast) in &files {
        let mut visitor = FileVisitor {
            file: file_name(path),
            modules: &modules,
            owner: None,
            in_trait_impl: false,
            functions: Vec::new(),
            macros: Vec::new(),
        };
        visitor.visit_file(ast);
        functions.extend(visitor.functions);
        macros.extend(visitor.macros.into_iter().map(|m| (file_name(path), m)));
        texts.insert(file_name(path), text.clone());
    }
    assert!(
        functions.len() > 50,
        "the walker should find the library's functions"
    );
    Crate {
        texts,
        functions,
        macros,
    }
}

/// Edges from one function to every function a call could reach.
fn callees(krate: &Crate, function: &Function) -> Vec<usize> {
    let mut out = Vec::new();
    for (owner, name) in &function.calls {
        for (i, candidate) in krate.functions.iter().enumerate() {
            if &candidate.name != name {
                continue;
            }
            let matches = match owner.strip_prefix('!') {
                // Some other type's inherent method of that name. Trait
                // dispatch is not followed; see the module documentation.
                Some(excluded) => {
                    candidate.owner != excluded
                        && !candidate.owner.is_empty()
                        && !candidate.trait_impl
                }
                None => &candidate.owner == owner,
            };
            if matches {
                out.push(i);
            }
        }
    }
    out
}

#[test]
fn rule_1_no_recursion() {
    let krate = analyse();
    let graph: Vec<Vec<usize>> = krate.functions.iter().map(|f| callees(&krate, f)).collect();

    // Depth-first search for a back edge; report the cycle it closes.
    fn visit(
        node: usize,
        graph: &[Vec<usize>],
        state: &mut [u8],
        stack: &mut Vec<usize>,
    ) -> Option<Vec<usize>> {
        state[node] = 1;
        stack.push(node);
        for &next in &graph[node] {
            if state[next] == 1 {
                let start = stack.iter().position(|&n| n == next).unwrap();
                let mut cycle = stack[start..].to_vec();
                cycle.push(next);
                return Some(cycle);
            }
            if state[next] == 0 {
                if let Some(cycle) = visit(next, graph, state, stack) {
                    return Some(cycle);
                }
            }
        }
        stack.pop();
        state[node] = 2;
        None
    }

    let mut state = vec![0u8; graph.len()];
    for node in 0..graph.len() {
        if state[node] == 0 {
            if let Some(cycle) = visit(node, &graph, &mut state, &mut Vec::new()) {
                let path: Vec<String> = cycle.iter().map(|&i| krate.functions[i].label()).collect();
                panic!("rule 1: recursion through {}", path.join(" -> "));
            }
        }
    }
}

#[test]
fn rule_2_every_open_ended_loop_names_its_bound() {
    let krate = analyse();
    let mut missing = Vec::new();
    for function in &krate.functions {
        for &(line, kind) in &function.loops {
            let text = &krate.texts[&function.file];
            if kind == "unbounded for" || !marked_above(text, line, "// bound:") {
                missing.push(format!(
                    "{}:{line} `{kind}` in {}",
                    function.file,
                    function.label()
                ));
            }
        }
    }
    assert!(
        missing.is_empty(),
        "rule 2: add `// bound: <what limits it>` above each, or use a bounded `for`:\n  {}",
        missing.join("\n  ")
    );
}

#[test]
fn rule_5_long_functions_assert_something() {
    let krate = analyse();
    let mut missing = Vec::new();
    for function in &krate.functions {
        let text = &krate.texts[&function.file];
        let lines = code_lines(text, function.start, function.end);
        let exempt =
            function.only_match || marked_above(text, function.start, "// p10-exempt(rule5):");
        if lines > ASSERT_THRESHOLD_LINES && function.asserts == 0 && !exempt {
            missing.push(format!("{} ({lines} lines)", function.label()));
        }
    }
    assert!(
        missing.is_empty(),
        "rule 5: functions over {ASSERT_THRESHOLD_LINES} lines need an assertion \
         (or `// p10-exempt(rule5): <why>`):\n  {}",
        missing.join("\n  ")
    );
}

#[test]
fn rule_8_only_allowlisted_macros() {
    let krate = analyse();
    let unexpected: Vec<String> = krate
        .macros
        .iter()
        .filter(|(_, name)| !ALLOWED_MACROS.contains(&name.as_str()))
        .map(|(file, name)| format!("{file}: macro_rules! {name}"))
        .collect();
    assert!(
        unexpected.is_empty(),
        "rule 8: new macros need review and an entry in ALLOWED_MACROS:\n  {}",
        unexpected.join("\n  ")
    );
}

#[test]
fn rule_9_no_function_pointers_or_trait_objects() {
    let krate = analyse();
    let unexpected: Vec<String> = krate
        .functions
        .iter()
        .filter(|f| f.indirection > 0)
        .filter(|f| !ALLOWED_INDIRECTION.contains(&format!("{}:{}", f.file, f.name).as_str()))
        .map(Function::label)
        .collect();
    assert!(
        unexpected.is_empty(),
        "rule 9: `dyn` or `fn(..)` types need review and an entry in ALLOWED_INDIRECTION:\n  {}",
        unexpected.join("\n  ")
    );
}

/// The checker must catch what it claims to: feed it known violations.
#[test]
fn checker_detects_planted_violations() {
    let source = r#"
        mod m {
            fn a() { b(); }
            fn b() { a(); }
            fn spin() { loop {} }
            macro_rules! sneaky { () => {} }
            fn callback(f: fn()) { f() }
        }
    "#;
    let ast = syn::parse_file(source).unwrap();
    let modules = BTreeSet::new();
    let mut visitor = FileVisitor {
        file: "planted.rs".into(),
        modules: &modules,
        owner: None,
        in_trait_impl: false,
        functions: Vec::new(),
        macros: Vec::new(),
    };
    visitor.visit_file(&ast);
    let by_name = |n: &str| visitor.functions.iter().find(|f| f.name == n).unwrap();
    assert!(by_name("a").calls.contains(&(String::new(), "b".into())));
    assert!(by_name("b").calls.contains(&(String::new(), "a".into())));
    assert_eq!(by_name("spin").loops.len(), 1);
    assert_eq!(by_name("callback").indirection, 1);
    assert_eq!(visitor.macros, ["sneaky"]);
    assert!(!marked_above(source, 5, "// bound:"));
}
