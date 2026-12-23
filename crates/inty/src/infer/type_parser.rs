//! Parser for TypeScript-style type annotations.
//!
//! Parses type annotation strings like:
//! - `Number`, `String`, `Boolean`
//! - `Number[]`, `String[][]`
//! - `() => Number`, `(a: Number, b: String) => Boolean`
//! - `<T>(x: T) => T`
//! - `{name: String, age: Number}`

use crate::fxhash::HashMap;

use crate::error::TypeError;
use crate::span::Span;
use crate::types::{LitValue, NarrowingTest, Type, TypePred, TypedArrayKind};

use super::state::{ambiguous_type, AliasDef};

/// Result type for type annotation parsing.
pub type ParseResult<T> = Result<T, Box<TypeError>>;

/// Pre-resolved JSDoc `typeof X` lookup table. The inference caller
/// pre-instantiates each `typeof` reference (so fresh-var allocation
/// happens against the outer counter, in the same range the rest of
/// the annotation will allocate from) and hands the parser a map from
/// the bare identifier `X` to the instantiated type.
///
/// JSDoc's `typeof X` (TypeScript convention) refers to the *value*
/// type of `X`, which is the scheme instantiated to a mono type. We
/// follow that convention — the result of a `typeof` use is always a
/// monomorphic snapshot of the named binding's scheme, not a re-bound
/// polymorphic scheme. Pre-instantiation cleanly bypasses borrow
/// problems with threading `&mut InferState` through the parser.
pub type TypeOfTable = HashMap<String, Type>;

/// Parser for type annotation strings.
pub struct TypeParser<'a> {
    /// The input string.
    input: &'a str,
    /// Current position in the input.
    pos: usize,
    /// Span for error reporting.
    span: Span,
    /// Mapping from type variable names to type variable IDs.
    type_vars: HashMap<String, u32>,
    /// Next fresh type variable ID.
    next_var_id: u32,
    /// Next fresh presence variable ID. Uses an offset to avoid
    /// collision with the caller's pvar source: callers re-seed the
    /// outer pvar source from this after parsing, the same pattern
    /// `next_var_id` uses for type vars.
    next_pvar_id: u32,
    /// Whether we're at the top level (quantifiers allowed).
    /// Set to false when parsing nested types (e.g., inside function parameters).
    allow_quantifiers: bool,
    /// User-defined generic type aliases reachable in this annotation
    /// scope. When `Foo<args>` is parsed and `Foo` is an alias, the
    /// args are substituted into a fresh copy of the alias body.
    aliases: Option<&'a HashMap<String, AliasDef>>,
    /// Pre-built lookup for JSDoc `typeof X`. Built at the call site
    /// (see `rows.rs::infer_object`) by scanning the annotation
    /// content for `typeof IDENT` substrings and pre-instantiating
    /// each one against the outer inference scope. None when no
    /// resolver context is available (alias-body parsing, free-form
    /// type-string parsing in unit tests).
    typeof_table: Option<&'a TypeOfTable>,
    /// Type-class constraints from a `<a> where C, … => T` prefix.
    preds: Vec<TypePred>,
    /// Source offset of `input[0]`, when `input` is the source's text
    /// byte for byte (see [`crate::ast::TypeAnnotation::content_start`]).
    /// Errors then point at the part of the annotation they are about;
    /// without it they cover the whole annotation (`span`).
    content_start: Option<usize>,
    /// The input range of the identifier read last, for errors about it.
    last_ident: (usize, usize),
    /// Read the syntax only: a name that isn't a known type, and
    /// `typeof X`, stand for a type variable (one per name) instead of
    /// being errors. See [`parse_type_syntax`].
    syntax_only: bool,
}

impl<'a> TypeParser<'a> {
    /// Create a new type parser.
    pub fn new(input: &'a str, span: Span, start_var_id: u32) -> Self {
        TypeParser {
            input,
            pos: 0,
            span,
            type_vars: HashMap::default(),
            next_var_id: start_var_id,
            next_pvar_id: 0,
            allow_quantifiers: true, // Quantifiers allowed at top level
            aliases: None,
            typeof_table: None,
            preds: Vec::new(),
            content_start: None,
            last_ident: (0, 0),
            syntax_only: false,
        }
    }

    /// Create a type parser that consults the supplied alias env when
    /// it encounters `Foo<args>` for a user-defined alias `Foo`.
    pub fn with_aliases(
        input: &'a str,
        span: Span,
        start_var_id: u32,
        aliases: &'a HashMap<String, AliasDef>,
    ) -> Self {
        TypeParser {
            input,
            pos: 0,
            span,
            type_vars: HashMap::default(),
            next_var_id: start_var_id,
            next_pvar_id: 0,
            allow_quantifiers: true,
            aliases: Some(aliases),
            typeof_table: None,
            preds: Vec::new(),
            content_start: None,
            last_ident: (0, 0),
            syntax_only: false,
        }
    }

    /// Install a [`TypeOfTable`] used to resolve `typeof X` to the
    /// pre-instantiated type of `X` from the calling inference scope.
    /// Must be called before `parse`. The table borrows from the
    /// caller's stack frame; the parser holds it only for the
    /// duration of one annotation parse.
    pub fn with_typeof(mut self, table: &'a TypeOfTable) -> Self {
        self.typeof_table = Some(table);
        self
    }

    /// Say where `input` starts in the source, so errors point inside
    /// the annotation (see the `content_start` field).
    pub fn at_source_offset(mut self, content_start: Option<usize>) -> Self {
        self.content_start = content_start;
        self
    }

    /// The type variable a name stands for when reading syntax only.
    fn name_var(&mut self, name: &str) -> Type {
        let id = match self.type_vars.get(name) {
            Some(&id) => id,
            None => {
                let id = self.next_var_id;
                self.next_var_id += 1;
                self.type_vars.insert(name.to_string(), id);
                id
            }
        };
        Type::flex(id)
    }

    /// Allocate a fresh flexible presence variable. Used when an
    /// annotation marks a field optional (`x?: T`).
    fn fresh_pvar(&mut self) -> crate::types::PVarName {
        let id = self.next_pvar_id;
        self.next_pvar_id += 1;
        crate::types::PVarName::Flex(id)
    }

    /// Pre-bind a type-variable name to a specific ID before parsing.
    /// Used when loading a type alias's body so each parameter name
    /// (`T`, `U`, …) maps to the alias-owned ID rather than a fresh
    /// one. Must be called before `parse`.
    pub fn preset_var(&mut self, name: String, id: u32) {
        self.type_vars.insert(name, id);
        if id + 1 > self.next_var_id {
            self.next_var_id = id + 1;
        }
    }

    /// The next free type-variable ID — useful after parsing if the
    /// caller needs to keep its own counter in sync.
    pub fn next_var_id(&self) -> u32 {
        self.next_var_id
    }

    /// The next free presence-variable ID. Mirrors `next_var_id` for
    /// the parallel pvar namespace.
    pub fn next_pvar_id_value(&self) -> u32 {
        self.next_pvar_id
    }

    /// Seed the pvar source so allocations don't collide with the
    /// caller's outer counter. Must be called before `parse`.
    pub fn seed_pvar_id(&mut self, start: u32) {
        self.next_pvar_id = start;
    }

    /// Parse the entire type annotation.
    pub fn parse(&mut self) -> ParseResult<Type> {
        self.skip_whitespace();
        let ty = self.parse_type()?;
        self.skip_whitespace();
        if self.pos < self.input.len() {
            return Err(self.error(format!(
                "unexpected character '{}'",
                self.current_char().unwrap()
            )));
        }
        Ok(ty)
    }

    /// Parse a type, including union postfixes (`A | B | ...`).
    fn parse_type(&mut self) -> ParseResult<Type> {
        self.skip_whitespace();

        // Check for generic type: <T, U>(...)  => ...
        if self.peek_char() == Some('<') {
            // Rank-1 restriction: quantifiers only allowed at top level
            if !self.allow_quantifiers {
                // At the quantifier, `<T, U>`.
                let close = self.quantifier_end().unwrap_or(self.pos + 1);
                return Err(Box::new(TypeError::Rank1Restriction {
                    span: self.span_of((self.pos, close)),
                }));
            }
            return self.parse_generic_type();
        }

        // A union may start with `|`, so that one written a member per
        // line lines its members up: `| A\n| B`.
        if self.peek_char() == Some('|') && self.peek_char_at(1) != Some('|') {
            self.pos += 1;
            self.skip_whitespace();
        }

        // Parse the leading simple-or-function type, then collect any
        // `| Type` continuations into a union. `|` binds weaker than `=>`,
        // so the function type is parsed first and the union is built
        // around it.
        let first = self.parse_simple_type()?;
        self.skip_whitespace();
        // Intersection types `A & B` are TS-only — reject with a
        // suggested alternative pointing at row merging.
        if self.peek_char() == Some('&') {
            // Don't fire on `&&`; only standalone `&`.
            let after = self.input[self.pos + 1..].chars().next();
            if after != Some('&') {
                return Err(self.error(
                    "intersection types `A & B` are not supported in inty. \
                     Help: merge the rows into a single object type \
                     `{ ...fields of A, ...fields of B }`."
                        .to_string(),
                ));
            }
        }
        if self.peek_char() != Some('|') {
            return Ok(first);
        }
        let mut members = vec![first];
        while self.peek_char() == Some('|') {
            self.pos += 1;
            self.skip_whitespace();
            members.push(self.parse_simple_type()?);
            self.skip_whitespace();
        }
        Ok(Type::union(members))
    }

    /// Parse a generic type like `<T>(x: T) => T` or `<T> {...}`.
    /// Quantifier-then-function is the common form; quantifier-then-row
    /// (`<a> { (a) => T, foo: ... }`) declares a polymorphic callable
    /// row, used by the unified design's primitive-constructor stubs
    /// (`String`, `Number`, `Boolean`) in core.d.js.
    fn parse_generic_type(&mut self) -> ParseResult<Type> {
        self.expect_char('<')?;
        self.skip_whitespace();

        // Parse type parameters
        let mut params = Vec::new();
        loop {
            self.skip_whitespace();
            let name = self.parse_ident()?;
            let var_id = self.next_var_id;
            self.next_var_id += 1;
            self.type_vars.insert(name, var_id);
            params.push(var_id);

            self.skip_whitespace();
            if self.peek_char() == Some('>') {
                break;
            }
            self.expect_char(',')?;
            // A trailing comma: `<T, U,>`.
            self.skip_whitespace();
            if self.peek_char() == Some('>') {
                break;
            }
        }
        self.expect_char('>')?;

        // An optional `where C, … =>` clause: the constraints the printer
        // writes for a qualified scheme (`<a> where Plus a => (a, a) => a`,
        // `<a, b> where a has {x: b} => (a) => b`).
        self.skip_whitespace();
        if self.input[self.pos..].starts_with("where")
            && !self.input[self.pos + 5..]
                .chars()
                .next()
                .is_some_and(|c| c.is_alphanumeric() || c == '_')
        {
            self.pos += 5;
            loop {
                self.skip_whitespace();
                self.parse_constraint()?;
                self.skip_whitespace();
                if self.peek_char() == Some(',') {
                    self.pos += 1;
                    continue;
                }
                break;
            }
            self.skip_whitespace();
            if !self.input[self.pos..].starts_with("=>") {
                return Err(self.error("expected `=>` after the `where` constraints".to_string()));
            }
            self.pos += 2;
        }

        // Parse the body — either a function type or a row type. Use
        // `parse_simple_type` so any leaf-shape (and `[]` array
        // suffixes) is acceptable; quantifier-then-arbitrary-shape is
        // the principled extension and only the parser changes.
        self.skip_whitespace();
        self.parse_simple_type()
    }

    /// The `n` types a constraint is on.
    fn parse_constraint_types(&mut self, n: usize) -> ParseResult<Vec<Type>> {
        (0..n)
            .map(|_| {
                self.skip_whitespace();
                self.parse_simple_type()
            })
            .collect()
    }

    /// One constraint of a `where` clause: `Plus t`, `Indexable t t t`, `Iterable t t`, or `t has {name: T, …}` (one `HasProp` per field).
    fn parse_constraint(&mut self) -> ParseResult<()> {
        let rest = &self.input[self.pos..];
        let keyword = |kw: &str| {
            rest.starts_with(kw)
                && rest[kw.len()..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_whitespace())
        };
        if keyword("Plus") {
            self.pos += 4;
            self.skip_whitespace();
            let a = self.parse_simple_type()?;
            self.preds.push(TypePred::plus(a));
            return Ok(());
        }
        if keyword("FieldWrite") {
            self.pos += "FieldWrite".len();
            self.skip_whitespace();
            let t = self.parse_simple_type()?;
            self.skip_whitespace();
            let name = match self.parse_simple_type()? {
                Type::Literal(crate::types::LitValue::String(name)) => name,
                _ => {
                    return Err(self.error(
                        "expected the property's name, a string, after `FieldWrite T`".to_string(),
                    ))
                }
            };
            // `FieldWrite T "p" U`: a `U` is stored in it.
            self.skip_whitespace();
            if !matches!(self.peek_char(), None | Some(',' | '=')) {
                let value = self.parse_simple_type()?;
                let mut stored = TypePred::has_prop(t.clone(), &name, value);
                stored.stored = true;
                self.preds.push(stored);
            }
            self.preds.push(TypePred::field_write(t, &name));
            return Ok(());
        }
        if keyword("Keyed") {
            self.pos += "Keyed".len();
            self.skip_whitespace();
            let t = self.parse_simple_type()?;
            self.preds.push(TypePred::keyed(t));
            return Ok(());
        }
        if keyword("IndexWrite") {
            self.pos += "IndexWrite".len();
            self.skip_whitespace();
            let t = self.parse_simple_type()?;
            self.preds.push(TypePred::index_write(t));
            return Ok(());
        }
        if keyword("Testable") {
            self.pos += "Testable".len();
            self.skip_whitespace();
            let t = self.parse_simple_type()?;
            self.preds.push(TypePred::testable(t));
            return Ok(());
        }
        if keyword("Stringable") {
            self.pos += "Stringable".len();
            self.skip_whitespace();
            let t = self.parse_simple_type()?;
            self.preds.push(TypePred::stringable(t));
            return Ok(());
        }
        if keyword("Await") {
            self.pos += "Await".len();
            self.skip_whitespace();
            let ty = self.parse_simple_type()?;
            self.skip_whitespace();
            let sigma = self.parse_simple_type()?;
            self.preds.push(TypePred::await_value(ty, sigma));
            return Ok(());
        }
        for (name, arity) in [("Strip", 2), ("Chain", 3), ("OrUndefined", 2)] {
            if keyword(name) {
                self.pos += name.len();
                let types = self.parse_constraint_types(arity)?;
                self.preds.push(match types.as_slice() {
                    [carrier, read, result] => {
                        TypePred::chain(carrier.clone(), read.clone(), result.clone())
                    }
                    [read, result] if name == "OrUndefined" => {
                        TypePred::or_undefined(read.clone(), result.clone())
                    }
                    [ty, sigma] => TypePred::strip(ty.clone(), sigma.clone()),
                    _ => unreachable!("as many as `arity`"),
                });
                return Ok(());
            }
        }
        // `Truthy t u`, `NotNull t u "f"`, `Is t u "kind" "a"`.
        for name in NarrowingTest::NAMES {
            if keyword(name) {
                self.pos += name.len();
                let types = self.parse_constraint_types(2)?;
                let mut tested = Vec::new();
                self.skip_whitespace();
                while !matches!(self.peek_char(), None | Some(',' | '=')) {
                    tested.push(self.parse_simple_type()?);
                    self.skip_whitespace();
                }
                let Some(test) = NarrowingTest::read(name, &tested) else {
                    return Err(self.error(format!(
                        "expected `{name} T U`, then the name of a field, a string, and the \
                         literal of an `Is` or `IsNot`"
                    )));
                };
                self.preds
                    .push(TypePred::narrowed(types[0].clone(), types[1].clone(), test));
                return Ok(());
            }
        }
        if keyword("Iterable") {
            self.pos += "Iterable".len();
            self.skip_whitespace();
            let container = self.parse_simple_type()?;
            self.skip_whitespace();
            let element = self.parse_simple_type()?;
            self.preds.push(TypePred::iterable(container, element));
            return Ok(());
        }
        if keyword("Indexable") {
            self.pos += "Indexable".len();
            let mut ts = Vec::new();
            for _ in 0..3 {
                self.skip_whitespace();
                ts.push(self.parse_simple_type()?);
            }
            let element = ts.pop().expect("three");
            let index = ts.pop().expect("three");
            let container = ts.pop().expect("three");
            self.preds
                .push(TypePred::indexable(container, index, element));
            return Ok(());
        }
        let receiver = self.parse_simple_type()?;
        self.skip_whitespace();
        if !(self.input[self.pos..].starts_with("has")
            && self.input[self.pos + 3..]
                .chars()
                .next()
                .is_some_and(|c| c.is_whitespace() || c == '{'))
        {
            return Err(self.error(
                "expected a constraint: `Plus t`, `Indexable t i e`, `Iterable t e` \
                 or `t has {field: T}`"
                    .to_string(),
            ));
        }
        self.pos += 3;
        self.skip_whitespace();
        self.expect_char('{')?;
        loop {
            self.skip_whitespace();
            if self.peek_char() == Some('}') {
                break;
            }
            let name = self.parse_ident()?;
            self.skip_whitespace();
            self.expect_char(':')?;
            self.skip_whitespace();
            let prev = self.allow_quantifiers;
            self.allow_quantifiers = false;
            let ty = self.parse_type();
            self.allow_quantifiers = prev;
            self.preds
                .push(TypePred::has_prop(receiver.clone(), &name, ty?));
            self.skip_whitespace();
            if self.peek_char() == Some(',') {
                self.pos += 1;
            }
        }
        self.expect_char('}')?;
        Ok(())
    }

    /// Parse a function type or a grouped type in parentheses.
    fn parse_func_or_grouped(&mut self) -> ParseResult<Type> {
        // Save position to backtrack if needed
        let start_pos = self.pos;

        // Try to parse as a function type first
        match self.try_parse_func_type() {
            Ok(ty) => Ok(ty),
            Err(e) => {
                // Don't backtrack for errors that committed to the
                // function-type interpretation — Rank-1 is one
                // such case (we identified the function shape but
                // the nested type was Rank-2+); the optional-after-
                // required check is another (we parsed the full
                // signature and rejected it on a semantic ground).
                // Both surface their dedicated variants so
                // backtracking to grouped-type would replace a
                // precise diagnostic with a confusing "unknown
                // type 'a'" from re-parsing the leftover input.
                if matches!(
                    *e,
                    TypeError::Rank1Restriction { .. }
                        | TypeError::OptionalParameterFollowedByRequired { .. }
                ) {
                    return Err(e);
                }
                // A named first parameter (`(b: Base) => …`), or a
                // parenthesised group followed by `=>`, is only ever a
                // function type: its error is about the function's own
                // types, which the grouped reading would misreport (as
                // "unknown type 'b'", or as the `=>` after `(T)`).
                if self.named_param_at(start_pos) || self.arrow_after_group(start_pos) {
                    return Err(e);
                }
                // Backtrack and try as grouped type for syntax errors.
                // If that fails too, an unknown type inside what parsed
                // as a function's parameters is the better diagnostic:
                // `(o: T) => N` names `T`, not the grouped reading's `o`.
                self.pos = start_pos;
                let unknown_in_function = matches!(
                    &*e,
                    TypeError::TypeAnnotationParse { message, .. }
                        if message.starts_with("unknown type")
                );
                match self.parse_grouped_type() {
                    Ok(ty) => Ok(ty),
                    Err(_) if unknown_in_function => Err(e),
                    Err(grouped) => Err(grouped),
                }
            }
        }
    }

    /// Whether the parenthesis at `pos` closes to be followed by `=>`:
    /// a function type's parameter list, never a grouped type. Quoted
    /// string-literal types are skipped, so a parenthesis inside one
    /// doesn't count.
    fn arrow_after_group(&self, pos: usize) -> bool {
        let bytes = self.input.as_bytes();
        let mut depth = 0usize;
        let mut quote = None;
        let mut i = pos;
        while i < bytes.len() {
            let c = bytes[i];
            match quote {
                Some(_) if c == b'\\' => i += 1,
                Some(q) if c == q => quote = None,
                Some(_) => {}
                None => match c {
                    b'"' | b'\'' => quote = Some(c),
                    b'(' => depth += 1,
                    b')' => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            return self.input[i + 1..].trim_start().starts_with("=>");
                        }
                    }
                    _ => {}
                },
            }
            i += 1;
        }
        false
    }

    /// Whether the parenthesis at `pos` opens a named parameter list:
    /// `(name:` or `(name?:`, which no grouped type starts with.
    fn named_param_at(&self, pos: usize) -> bool {
        let rest = self.input[pos..]
            .strip_prefix('(')
            .unwrap_or("")
            .trim_start();
        let name_len = rest
            .char_indices()
            .take_while(|&(i, c)| {
                if i == 0 {
                    self.is_ident_start(Some(c))
                } else {
                    self.is_ident_cont(Some(c))
                }
            })
            .map(|(i, c)| i + c.len_utf8())
            .last()
            .unwrap_or(0);
        if name_len == 0 {
            return false;
        }
        let after = rest[name_len..].trim_start();
        let after = after.strip_prefix('?').unwrap_or(after).trim_start();
        after.starts_with(':')
    }

    /// Try to parse a function type, returning error if it's not a function.
    fn try_parse_func_type(&mut self) -> ParseResult<Type> {
        self.parse_func_type()
    }

    /// Parse a grouped type in parentheses: (Type)
    fn parse_grouped_type(&mut self) -> ParseResult<Type> {
        self.expect_char('(')?;
        self.skip_whitespace();
        let ty = self.parse_type()?;
        self.skip_whitespace();
        self.expect_char(')')?;
        Ok(ty)
    }

    /// Parse a function type like `(a: Number, b: String) => Boolean`.
    /// A first parameter `this: T` (TypeScript's) is not a parameter but
    /// the type of `this` the function is called with: a method,
    /// `(this: Storage, key: String) => String | Null`. Without one the
    /// function uses no `this`.
    fn parse_func_type(&mut self) -> ParseResult<Type> {
        self.expect_char('(')?;
        self.skip_whitespace();

        let mut params: Vec<crate::types::FuncParam> = Vec::new();
        // Where each parameter is written, for an error about one.
        let mut param_at: Vec<(usize, usize)> = Vec::new();
        let mut this_type: Option<Type> = None;
        if self.input[self.pos..].starts_with("this") {
            let start = self.pos;
            self.pos += "this".len();
            self.skip_whitespace();
            if self.peek_char() == Some(':') {
                self.pos += 1;
                self.skip_whitespace();
                let old_allow = self.allow_quantifiers;
                self.allow_quantifiers = false;
                let ty = self.parse_type();
                self.allow_quantifiers = old_allow;
                this_type = Some(ty?);
                self.skip_whitespace();
                if self.peek_char() == Some(',') {
                    self.pos += 1;
                    self.skip_whitespace();
                }
            } else {
                self.pos = start;
            }
        }

        // Parameters are nested positions, so quantifiers are not allowed
        let old_allow = self.allow_quantifiers;
        self.allow_quantifiers = false;

        if self.peek_char() != Some(')') {
            loop {
                self.skip_whitespace();
                let param_start = self.pos;

                // A rest parameter, `...name: T[]`, last: what a function
                // with one is (`function f(a, ...xs)`, see
                // `crate::types::REST_ARGS`), `REST_PARAMS` optional
                // parameters of type `T`.
                if self.input[self.pos..].starts_with("...") {
                    self.pos += 3;
                    let name = self.parse_ident()?;
                    self.skip_whitespace();
                    self.expect_char(':')?;
                    self.skip_whitespace();
                    let element = match self.parse_type()? {
                        Type::Array(element) => *element,
                        _ => {
                            return Err(Box::new(TypeError::TypeAnnotationParse {
                                message: format!(
                                    "a rest parameter's type is an array: `...{name}: T[]`"
                                ),
                                span: self.span_of((param_start, self.pos)),
                            }))
                        }
                    };
                    for i in 0..crate::types::REST_PARAMS {
                        let pvar = self.fresh_pvar();
                        params.push(
                            crate::types::FuncParam::optional(pvar, element.clone())
                                .with_name(crate::types::rest_param_name(&name, i)),
                        );
                        param_at.push((param_start, self.pos));
                    }
                    self.skip_whitespace();
                    if self.peek_char() == Some(',') {
                        self.pos += 1;
                        self.skip_whitespace();
                    }
                    if self.peek_char() != Some(')') {
                        return Err(Box::new(TypeError::TypeAnnotationParse {
                            message: format!("a rest parameter, `...{name}`, is the last"),
                            span: self.span_of((param_start, self.pos)),
                        }));
                    }
                    break;
                }

                // Parse parameter. Three forms are accepted:
                //   `Type`           — anonymous, required
                //   `name: Type`     — named, required
                //   `name?: Type`    — named, presence-polymorphic
                //   `Type?`          — anonymous, presence-polymorphic
                //
                // The `?` after the parameter name (TypeScript-style)
                // or after a bare type signals an optional positional
                // argument: the formal's presence becomes a fresh
                // presence variable, so a call site that omits the
                // arg unifies presence to `Abs` and a call site that
                // supplies it unifies to `Pre`. This is Garrigue
                // 1994's labeled+optional treatment, ported to
                // inty's row-presence machinery.
                let (param_type, optional) = if self.is_ident_start(self.peek_char()) {
                    let start_pos = self.pos;
                    let _name = self.parse_ident()?;
                    self.skip_whitespace();

                    // `name?:` or `name:` decides optionality on the
                    // named form.
                    let named_optional = self.peek_char() == Some('?');
                    if named_optional {
                        self.pos += 1; // consume '?'
                        self.skip_whitespace();
                    }
                    if self.peek_char() == Some(':') {
                        self.expect_char(':')?;
                        self.skip_whitespace();
                        let ty = self.parse_type()?;
                        (ty, named_optional)
                    } else {
                        // Just an identifier - could be a type name.
                        // Reset and parse as type (which may itself
                        // end in `?` for the anonymous-optional form).
                        self.pos = start_pos;
                        self.parse_param_anon()?
                    }
                } else {
                    self.parse_param_anon()?
                };

                let param = if optional {
                    let pvar = self.fresh_pvar();
                    crate::types::FuncParam::optional(pvar, param_type)
                } else {
                    crate::types::FuncParam::required(param_type)
                };
                params.push(param);
                param_at.push((param_start, self.pos));

                self.skip_whitespace();
                if self.peek_char() == Some(')') {
                    break;
                }
                self.expect_char(',')?;
                // A trailing comma: `(a: A, b: B,) => R`.
                self.skip_whitespace();
                if self.peek_char() == Some(')') {
                    break;
                }
            }
        }

        self.expect_char(')')?;
        self.skip_whitespace();

        // Expect '=>'. From this point on we're committed to a
        // function type — any error returned is a function-type
        // diagnostic, not a "this might be a grouped type, try
        // again" backtrackable parse failure. That distinction
        // matters for the ts(1016)-style check below: the wrapper
        // `parse_func_or_grouped` backtracks on any error from
        // `parse_func_type` and falls back to `parse_grouped_type`,
        // which would re-parse our well-formed function-with-bad-
        // optionality as a degenerate grouped expression and
        // surface a confusing "unknown type 'a'" error instead of
        // the real diagnostic. Running the check after `=>` is
        // matched puts it past the backtrack point.
        self.expect_str("=>")?;
        self.skip_whitespace();

        let ret_type = self.parse_type()?;

        // Restore the original setting
        self.allow_quantifiers = old_allow;

        // Reject "required after optional" — `(a?: T, b: U) => V`
        // and `(a: T, b?: U, c: V) => W` are TypeScript ts(1016)
        // errors for good reason: under positional-only calling
        // (which is all JavaScript supports), the trailing
        // required parameter forces every legal call to supply
        // the optional one too, silently neutering the `?`.
        // Garrigue 1994 §3.3 allows this shape only when labeled
        // arguments disambiguate the missing slot; inty has no
        // labels, so the OCaml escape hatch doesn't apply and we
        // follow the TypeScript convention. Surface as the
        // dedicated `OptionalParameterFollowedByRequired` variant
        // so the `parse_func_or_grouped` wrapper recognises the
        // diagnostic as committed-function-type and doesn't
        // backtrack to retry as a grouped expression.
        let mut seen_optional = None;
        for (idx, p) in params.iter().enumerate() {
            match &p.presence {
                crate::types::Presence::Pre => {
                    if let Some(opt_idx) = seen_optional {
                        return Err(Box::new(TypeError::OptionalParameterFollowedByRequired {
                            optional_idx: opt_idx,
                            required_idx: idx,
                            span: self.span_of(param_at[idx]),
                        }));
                    }
                }
                crate::types::Presence::Var(_) | crate::types::Presence::Abs => {
                    if seen_optional.is_none() {
                        seen_optional = Some(idx);
                    }
                }
            }
        }

        Ok(Type::wrap_callable(Type::raw_func_with_params(
            this_type, params, ret_type,
        )))
    }

    /// Parse an anonymous parameter — a type optionally followed by
    /// `?` to mark it presence-polymorphic. Returns the type and a
    /// bool indicating whether the trailing `?` was consumed. Note
    /// that the `?` here is the *parameter optionality* marker, not
    /// the nullable-type postfix that `parse_simple_type` handles:
    /// at the param position the surrounding context disambiguates
    /// (a `?` immediately before a `,` or `)` is parameter
    /// optionality; a `?` deeper in the type stays nullable-type).
    /// Whether the next character after any whitespace is `c` (the
    /// position is left as it is).
    fn rest_starts_with_after_whitespace(&self, c: char) -> bool {
        self.input[self.pos..].trim_start().starts_with(c)
    }

    fn parse_param_anon(&mut self) -> ParseResult<(Type, bool)> {
        let ty = self.parse_type()?;
        self.skip_whitespace();
        // The nullable postfix is greedy in `parse_simple_type`, so
        // a trailing `?` here would already have been consumed as
        // part of the type unless it's followed by `,` or `)`. We
        // don't see one in well-formed input; the named form
        // (`name?: T`) is the canonical way to mark a parameter
        // optional.
        Ok((ty, false))
    }

    /// Parse a simple type (primary type with optional [] suffixes).
    fn parse_simple_type(&mut self) -> ParseResult<Type> {
        let mut ty = self.parse_primary_type()?;

        // Parse array suffixes and the nullable postfix in any order.
        // `T?` desugars to `T | Null | Undefined` per the unified
        // design — reuses union narrowing and `?.` / `??` semantics
        // without introducing a new nominal type.
        loop {
            self.skip_whitespace();
            if self.peek_char() == Some('[') && self.peek_char_at(1) == Some(']') {
                self.pos += 2;
                ty = Type::array(ty);
            } else if self.peek_char() == Some('?') {
                // Postfix `T?` desugars to `T | Undefined`, matching
                // TS's optional convention (where `x?: T` adds
                // `undefined`, not `null`). For DOM APIs that return
                // `T | null` specifically (`getElementById` etc.),
                // users write the long form. For the JS-native case
                // (missing fields, `arr.find` returning nothing,
                // `JSON.parse` failures), `?` is the right sugar
                // because narrowing through `=== undefined` and `?.`
                // / `??` works cleanly. Disambiguates from the TS
                // object-property `x?: T` marker, which
                // `parse_object_type` consumes before this loop sees
                // it.
                self.pos += 1;
                ty = Type::union(vec![ty, Type::Undefined]);
            } else {
                break;
            }
        }

        Ok(ty)
    }

    /// Parse a primary type.
    fn parse_primary_type(&mut self) -> ParseResult<Type> {
        self.skip_whitespace();

        match self.peek_char() {
            Some('{') => self.parse_object_type(),
            // A tuple `[A, B]`: a fixed-length array whose elements each
            // have their own type (`const pan = ["l", 0.5]`).
            Some('[') => {
                self.pos += 1;
                let mut elems = Vec::new();
                loop {
                    self.skip_whitespace();
                    if self.peek_char() == Some(']') && !elems.is_empty() {
                        self.pos += 1;
                        break;
                    }
                    elems.push(self.parse_type()?);
                    self.skip_whitespace();
                    match self.peek_char() {
                        Some(',') => self.pos += 1,
                        Some(']') => {
                            self.pos += 1;
                            break;
                        }
                        _ => {
                            return Err(
                                self.error("expected ',' or ']' in a tuple type".to_string())
                            )
                        }
                    }
                }
                Ok(Type::Tuple(elems))
            }
            Some('(') => {
                // Could be grouped type or function type
                self.parse_func_or_grouped()
            }
            Some('"') => self.parse_string_literal_type(),
            Some(c) if c.is_ascii_digit() || c == '-' => self.parse_number_literal_type(),
            Some(c) if self.is_ident_start(Some(c)) => {
                let ident = self.parse_ident()?;
                // JSDoc `typeof X` (TypeScript convention) resolves to
                // the *value* type of the binding `X` from the
                // enclosing scope, instantiated to a mono type. We
                // accept it as a leading-keyword primitive; if no
                // resolver was supplied (alias bodies, type aliases at
                // top-level), `typeof` is rejected with a hint instead
                // of silently degrading to a row property.
                if ident == "typeof" {
                    self.skip_whitespace();
                    let target = self.parse_ident()?;
                    return self.resolve_typeof(&target);
                }
                // `new (A) => R`: a constructor, which only `new` calls
                // (its `this` is `NewTarget`).
                if ident == "new" {
                    self.skip_whitespace();
                    if self.peek_char() == Some('(') {
                        let mut ty = self.parse_func_type()?;
                        set_callable_this(&mut ty, Type::NewTarget);
                        return Ok(ty);
                    }
                    return Err(self.error("expected `(` after `new` in a constructor type".into()));
                }
                self.ident_to_type(&ident)
            }
            Some(c) => Err(self.error(format!("unexpected character '{}'", c))),
            None => Err(self.error("unexpected end of type annotation".to_string())),
        }
    }

    /// Resolve `typeof NAME` to the pre-instantiated type from the
    /// enclosing scope. Falls back to a parse error if no table was
    /// installed (alias-body or top-level annotation parsing) or
    /// `NAME` wasn't pre-resolved at the call site.
    fn resolve_typeof(&mut self, name: &str) -> ParseResult<Type> {
        if self.syntax_only {
            return Ok(self.name_var(&format!("typeof {name}")));
        }
        let Some(table) = self.typeof_table else {
            return Err(self.error(
                "`typeof X` requires an enclosing inference scope — this position only supports \
                 alias-body type expressions"
                    .to_string(),
            ));
        };
        match table.get(name) {
            Some(ty) => Ok(ty.clone()),
            None => Err(self.error(format!(
                "`typeof {}`: '{}' is not a value in scope",
                name, name
            ))),
        }
    }

    /// Parse a string-literal type like `"circle"`. Supports basic escape
    /// sequences `\\`, `\"`, `\n`, `\t`. Other backslashed characters
    /// pass through as-is.
    fn parse_string_literal_type(&mut self) -> ParseResult<Type> {
        self.expect_char('"')?;
        let mut s = String::new();
        loop {
            match self.peek_char() {
                None => return Err(self.error("unterminated string literal type".to_string())),
                Some('"') => {
                    self.pos += 1;
                    return Ok(Type::Literal(LitValue::String(s)));
                }
                Some('\\') => {
                    self.pos += 1;
                    match self.peek_char() {
                        Some('"') => {
                            s.push('"');
                            self.pos += 1;
                        }
                        Some('\\') => {
                            s.push('\\');
                            self.pos += 1;
                        }
                        Some('n') => {
                            s.push('\n');
                            self.pos += 1;
                        }
                        Some('t') => {
                            s.push('\t');
                            self.pos += 1;
                        }
                        Some(c) => {
                            s.push(c);
                            self.pos += c.len_utf8();
                        }
                        None => {
                            return Err(self.error("dangling backslash in string literal".into()))
                        }
                    }
                }
                Some(c) => {
                    s.push(c);
                    self.pos += c.len_utf8();
                }
            }
        }
    }

    /// Parse a number-literal type like `42` or `-3.14`.
    fn parse_number_literal_type(&mut self) -> ParseResult<Type> {
        let start = self.pos;
        if self.peek_char() == Some('-') {
            self.pos += 1;
        }
        while matches!(self.peek_char(), Some('0'..='9')) {
            self.pos += 1;
        }
        if self.peek_char() == Some('.') {
            self.pos += 1;
            while matches!(self.peek_char(), Some('0'..='9')) {
                self.pos += 1;
            }
        }
        let text = &self.input[start..self.pos];
        let n: f64 = text
            .parse()
            .map_err(|_| self.error(format!("invalid number literal '{}'", text)))?;
        Ok(Type::Literal(LitValue::Number(n)))
    }

    /// Parse an object type like `{name: String, age: Number}`.
    fn parse_object_type(&mut self) -> ParseResult<Type> {
        self.expect_char('{')?;
        self.skip_whitespace();

        // An index signature, `{ [String]: V }` or `{ [key: String]: V }`:
        // a `Dict<V>`. (`{ [Symbol.iterator]: T, … }` is a record.)
        if self.peek_char() == Some('[') && !self.input[self.pos..].starts_with("[Symbol.iterator]")
        {
            self.pos += 1;
            self.skip_whitespace();
            let save = self.pos;
            if self.is_ident_start(self.peek_char()) {
                let _ = self.parse_ident()?;
                self.skip_whitespace();
                if self.peek_char() == Some(':') {
                    self.pos += 1;
                } else {
                    self.pos = save;
                }
            }
            self.skip_whitespace();
            let key = self.parse_type()?;
            if key != Type::String {
                return Err(self.error(
                    "an index signature's key is `String` (`{ [String]: V }`)".to_string(),
                ));
            }
            self.skip_whitespace();
            self.expect_char(']')?;
            self.skip_whitespace();
            self.expect_char(':')?;
            let value = self.parse_type()?;
            self.skip_whitespace();
            if self.peek_char() == Some(',') || self.peek_char() == Some(';') {
                self.pos += 1;
                self.skip_whitespace();
            }
            self.expect_char('}')?;
            return Ok(Type::Map(Box::new(value)));
        }

        let mut props: Vec<(String, crate::types::FieldEntry)> = Vec::new();

        // Object property types inherit the current allow_quantifiers context:
        // - At top level: { fn: <T>(x: T) => T } is valid Rank-1
        // - Inside function param: (obj: { fn: <T>(x: T) => T }) => X is Rank-2 and rejected

        if self.peek_char() != Some('}') {
            loop {
                self.skip_whitespace();
                // Keyless call signature `(args) => ret` inside a row
                // body is the type-level form for callable rows (TS
                // `interface Foo { (a): R }`). Parse the function type
                // and store the bare `Type::Func` under the reserved
                // CALLABLE_KEY sentinel. `parse_simple_type` returns
                // an auto-wrapped callable row (`Row{<CALL>: Func}`)
                // because top-level `(args) => ret` is a value type;
                // here we need just the inner Func, so we unwrap the
                // single CALLABLE_KEY field. See
                // `examples/fizzy/design.md` § "Callable rows" and
                // `crates/inty/src/types/mod.rs:CALLABLE_KEY`.
                if self.peek_char() == Some('(') {
                    let wrapped = self.parse_simple_type()?;
                    let inner_func = match wrapped {
                        Type::Row(row)
                            if row.props.len() == 1
                                && row.props.contains_key(&crate::types::PropName(
                                    crate::types::CALLABLE_KEY.to_string(),
                                )) =>
                        {
                            row.props
                                .into_iter()
                                .next()
                                .expect("contains_key just asserted")
                                .1
                                .ty
                        }
                        // The constructor invariant says `Type::simple_func`
                        // and friends always produce the wrapped form; if a
                        // future change relaxes that, fall back to using
                        // the type as-is so this arm doesn't silently
                        // misbehave.
                        other => other,
                    };
                    props.push((
                        crate::types::CALLABLE_KEY.to_string(),
                        crate::types::FieldEntry::pre(inner_func),
                    ));
                    self.skip_whitespace();
                    if self.peek_char() == Some('}') {
                        break;
                    }
                    if self.peek_char() == Some(',') || self.peek_char() == Some(';') {
                        self.pos += 1;
                    } else {
                        return Err(self.error(
                            "expected ',' or ';' between object-type properties".to_string(),
                        ));
                    }
                    self.skip_whitespace();
                    if self.peek_char() == Some('}') {
                        break;
                    }
                    continue;
                }
                // `proto` (a member of a class's prototype, which a spread
                // doesn't copy) and `readonly` (TypeScript's: no store)
                // say how the object holds the property.
                let mut proto = false;
                let mut readonly = false;
                loop {
                    let word = ["proto", "readonly"].into_iter().find(|w| {
                        self.input[self.pos..].starts_with(w)
                            && matches!(
                                self.input[self.pos + w.len()..].chars().next(),
                                Some(c) if c.is_whitespace()
                            )
                    });
                    match word {
                        Some("proto") => proto = true,
                        Some(_) => readonly = true,
                        None => break,
                    }
                    self.pos += word.map_or(0, str::len);
                    self.skip_whitespace();
                }
                // `[Symbol.iterator]: T`: what iterating the object gives.
                let name = if self.input[self.pos..].starts_with("[Symbol.iterator]") {
                    self.pos += "[Symbol.iterator]".len();
                    crate::types::ITER_KEY.to_string()
                } else {
                    self.parse_ident()?
                };
                self.skip_whitespace();
                // Optional property `x?: T` allocates a fresh presence
                // variable on the field (Remy '94) — the caller may
                // omit it without forcing T | Undefined into the type.
                // See README "Optional row fields" once phase 1d ships.
                let optional = if self.peek_char() == Some('?') {
                    self.pos += 1;
                    self.skip_whitespace();
                    true
                } else {
                    false
                };
                if self.peek_char() == Some('(') {
                    // TypeScript's method signature, `m(a: Number): T`,
                    // leaves its `this` implicit; inty's says it.
                    return Err(self.error(format!(
                        "a member is `{name}: (…) => T`; a method that reads `this` says what \
                         it is: `{name}: (this: T, …) => R`"
                    )));
                }
                self.expect_char(':')?;
                self.skip_whitespace();
                // Property types inherit the current allow_quantifiers context.
                // At top level, quantifiers are allowed: { fn: <T>(x: T) => T } is valid.
                // Inside function params, they're not: (obj: { fn: <T>(x: T) => T }) => X is Rank-2.
                let ty = self.parse_type()?;
                let mut entry = if optional {
                    let pvar = self.fresh_pvar();
                    crate::types::FieldEntry::optional(pvar, ty)
                } else {
                    crate::types::FieldEntry::pre(ty)
                };
                if proto {
                    entry.own = crate::types::Presence::Abs;
                }
                if readonly {
                    entry.writable = crate::types::Presence::Abs;
                }
                props.push((name, entry));

                self.skip_whitespace();
                if self.peek_char() == Some('}') {
                    break;
                }
                // Accept either `,` or `;` as separator — TS uses `;`,
                // inty traditionally uses `,`. Both are equivalent here.
                if self.peek_char() == Some(',') || self.peek_char() == Some(';') {
                    self.pos += 1;
                } else {
                    return Err(self
                        .error("expected ',' or ';' between object-type properties".to_string()));
                }
                self.skip_whitespace();
                // Trailing separator before `}` is allowed.
                if self.peek_char() == Some('}') {
                    break;
                }
            }
        }

        self.expect_char('}')?;

        Ok(Type::object_entries(props))
    }

    /// Convert an identifier to a type.
    fn ident_to_type(&mut self, ident: &str) -> ParseResult<Type> {
        // Where `ident` is written: errors about it point there, not
        // at what follows (an alias's argument list).
        let at = self.last_ident;
        // Unsupported TS constructs: rejected with a span-anchored
        // diagnostic that names the construct and the inty idiom
        // that replaces it.
        if let Some(suggestion) = unsupported_ts_alternative(ident) {
            return Err(self.error_at(
                at,
                format!("type '{}' is not supported in inty. {}", ident, suggestion),
            ));
        }

        match ident {
            "Number" | "number" => Ok(Type::Number),
            "String" | "string" => Ok(Type::String),
            "Boolean" | "boolean" => Ok(Type::Boolean),
            "Undefined" | "undefined" | "void" => Ok(Type::Undefined),
            "Null" | "null" => Ok(Type::Null),
            // `RegExp` is how the type prints (and the constructor's name).
            "Regex" | "RegExp" => Ok(Type::Regex),
            name if TypedArrayKind::from_name(name).is_some() => {
                Ok(Type::TypedArray(TypedArrayKind::from_name(name).unwrap()))
            }
            "never" => Ok(Type::never()),
            "true" => Ok(Type::lit_bool(true)),
            "false" => Ok(Type::lit_bool(false)),
            // `Dict<V>`: a plain object used as a string-keyed map.
            "Dict" => {
                self.skip_whitespace();
                if self.peek_char() != Some('<') {
                    return Err(self.error("expected '<V>' after 'Dict'".to_string()));
                }
                self.expect_char('<')?;
                self.skip_whitespace();
                let value = self.parse_type()?;
                self.skip_trailing_comma('>');
                self.expect_char('>')?;
                Ok(Type::Map(Box::new(value)))
            }
            "Promise" => {
                // `Promise<T>` — the inner type is required.
                self.skip_whitespace();
                if self.peek_char() != Some('<') {
                    return Err(self.error("expected '<T>' after 'Promise'".to_string()));
                }
                self.expect_char('<')?;
                self.skip_whitespace();
                let inner = self.parse_type()?;
                self.skip_trailing_comma('>');
                self.expect_char('>')?;
                Ok(Type::promise(inner))
            }
            _ => {
                // Alias application — `Foo` for a nullary alias or
                // `Foo<arg1, arg2, ...>` for a generic alias. A bare
                // identifier that *is* a registered alias must expand
                // (and arity-check), not silently degrade to a type
                // variable; otherwise a typo'd or unparameterised alias
                // would unify with anything.
                // A type parameter this annotation declares (`<T>`) is
                // that parameter, whatever alias of the same name is in
                // scope (an enclosing function's own `T`, see
                // `check_function_annotation`).
                // (A type parameter takes no arguments: `Pair<…>` is the
                // alias.)
                let applied = self.rest_starts_with_after_whitespace('<');
                if let (Some(&var_id), false) = (self.type_vars.get(ident), applied) {
                    return Ok(Type::flex(var_id));
                }
                if let Some(aliases) = self.aliases {
                    if let Some(def) = aliases.get(ident).cloned() {
                        if let Some(modules) = &def.ambiguous {
                            return Err(self.error_at(at, ambiguous_type(ident, modules)));
                        }
                        let saved_pos = self.pos;
                        self.skip_whitespace();
                        let has_arg_list = self.peek_char() == Some('<');

                        let mut args: Vec<Type> = Vec::new();
                        if has_arg_list {
                            self.expect_char('<')?;
                            self.skip_whitespace();
                            if self.peek_char() != Some('>') {
                                loop {
                                    self.skip_whitespace();
                                    let arg = self.parse_type()?;
                                    args.push(arg);
                                    self.skip_whitespace();
                                    if self.peek_char() == Some(',') {
                                        self.expect_char(',')?;
                                        // A trailing comma: `Foo<A, B,>`.
                                        self.skip_whitespace();
                                        if self.peek_char() == Some('>') {
                                            break;
                                        }
                                    } else {
                                        break;
                                    }
                                }
                            }
                            self.skip_whitespace();
                            self.expect_char('>')?;
                        } else {
                            // Restore position so the trailing context
                            // (e.g. `|`, `,`, `)`) is left for the
                            // caller's parser to consume.
                            self.pos = saved_pos;
                        }

                        if args.len() != def.params.len() && !def.open_arity {
                            return Err(self.error_at(at, arity_message(ident, &def, args.len())));
                        }

                        // Nominal alias: produce a branded reference
                        // `Type::Named(id, args)` rather than inlining
                        // the representation, so the type retains its
                        // identity through unification.
                        if let Some(id) = def.nominal_id {
                            return Ok(Type::Named(id, args));
                        }
                        // Recursive structural alias: a reference to its
                        // equi-recursive definition.
                        if let Some(id) = def.rec_id {
                            return Ok(Type::Named(id, args));
                        }

                        // Structural alias: capture-avoiding
                        // substitution — clone the body and replace each
                        // parameter var with the corresponding argument
                        // type. For a nullary alias the subst is empty
                        // and the body is returned as-is.
                        let mut subst: HashMap<u32, Type> =
                            HashMap::with_capacity_and_hasher(args.len(), Default::default());
                        for (p, a) in def.params.iter().zip(args.iter()) {
                            subst.insert(*p, a.clone());
                        }
                        return Ok(substitute_alias_body(&def.body, &subst, &mut || {
                            self.fresh_pvar()
                        }));
                    }
                }

                // Check if it's a known type variable (bound by an
                // enclosing `<T>` quantifier or by an alias's parameter
                // list — see `preset_var` and `parse_generic_type`).
                if self.syntax_only {
                    // An alias or class declared elsewhere may take type
                    // arguments (`Pair<Number>`, `Map<K, V,>`): kept, with
                    // the name, so that different arguments read
                    // differently.
                    let name = self.name_var(ident);
                    let saved = self.pos;
                    self.skip_whitespace();
                    if self.peek_char() != Some('<') {
                        self.pos = saved;
                        return Ok(name);
                    }
                    self.pos += 1;
                    let mut args = Vec::new();
                    loop {
                        self.skip_whitespace();
                        if self.peek_char() == Some('>') && !args.is_empty() {
                            break;
                        }
                        args.push(self.parse_type()?);
                        self.skip_whitespace();
                        if self.peek_char() == Some(',') {
                            self.pos += 1;
                        } else {
                            break;
                        }
                    }
                    self.skip_whitespace();
                    self.expect_char('>')?;
                    Ok(Type::Tuple(vec![name, Type::Tuple(args)]))
                } else if let Some(&var_id) = self.type_vars.get(ident) {
                    Ok(Type::flex(var_id))
                } else {
                    // TypeScript's name for a thenable. A record type for
                    // it would take neither a `Promise` nor a handle with
                    // other members, so it isn't declared: say what is
                    // awaited instead.
                    if ident == "PromiseLike" {
                        return Err(self.error_at(
                            at,
                            "unknown type 'PromiseLike' — inty has no type for \"anything \
                             awaitable\". Write `Promise<T>`, or, for a record awaited through \
                             its `then`, the record: `/** type Handle<T> = {then: <R>(ok: (T) \
                             => R) => Promise<R>, cancel: () => Undefined} */`"
                                .to_string(),
                        ));
                    }
                    // Unknown identifier: not a primitive, not an alias,
                    // not a quantifier-bound parameter. Reject rather
                    // than silently inventing a fresh existential, so
                    // typos like `Stirng` and forgotten quantifiers
                    // surface as errors at the annotation site.
                    Err(self.error_at(
                        at,
                        format!(
                            "unknown type '{0}' — declare it with `/** type {0} = ... */`, \
                         import it with `/** import type {{ {0} }} from \"./….js\" */`, or make it a type parameter: `/** function f<{0}>(x: {0}) => ... */` \
                         or `/** const f: <{0}>(x: {0}) => ... */`",
                            ident
                        ),
                    ))
                }
            }
        }
    }

    /// Parse an identifier.
    fn parse_ident(&mut self) -> ParseResult<String> {
        let start = self.pos;

        if !self.is_ident_start(self.peek_char()) {
            return Err(self.error("expected identifier".to_string()));
        }

        while self.is_ident_cont(self.peek_char()) {
            self.pos += 1;
        }
        self.last_ident = (start, self.pos);

        Ok(self.input[start..self.pos].to_string())
    }

    /// Check if a character can start an identifier.
    fn is_ident_start(&self, c: Option<char>) -> bool {
        matches!(c, Some('a'..='z' | 'A'..='Z' | '_'))
    }

    /// Check if a character can continue an identifier.
    fn is_ident_cont(&self, c: Option<char>) -> bool {
        matches!(c, Some('a'..='z' | 'A'..='Z' | '0'..='9' | '_'))
    }

    /// Skip whitespace.
    fn skip_whitespace(&mut self) {
        while matches!(self.peek_char(), Some(' ' | '\t' | '\n' | '\r')) {
            self.pos += 1;
        }
    }

    /// Peek at the current character.
    fn peek_char(&self) -> Option<char> {
        self.input[self.pos..].chars().next()
    }

    /// Peek at a character at an offset from current position.
    fn peek_char_at(&self, offset: usize) -> Option<char> {
        self.input[self.pos..].chars().nth(offset)
    }

    /// Get the current character.
    fn current_char(&self) -> Option<char> {
        self.peek_char()
    }

    /// Expect and consume a specific character.
    fn expect_char(&mut self, expected: char) -> ParseResult<()> {
        if self.peek_char() == Some(expected) {
            self.pos += expected.len_utf8();
            Ok(())
        } else {
            Err(self.error(format!(
                "expected '{}', found {:?}",
                expected,
                self.peek_char()
            )))
        }
    }

    /// Expect and consume a specific string.
    fn expect_str(&mut self, expected: &str) -> ParseResult<()> {
        if self.input[self.pos..].starts_with(expected) {
            self.pos += expected.len();
            Ok(())
        } else {
            Err(self.error(format!("expected '{}'", expected)))
        }
    }

    /// The end of the `<…>` quantifier at the current position: just past
    /// its matching `>` (not an arrow's).
    fn quantifier_end(&self) -> Option<usize> {
        let mut depth = 0usize;
        let mut prev = '\0';
        for (i, c) in self.input[self.pos..].char_indices() {
            match c {
                '<' => depth += 1,
                '>' if prev != '=' => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 {
                        return Some(self.pos + i + 1);
                    }
                }
                _ => {}
            }
            prev = c;
        }
        None
    }

    /// Skip whitespace and one `,` before `close`: a trailing comma.
    fn skip_trailing_comma(&mut self, close: char) {
        self.skip_whitespace();
        if self.peek_char() == Some(',') {
            let after = self.input[self.pos + 1..].trim_start();
            if after.starts_with(close) {
                self.pos += 1;
                self.skip_whitespace();
            }
        }
    }

    /// Create an error at the current position.
    fn error(&self, message: String) -> Box<TypeError> {
        Box::new(TypeError::TypeAnnotationParse {
            message,
            span: self.error_span(),
        })
    }

    /// Create an error about the input range `at`.
    fn error_at(&self, at: (usize, usize), message: String) -> Box<TypeError> {
        Box::new(TypeError::TypeAnnotationParse {
            message,
            span: self.span_of(at),
        })
    }

    /// The source span of the input range `at`; the whole annotation's
    /// when the input's place in the source isn't known.
    fn span_of(&self, (start, end): (usize, usize)) -> Span {
        let end = start + self.input[start..end].trim_end().len();
        match self.content_start {
            Some(base) if start < end => Span::new(base + start, base + end),
            _ => self.span,
        }
    }

    /// Where an error found at the current position is: the identifier
    /// just read, when the parser stopped right after it (`unknown type
    /// 'Numbr'`), else the next character (`expected ','`).
    fn error_span(&self) -> Span {
        let (start, end) = self.last_ident;
        if end == self.pos && start < end {
            return self.span_of((start, end));
        }
        let rest = &self.input[self.pos..];
        let at = self.pos + (rest.len() - rest.trim_start().len());
        match self.input[at..].chars().next() {
            Some(c) => self.span_of((at, at + c.len_utf8())),
            None => self.span,
        }
    }
}

/// Read a type annotation's syntax, without knowing what its names
/// mean: an unknown name (an alias declared elsewhere, a type parameter,
/// a typo) stands for a type variable, the same one each time it is
/// named. Two texts that give equal types say the same thing; a text
/// that fails isn't a type annotation at all. Used to tell an
/// annotation from prose, and by the annotation formatter to check a
/// rewrite.
pub fn parse_type_syntax(content: &str) -> Result<Type, String> {
    let mut parser = TypeParser::new(content, Span::default(), 0);
    parser.syntax_only = true;
    parser.parse().map_err(|e| e.to_string())
}

/// Parse a type annotation string.
///
/// Returns the parsed type, the variable-name map, and the next free
/// presence-variable ID consumed by the parser (so callers can bump
/// their own pvar source in lockstep — `x?: T` allocates one fresh
/// presence variable per optional field).
pub fn parse_type_annotation(
    content: &str,
    span: Span,
    start_var_id: u32,
) -> ParseResult<(Type, HashMap<String, u32>)> {
    let mut parser = TypeParser::new(content, span, start_var_id);
    let ty = parser.parse()?;
    Ok((ty, parser.type_vars.clone()))
}

/// Like [`parse_type_annotation`] but consults the supplied alias
/// env when it encounters `Foo<args>` for a user-defined alias.
pub fn parse_type_annotation_with_aliases(
    content: &str,
    span: Span,
    start_var_id: u32,
    aliases: &HashMap<String, AliasDef>,
) -> ParseResult<(Type, HashMap<String, u32>)> {
    let mut parser = TypeParser::with_aliases(content, span, start_var_id, aliases);
    let ty = parser.parse()?;
    Ok((ty, parser.type_vars.clone()))
}

/// As [`parse_type_annotation_with_pvars`], also returning the constraints
/// of a `<…> where C, … =>` prefix (for a declaration's scheme).
/// A parsed annotation: its type, its named type variables, the next free
/// variable id, and its constraints.
pub type ParsedAnnotation = (Type, HashMap<String, u32>, u32, Vec<TypePred>);

pub fn parse_type_annotation_with_preds(
    content: &str,
    span: Span,
    content_start: Option<usize>,
    start_var_id: u32,
    start_pvar_id: u32,
    aliases: &HashMap<String, AliasDef>,
) -> ParseResult<ParsedAnnotation> {
    let mut parser = TypeParser::with_aliases(content, span, start_var_id, aliases)
        .at_source_offset(content_start);
    parser.seed_pvar_id(start_pvar_id);
    let ty = parser.parse()?;
    Ok((
        ty,
        parser.type_vars.clone(),
        parser.next_pvar_id_value(),
        std::mem::take(&mut parser.preds),
    ))
}

/// As [`parse_type_annotation_with_aliases`] but also accepts a
/// pvar-id seed and returns the next free pvar id, so the caller can
/// keep its own pvar counter in sync with the parser's allocations.
pub fn parse_type_annotation_with_pvars(
    content: &str,
    span: Span,
    content_start: Option<usize>,
    start_var_id: u32,
    start_pvar_id: u32,
    aliases: &HashMap<String, AliasDef>,
) -> ParseResult<(Type, HashMap<String, u32>, u32)> {
    let mut parser = TypeParser::with_aliases(content, span, start_var_id, aliases)
        .at_source_offset(content_start);
    parser.seed_pvar_id(start_pvar_id);
    let ty = parser.parse()?;
    Ok((ty, parser.type_vars.clone(), parser.next_pvar_id_value()))
}

/// As [`parse_type_annotation_with_pvars`] but also installs a
/// [`TypeOfTable`] so the annotation can reference the surrounding
/// scope through `typeof Name`. The caller pre-instantiates each
/// `typeof` reference (allocating fresh IDs from its own counter,
/// which it advances accordingly before calling this function). The
/// table is consulted directly by the parser. Returns the parsed
/// type, the type-variable map, and the next free pvar id so the
/// caller can keep its pvar counter in sync.
pub fn parse_type_annotation_with_typeof(
    content: &str,
    span: Span,
    content_start: Option<usize>,
    start_var_id: u32,
    start_pvar_id: u32,
    aliases: &HashMap<String, AliasDef>,
    typeof_table: &TypeOfTable,
) -> ParseResult<(Type, HashMap<String, u32>, u32)> {
    let mut parser = TypeParser::with_aliases(content, span, start_var_id, aliases)
        .with_typeof(typeof_table)
        .at_source_offset(content_start);
    parser.seed_pvar_id(start_pvar_id);
    let ty = parser.parse()?;
    Ok((ty, parser.type_vars.clone(), parser.next_pvar_id_value()))
}

/// Map a rejected TS-style type name to a suggested inty
/// alternative. Returns `None` if the identifier isn't a known
/// TS-only construct — caller falls through to the regular type-
/// variable / alias-application paths.
fn unsupported_ts_alternative(ident: &str) -> Option<&'static str> {
    match ident {
        "any" => Some(
            "Help: use a concrete type, or a closed union of the values you actually accept.",
        ),
        "unknown" => Some(
            "Help: same as `any` — the parser cannot model an opaque \"any value\" without subtyping.",
        ),
        "Int" | "int" => Some(
            "Help: inty has one number type, `Number`, as JavaScript has; write `Number`. \
             (Whether a number is an integer is for a code generator to work out.)",
        ),
        // `never` is supported as the empty union; not rejected.
        _ => None,
    }
}

/// Set the `this` of a function type (or a callable row's call).
pub(crate) fn set_callable_this(ty: &mut Type, this: Type) {
    match ty {
        Type::Func { this_type, .. } => *this_type = Some(Box::new(this)),
        Type::Row(row) => {
            let key = crate::types::PropName(crate::types::CALLABLE_KEY.to_string());
            row.props.edit(|props| {
                if let Some(entry) = props.get_mut(&key) {
                    set_callable_this(&mut entry.ty, this);
                }
            });
        }
        _ => {}
    }
}

/// An alias applied: its body with each parameter replaced by its
/// argument (`subst`), and each presence variable of the body's own (an
/// optional field's, a field's `writable`/`own`) by a fresh one from
/// `fresh`, the same one wherever it occurs. Each use of an alias is then
/// a type of its own: one value of the alias having an optional field
/// doesn't make every other one have it. What an argument holds is the
/// argument's, left as it is. Other type variables are left alone —
/// alias parameters use the dedicated IDs the alias was registered with,
/// so collisions are impossible.
pub(crate) fn substitute_alias_body(
    ty: &Type,
    subst: &HashMap<u32, Type>,
    fresh: &mut dyn FnMut() -> crate::types::PVarName,
) -> Type {
    AliasCopy {
        subst,
        fresh,
        presences: HashMap::default(),
    }
    .ty(ty)
}

/// One application of an alias (see [`substitute_alias_body`]).
struct AliasCopy<'a> {
    subst: &'a HashMap<u32, Type>,
    fresh: &'a mut dyn FnMut() -> crate::types::PVarName,
    /// The body's presence variables met so far, and their fresh ones.
    presences: HashMap<crate::types::PVarName, crate::types::PVarName>,
}

impl AliasCopy<'_> {
    fn presence(&mut self, p: &crate::types::Presence) -> crate::types::Presence {
        use crate::types::Presence;
        match p {
            Presence::Var(v) if v.is_flex() => Presence::Var(
                self.presences
                    .entry(v.clone())
                    .or_insert_with(&mut *self.fresh)
                    .clone(),
            ),
            other => other.clone(),
        }
    }

    fn ty(&mut self, ty: &Type) -> Type {
        use crate::types::{FieldEntry, RowTail, RowType, TVarName};
        match ty {
            Type::Var(TVarName::Flex(id)) => match self.subst.get(id) {
                Some(replacement) => replacement.clone(),
                None => ty.clone(),
            },
            Type::Var(_) => ty.clone(),
            Type::Number
            | Type::String
            | Type::Boolean
            | Type::Undefined
            | Type::Null
            | Type::Regex
            | Type::NewTarget
            | Type::ArrowThis
            | Type::TypedArray(_)
            | Type::Literal(_)
            | Type::Error => ty.clone(),
            Type::Array(elem) => Type::array(self.ty(elem)),
            Type::Maybe(z, inner) => Type::Maybe(*z, Box::new(self.ty(inner))),
            Type::Map(value) => Type::Map(Box::new(self.ty(value))),
            Type::Promise(inner) => Type::promise(self.ty(inner)),
            Type::Tuple(elems) => Type::Tuple(elems.iter().map(|e| self.ty(e)).collect()),
            Type::Func {
                this_type,
                params,
                ret,
            } => Type::Func {
                this_type: this_type.as_ref().map(|t| Box::new(self.ty(t))),
                params: params
                    .iter()
                    .map(|p| crate::types::FuncParam {
                        presence: self.presence(&p.presence),
                        ty: self.ty(&p.ty),
                        name: p.name.clone(),
                    })
                    .collect(),
                ret: Box::new(self.ty(ret)),
            },
            Type::Union(members) => {
                let members: Vec<Type> = members.iter().map(|m| self.ty(m)).collect();
                Type::union(members)
            }
            Type::Row(row) => {
                let new_props: std::collections::BTreeMap<_, _> = row
                    .props
                    .iter()
                    .map(|(k, e)| {
                        let entry = FieldEntry {
                            presence: self.presence(&e.presence),
                            ty: self.ty(&e.ty),
                            writable: self.presence(&e.writable),
                            own: self.presence(&e.own),
                        };
                        (k.clone(), entry)
                    })
                    .collect();
                let new_tail = match &row.tail {
                    RowTail::Closed => RowTail::Closed,
                    RowTail::Open(v) => RowTail::Open(v.clone()),
                    RowTail::Recursive(id, args) => {
                        RowTail::Recursive(*id, args.iter().map(|a| self.ty(a)).collect())
                    }
                };
                Type::Row(RowType {
                    props: new_props.into(),
                    tail: new_tail,
                })
            }
            Type::Named(id, args) => Type::Named(*id, args.iter().map(|a| self.ty(a)).collect()),
            Type::Module(_) => ty.clone(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(s: &str) -> Type {
        parse_type_annotation(s, Span::new(0, s.len()), 1000)
            .unwrap()
            .0
    }

    #[test]
    fn test_parse_primitives() {
        assert_eq!(parse("Number"), Type::Number);
        assert_eq!(parse("String"), Type::String);
        assert_eq!(parse("Boolean"), Type::Boolean);
        assert_eq!(parse("undefined"), Type::Undefined);
        assert_eq!(parse("null"), Type::Null);
    }

    #[test]
    fn test_parse_array() {
        assert_eq!(parse("Number[]"), Type::array(Type::Number));
        assert_eq!(parse("String[][]"), Type::array(Type::array(Type::String)));
    }

    #[test]
    fn test_parse_simple_function() {
        let ty = parse("() => Number");
        assert_eq!(ty, Type::simple_func(vec![], Type::Number));
    }

    #[test]
    fn test_parse_function_with_params() {
        let ty = parse("(a: Number, b: String) => Boolean");
        assert_eq!(
            ty,
            Type::simple_func(vec![Type::Number, Type::String], Type::Boolean)
        );
    }

    #[test]
    fn test_parse_function_without_param_names() {
        let ty = parse("(Number, String) => Boolean");
        assert_eq!(
            ty,
            Type::simple_func(vec![Type::Number, Type::String], Type::Boolean)
        );
    }

    /// Shape B: `name?: T` allocates a fresh presence variable on
    /// that parameter so the formal accepts both a 1-arg and a
    /// 2-arg call.
    #[test]
    fn parses_optional_named_param() {
        let ty = parse("(start: Number, end?: Number) => String");
        // Drill into the callable row's `<CALL>` field to inspect
        // the bare Type::Func.
        let (_, params, ret) = ty.as_callable().expect("callable shape");
        assert_eq!(params.len(), 2);
        assert!(matches!(params[0].presence, crate::types::Presence::Pre));
        assert!(
            matches!(params[1].presence, crate::types::Presence::Var(_)),
            "second param should be presence-polymorphic, got {:?}",
            params[1].presence
        );
        assert_eq!(params[0].ty, Type::Number);
        assert_eq!(params[1].ty, Type::Number);
        assert_eq!(*ret, Type::String);
    }

    /// Without the `?`, params stay required even with names.
    #[test]
    fn parses_required_named_params() {
        let ty = parse("(start: Number, end: Number) => String");
        let (_, params, _) = ty.as_callable().expect("callable shape");
        assert!(matches!(params[0].presence, crate::types::Presence::Pre));
        assert!(matches!(params[1].presence, crate::types::Presence::Pre));
    }

    /// Optional-then-required is rejected at parse time via the
    /// dedicated `OptionalParameterFollowedByRequired` variant —
    /// matches TypeScript ts(1016). Tests both the leading-
    /// optional case and the optional-in-the-middle case.
    #[test]
    fn rejects_required_after_optional() {
        let src = "(a?: Number, b: Number) => String";
        let err = parse_type_annotation(src, Span::new(0, src.len()), 1000).unwrap_err();
        match *err {
            crate::error::TypeError::OptionalParameterFollowedByRequired {
                optional_idx,
                required_idx,
                ..
            } => {
                assert_eq!(optional_idx, 0);
                assert_eq!(required_idx, 1);
            }
            other => panic!(
                "expected OptionalParameterFollowedByRequired, got: {:?}",
                other
            ),
        }
    }

    /// `(T) => R` is only ever a function type, so an error inside it
    /// is the function's: an unknown type in its parameters or result
    /// is named, not misreported as the grouped reading's stray `=>`.
    #[test]
    fn unknown_type_in_a_function_type_is_named() {
        for src in [
            "(String) => Item",
            "(String) => Promise<Item[]>",
            "{ source: (String) => Item }",
            "(Item) => Number",
            "(\")\") => Item",
        ] {
            let err = parse_type_annotation(src, Span::new(0, src.len()), 1000).unwrap_err();
            assert!(
                err.to_string().contains("unknown type 'Item'"),
                "{src}: {err}"
            );
        }
    }

    #[test]
    fn rejects_required_after_optional_middle() {
        let src = "(a: Number, b?: Number, c: Number) => String";
        let err = parse_type_annotation(src, Span::new(0, src.len()), 1000).unwrap_err();
        match *err {
            crate::error::TypeError::OptionalParameterFollowedByRequired {
                optional_idx,
                required_idx,
                ..
            } => {
                assert_eq!(optional_idx, 1);
                assert_eq!(required_idx, 2);
            }
            other => panic!(
                "expected OptionalParameterFollowedByRequired, got: {:?}",
                other
            ),
        }
    }

    /// Multiple trailing optionals are fine — the canonical case
    /// for stdlib decls like `replace(pattern, replacement, limit?)`.
    #[test]
    fn accepts_multiple_trailing_optionals() {
        let ty = parse("(a: Number, b?: Number, c?: Number) => String");
        let (_, params, _) = ty.as_callable().expect("callable shape");
        assert!(matches!(params[0].presence, crate::types::Presence::Pre));
        assert!(matches!(params[1].presence, crate::types::Presence::Var(_)));
        assert!(matches!(params[2].presence, crate::types::Presence::Var(_)));
    }

    #[test]
    fn test_parse_generic_function() {
        let (ty, vars) = parse_type_annotation("<T>(x: T) => T", Span::new(0, 14), 1000).unwrap();
        let t_id = vars["T"];
        assert_eq!(
            ty,
            Type::simple_func(vec![Type::flex(t_id)], Type::flex(t_id))
        );
    }

    #[test]
    fn test_parse_object_type() {
        let ty = parse("{name: String, age: Number}");
        match ty {
            Type::Row(row) => {
                assert_eq!(row.props.len(), 2);
            }
            _ => panic!("expected row type"),
        }
    }

    #[test]
    fn test_parse_nested_function() {
        let ty = parse("(f: (x: Number) => String) => Boolean");
        // Top-level `(args) => ret` parses as a callable row.
        let (_, params, ret) = ty.as_callable().expect("expected callable type");
        assert_eq!(params.len(), 1);
        assert!(
            params[0].ty.as_callable().is_some(),
            "nested function param should also be callable"
        );
        assert_eq!(*ret, Type::Boolean);
    }

    #[test]
    fn test_rank1_restriction_in_param() {
        // Higher-rank type: <A>(f: <T>(x: T) => T, a: A) => A
        // This should fail because <T> is nested inside a parameter
        let result =
            parse_type_annotation("<A>(f: <T>(x: T) => T, a: A) => A", Span::new(0, 33), 1000);
        match result {
            Err(e) if matches!(*e, TypeError::Rank1Restriction { .. }) => {} // Expected
            Err(e) => panic!("Expected Rank1Restriction error, got: {:?}", e),
            Ok(_) => panic!("Should reject higher-rank type in parameter position"),
        }
    }

    #[test]
    fn test_rank1_restriction_in_return() {
        // Higher-rank type in return position: (x: Number) => <T>(y: T) => T
        // This should also fail
        let result = parse_type_annotation("(x: Number) => <T>(y: T) => T", Span::new(0, 29), 1000);
        match result {
            Err(e) if matches!(*e, TypeError::Rank1Restriction { .. }) => {} // Expected
            Err(e) => panic!("Expected Rank1Restriction error, got: {:?}", e),
            Ok(_) => panic!("Should reject higher-rank type in return position"),
        }
    }

    #[test]
    fn test_rank1_allowed_in_object_at_top_level() {
        // Polymorphic function in object property at TOP LEVEL: { fn: <T>(x: T) => T }
        // This IS allowed because the quantifier is at the top level of the type.
        let result = parse_type_annotation("{ fn: <T>(x: T) => T }", Span::new(0, 22), 1000);
        assert!(
            result.is_ok(),
            "Should allow polymorphic function in object property at top level"
        );
    }

    #[test]
    fn test_rank1_rejected_in_object_param() {
        // Polymorphic function in object property INSIDE FUNCTION PARAM:
        // (obj: { fn: <T>(x: T) => T }) => Number
        // This is Rank-2 and should be rejected.
        let input = "(obj: { fn: <T>(x: T) => T }) => Number";
        let result = parse_type_annotation(input, Span::new(0, input.len()), 1000);
        match result {
            Err(e) if matches!(*e, TypeError::Rank1Restriction { .. }) => {} // Expected
            Err(e) => panic!("Expected Rank1Restriction error, got: {:?}", e),
            Ok(_) => panic!("Should reject polymorphic object property in function parameter"),
        }
    }

    #[test]
    fn test_rank1_allowed_at_top_level() {
        // Rank-1 polymorphic function: <T>(x: T) => T
        // This should succeed
        let result = parse_type_annotation("<T>(x: T) => T", Span::new(0, 14), 1000);
        assert!(result.is_ok(), "Should allow type parameters at top level");
    }

    #[test]
    fn test_rank1_multiple_params() {
        // Multiple type parameters: <A, B>(f: (a: A) => B, x: A) => B
        // This should succeed - type params at top level, no nested quantifiers
        let result =
            parse_type_annotation("<A, B>(f: (a: A) => B, x: A) => B", Span::new(0, 33), 1000);
        assert!(
            result.is_ok(),
            "Should allow multiple type parameters at top level"
        );
    }

    #[test]
    fn test_parse_array_of_functions() {
        let ty = parse("((x: Number) => String)[]");
        match ty {
            Type::Array(elem) => {
                assert!(
                    elem.as_callable().is_some(),
                    "element should be a callable type (Row{{<CALL>: …}})"
                );
            }
            _ => panic!("expected array type"),
        }
    }

    /// Check if two types are structurally equal, ignoring type variable IDs.
    /// Returns a mapping of variable IDs if equal, None if not.
    fn types_structurally_equal(
        t1: &Type,
        t2: &Type,
        var_map: &mut crate::fxhash::HashMap<u32, u32>,
    ) -> bool {
        use crate::types::TVarName;

        match (t1, t2) {
            (Type::Number, Type::Number) => true,
            (Type::String, Type::String) => true,
            (Type::Boolean, Type::Boolean) => true,
            (Type::Undefined, Type::Undefined) => true,
            (Type::Null, Type::Null) => true,
            (Type::Regex, Type::Regex) => true,
            (Type::TypedArray(a), Type::TypedArray(b)) => a == b,

            (Type::Var(TVarName::Flex(id1)), Type::Var(TVarName::Flex(id2))) => {
                if let Some(&mapped) = var_map.get(id1) {
                    mapped == *id2
                } else {
                    var_map.insert(*id1, *id2);
                    true
                }
            }

            (Type::Array(e1), Type::Array(e2)) => types_structurally_equal(e1, e2, var_map),

            (Type::Promise(i1), Type::Promise(i2)) => types_structurally_equal(i1, i2, var_map),

            (Type::Map(v1), Type::Map(v2)) => types_structurally_equal(v1, v2, var_map),

            (
                Type::Func {
                    this_type: t1,
                    params: p1,
                    ret: r1,
                },
                Type::Func {
                    this_type: t2,
                    params: p2,
                    ret: r2,
                },
            ) => {
                if p1.len() != p2.len() {
                    return false;
                }
                // Compare this_type (both None, or both Some with equal types)
                let this_eq = match (t1, t2) {
                    (None, None) => true,
                    (Some(a), Some(b)) => types_structurally_equal(a, b, var_map),
                    _ => false,
                };
                this_eq
                    && p1.iter().zip(p2.iter()).all(|(a, b)| {
                        a.presence == b.presence && types_structurally_equal(&a.ty, &b.ty, var_map)
                    })
                    && types_structurally_equal(r1, r2, var_map)
            }

            (Type::Row(r1), Type::Row(r2)) => {
                if r1.props.len() != r2.props.len() {
                    return false;
                }
                r1.props
                    .iter()
                    .zip(r2.props.iter())
                    .all(|((k1, e1), (k2, e2))| {
                        k1 == k2 && types_structurally_equal(&e1.ty, &e2.ty, var_map)
                    })
            }

            _ => false,
        }
    }

    fn assert_round_trip(ty: &Type) {
        let printed = ty.to_string();
        let parsed = parse(&printed);
        let mut var_map = crate::fxhash::HashMap::default();
        assert!(
            types_structurally_equal(ty, &parsed, &mut var_map),
            "Round-trip failed:\nOriginal: {:?}\nPrinted: {}\nParsed: {:?}",
            ty,
            printed,
            parsed
        );
    }

    #[test]
    fn test_round_trip_primitives() {
        assert_round_trip(&Type::Number);
        assert_round_trip(&Type::String);
        assert_round_trip(&Type::Boolean);
        assert_round_trip(&Type::Undefined);
        assert_round_trip(&Type::Null);
    }

    #[test]
    fn test_round_trip_arrays() {
        assert_round_trip(&Type::array(Type::Number));
        assert_round_trip(&Type::array(Type::array(Type::String)));
        assert_round_trip(&Type::array(Type::simple_func(
            vec![Type::Number],
            Type::String,
        )));
    }

    #[test]
    fn test_round_trip_functions() {
        assert_round_trip(&Type::simple_func(vec![], Type::Number));
        assert_round_trip(&Type::simple_func(vec![Type::Number], Type::String));
        assert_round_trip(&Type::simple_func(
            vec![Type::Number, Type::String],
            Type::Boolean,
        ));
        // Nested function
        assert_round_trip(&Type::simple_func(
            vec![Type::simple_func(vec![Type::Number], Type::String)],
            Type::Boolean,
        ));
    }

    #[test]
    fn test_round_trip_objects() {
        assert_round_trip(&Type::object([("x", Type::Number)]));
        assert_round_trip(&Type::object([
            ("name", Type::String),
            ("age", Type::Number),
        ]));
    }
}

#[cfg(test)]
mod proptests {
    use super::*;
    use proptest::prelude::*;

    /// Generate arbitrary types for property testing.
    fn arb_type() -> impl Strategy<Value = Type> {
        let leaf = prop_oneof![
            Just(Type::Number),
            Just(Type::String),
            Just(Type::Boolean),
            Just(Type::Undefined),
            Just(Type::Null),
        ];

        leaf.prop_recursive(
            3,  // depth
            64, // max nodes
            10, // items per collection
            |inner| {
                prop_oneof![
                    // Arrays
                    inner.clone().prop_map(Type::array),
                    // Simple functions (no this type)
                    (prop::collection::vec(inner.clone(), 0..3), inner.clone())
                        .prop_map(|(params, ret)| Type::simple_func(params, ret)),
                    // Objects with string keys
                    prop::collection::vec(("[a-z]{1,4}", inner.clone()), 0..3)
                        .prop_map(Type::object),
                ]
            },
        )
    }

    /// Check structural equality (ignoring type variable IDs).
    fn types_equal(t1: &Type, t2: &Type) -> bool {
        let mut var_map = crate::fxhash::HashMap::default();
        types_structurally_equal(t1, t2, &mut var_map)
    }

    /// Check if two types are structurally equal, ignoring type variable IDs.
    fn types_structurally_equal(
        t1: &Type,
        t2: &Type,
        var_map: &mut crate::fxhash::HashMap<u32, u32>,
    ) -> bool {
        use crate::types::TVarName;

        match (t1, t2) {
            (Type::Number, Type::Number) => true,
            (Type::String, Type::String) => true,
            (Type::Boolean, Type::Boolean) => true,
            (Type::Undefined, Type::Undefined) => true,
            (Type::Null, Type::Null) => true,
            (Type::Regex, Type::Regex) => true,
            (Type::TypedArray(a), Type::TypedArray(b)) => a == b,

            (Type::Var(TVarName::Flex(id1)), Type::Var(TVarName::Flex(id2))) => {
                if let Some(&mapped) = var_map.get(id1) {
                    mapped == *id2
                } else {
                    var_map.insert(*id1, *id2);
                    true
                }
            }

            (Type::Array(e1), Type::Array(e2)) => types_structurally_equal(e1, e2, var_map),

            (Type::Promise(i1), Type::Promise(i2)) => types_structurally_equal(i1, i2, var_map),

            (Type::Map(v1), Type::Map(v2)) => types_structurally_equal(v1, v2, var_map),

            (
                Type::Func {
                    this_type: t1,
                    params: p1,
                    ret: r1,
                },
                Type::Func {
                    this_type: t2,
                    params: p2,
                    ret: r2,
                },
            ) => {
                if p1.len() != p2.len() {
                    return false;
                }
                // Compare this_type (both None, or both Some with equal types)
                let this_eq = match (t1, t2) {
                    (None, None) => true,
                    (Some(a), Some(b)) => types_structurally_equal(a, b, var_map),
                    _ => false,
                };
                this_eq
                    && p1.iter().zip(p2.iter()).all(|(a, b)| {
                        a.presence == b.presence && types_structurally_equal(&a.ty, &b.ty, var_map)
                    })
                    && types_structurally_equal(r1, r2, var_map)
            }

            (Type::Row(r1), Type::Row(r2)) => {
                if r1.props.len() != r2.props.len() {
                    return false;
                }
                r1.props
                    .iter()
                    .zip(r2.props.iter())
                    .all(|((k1, e1), (k2, e2))| {
                        k1 == k2 && types_structurally_equal(&e1.ty, &e2.ty, var_map)
                    })
            }

            _ => false,
        }
    }

    proptest! {
        #[test]
        fn prop_round_trip(ty in arb_type()) {
            let printed = ty.to_string();
            let parsed = parse_type_annotation(&printed, Span::new(0, printed.len()), 1000);

            match parsed {
                Ok((parsed_ty, _)) => {
                    prop_assert!(
                        types_equal(&ty, &parsed_ty),
                        "Round-trip failed:\nOriginal: {:?}\nPrinted: {}\nParsed: {:?}",
                        ty,
                        printed,
                        parsed_ty
                    );
                }
                Err(e) => {
                    prop_assert!(false, "Parse failed for '{}': {:?}", printed, e);
                }
            }
        }
    }
}

/// A reference to `name` with `given` type arguments where `def` takes
/// another number. A class takes one for each type its constructor and
/// methods leave generic (`class Base { constructor(n) { this.n = n; } }`
/// is `Base<T>`), which it doesn't declare, so the message says where
/// they come from and how to write them.
fn arity_message(name: &str, def: &AliasDef, given: usize) -> String {
    let want = def.params.len();
    if !def.class {
        let s = if want == 1 { "" } else { "s" };
        return format!("type '{name}' takes {want} type argument{s}, got {given}");
    }
    // Where each parameter occurs: a field's type (fields first, by
    // name), else a method's (its receiver or result).
    let mut fields: Vec<&str> = Vec::new();
    let mut methods: Vec<(&str, usize)> = Vec::new();
    // Recorded when the class was branded, where its type is written out
    // whole: a parameter there only through a binding (a method's
    // receiver) is found too.
    if def.param_places.len() == want {
        for (prop, method) in def.param_places.iter().flatten() {
            if !method {
                fields.push(prop);
            } else if let Some(m) = methods.iter_mut().find(|m| m.0 == prop) {
                m.1 += 1;
            } else {
                methods.push((prop, 1));
            }
        }
    } else if let Type::Row(row) = &def.body {
        let mut props: Vec<(bool, &str, &Type)> = row
            .props
            .iter()
            .map(|(k, e)| (is_method(&e.ty), k.0.as_str(), &e.ty))
            .collect();
        props.sort_by_key(|&(method, name, _)| (method, name));
        for p in &def.params {
            let Some(&(method, prop, _)) = props
                .iter()
                .find(|(_, _, ty)| ty.free_vars().iter().any(|v| v.id() == *p))
            else {
                continue;
            };
            if !method {
                fields.push(prop);
            } else if let Some(m) = methods.iter_mut().find(|m| m.0 == prop) {
                m.1 += 1;
            } else {
                methods.push((prop, 1));
            }
        }
    }
    let mut sources: Vec<String> = fields
        .iter()
        .map(|f| format!("the type of field '{f}'"))
        .collect();
    sources.extend(methods.iter().map(|(m, n)| match n {
        1 => format!("a type in method '{m}'"),
        n => format!("{n} types in method '{m}'"),
    }));
    let letters: Vec<String> = (0..want)
        .map(|i| {
            let c = (b'A' + (i % 26) as u8) as char;
            if i < 26 {
                c.to_string()
            } else {
                format!("{c}{}", i / 26)
            }
        })
        .collect();
    let list = letters.join(", ");
    // When every argument is a field's type, it can be the type itself.
    let field_hint = if methods.is_empty() && fields.len() == want {
        let example = vec!["Number"; want].join(", ");
        format!(
            ", or the field type{} (`{name}<{example}>`)",
            if want == 1 { "" } else { "s" }
        )
    } else {
        String::new()
    };
    let sources = if sources.is_empty() {
        "types its constructor and methods leave generic".to_string()
    } else {
        sources.join(", ")
    };
    let (s, write) = if want == 1 {
        ("", "it as a type parameter")
    } else {
        ("s", "them as type parameters")
    };
    format!(
        "class '{name}' takes {want} type argument{s} ({sources}), got {given}: \
         write {write}, `/** function f<{list}>(x: {name}<{list}>) => … */`{field_hint}"
    )
}

fn is_method(ty: &Type) -> bool {
    match ty {
        Type::Func { .. } => true,
        Type::Row(row) => row.props.keys().any(crate::types::is_callable_key),
        _ => false,
    }
}
