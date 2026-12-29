//! Parser module for mquickjs JavaScript source code.

mod class_fields;
#[cfg(test)]
mod proptests;

use crate::ast::*;
use crate::error::{ParseError, Result};
use crate::frontends::javascript::lexer::Token;
use crate::span::{Span, Spanned};

/// Parser-internal destructuring pattern. Not part of the public AST —
/// every pattern is immediately lowered to ordinary declarators via
/// [`Parser::desugar_pattern`] before any other code sees it.
#[derive(Debug, Clone)]
enum Pattern {
    Ident(String, Span),
    /// `{source: sub_pattern, ..., ...rest}`. Shorthand `{a}` stores
    /// `("a", Pattern::Ident("a"))`. The third tuple element holds
    /// the optional rest binding's name and span.
    Object(Vec<(String, Pattern, Span)>, Option<(String, Span)>, Span),
    /// `[sub_pattern, sub_pattern, ..., ...rest]`. The middle tuple
    /// holds the optional rest binding's name and span.
    Array(Vec<Pattern>, Option<(String, Span)>, Span),
    /// `<pattern> = default`: the default replaces an `undefined` value.
    /// The span covers the whole `<pattern> = default` text.
    Default(Box<Pattern>, Box<Expr>, Span),
    /// An array pattern's hole (`[a, , c]`): that element binds nothing.
    Hole,
    /// A place in an object or an array (`o.x`, `xs[i]`), which only a
    /// destructuring assignment stores to, not a declaration.
    Place(Box<Expr>),
}

impl Pattern {
    fn has_place(&self) -> bool {
        match self {
            Pattern::Place(_) => true,
            Pattern::Default(inner, ..) => inner.has_place(),
            Pattern::Object(entries, ..) => entries.iter().any(|(_, p, _)| p.has_place()),
            Pattern::Array(elements, ..) => elements.iter().any(Pattern::has_place),
            Pattern::Ident(..) | Pattern::Hole => false,
        }
    }
}

/// Where a name the desugaring makes for a pattern's value with a default
/// is declared: just before the default. (At the pattern's own start, its
/// type would be recorded as that of the name bound there.)
fn before(default: &Expr) -> Span {
    let at = default.span().start;
    Span::new(at.saturating_sub(1), at)
}

/// `source === undefined ? default : source`: what a destructuring
/// default means. `source` is always a read of a synthesised temp (a
/// property or an index), so reading it twice is safe. The new nodes get
/// source ranges of their own (types are recorded by range): the whole
/// `x = d` for the conditional, `x = ` for the test.
fn with_default(source: Expr, default: &Expr, span: Span) -> Expr {
    let test_span = Span::new(span.start, default.span().start);
    Expr::Conditional {
        test: Box::new(Expr::Binary {
            op: BinOp::EqEqEq,
            left: Box::new(source.clone()),
            right: Box::new(Expr::Lit {
                value: Literal::Undefined,
                span: test_span,
            }),
            span: test_span,
        }),
        consequent: Box::new(default.clone()),
        alternate: Box::new(source),
        span,
    }
}

/// The name of a member [`Parser::parse_static_member`] gave.
fn static_name(member: &PropDef) -> &str {
    match member {
        PropDef::Method {
            key: PropKey::Ident(name),
            ..
        }
        | PropDef::Getter {
            key: PropKey::Ident(name),
            ..
        } => name,
        _ => unreachable!("a static method or getter, named"),
    }
}

/// Whether a class can be declared by the name `n`, a property's or a
/// variable's: not a word JavaScript keeps, nor a private member's.
fn declarable(n: &str) -> bool {
    let word = !n.starts_with(|c: char| c.is_ascii_digit())
        && !n.is_empty()
        && n.chars()
            .all(|c| c.is_alphanumeric() || c == '_' || c == '$');
    #[rustfmt::skip]
    let kept = [
        "arguments", "async", "await", "break", "case", "catch", "class", "const", "continue",
        "debugger", "default", "delete", "do", "else", "enum", "eval", "export", "extends",
        "false", "finally", "for", "function", "get", "if", "implements", "import", "in",
        "Infinity", "instanceof", "interface", "let", "NaN", "new", "null", "of", "package",
        "private", "protected", "public", "return", "set", "static", "super", "switch", "this",
        "throw", "true", "try", "typeof", "undefined", "var", "void", "while", "with", "yield",
    ];
    word && !kept.contains(&n)
}

/// Declare, in a class's factory, the locals through which arrow functions
/// read the fields `scope` says they do (see
/// [`crate::types::SHARED_FIELD`]), and make them the instance's own.
fn share_fields(
    scope: &mut class_fields::Scope,
    last: &mut crate::fxhash::HashMap<String, PropDef>,
    annotations: &crate::fxhash::HashMap<String, TypeAnnotation>,
    body: &mut Vec<Stmt>,
) {
    for field in scope.shared.take() {
        let Some(PropDef::Property { value, span, .. }) = last.get_mut(&field) else {
            unreachable!("a field set to a value");
        };
        // Shared already: its value is the shared one.
        if matches!(value, Expr::Member { .. }) {
            continue;
        }
        let at = *span;
        let own = std::mem::replace(value, class_fields::shared_field(&field, at));
        let object = Expr::Object {
            properties: vec![PropDef::Property {
                key: PropKey::Ident(field.clone()),
                value: own,
                type_annotation: annotations.get(&field).cloned(),
                type_ast: None,
                span: at,
            }],
            span: at,
        };
        // Zero-width: no position in the source is this local.
        let end = Span::new(at.end, at.end);
        body.push(Stmt::Var {
            kind: VarKind::Const,
            declarations: vec![VarDeclarator {
                name: class_fields::shared_local(&field),
                init: Some(object),
                type_annotation: None,
                type_ast: None,
                kind: VarKind::Const,
                span: end,
            }],
            span: end,
        });
    }
}

/// The parser for mquickjs source code.
pub struct Parser {
    tokens: Vec<Spanned<Token>>,
    pos: usize,
    /// Type annotations extracted by the lexer
    type_annotations: Vec<TypeAnnotation>,
    annotation_pos: usize,
    /// Whether to disallow 'in' as a binary operator (for for-loop init)
    no_in: bool,
    /// Counter for synthesised temp names (used when desugaring
    /// destructuring patterns into a sequence of simple declarators).
    temp_counter: usize,
    /// The source's names that start with `$`, which the parser's own (as
    /// `$field$0`) mustn't be.
    dollar_names: crate::fxhash::HashSet<String>,
    /// Where the expression of the statement being parsed starts, past its
    /// parentheses (a token's index).
    statement_start: Option<usize>,
    /// The pattern there, when it stores to places (`[o.x] = e`).
    places_at_start: Option<Span>,
    /// How many enclosing `async` functions we're currently inside of.
    /// `await` is legal only when this is > 0.
    async_depth: usize,
    /// Set by the `async function` parser arm before it hands off to the
    /// generic function-declaration / function-expression parser; read
    /// (and immediately cleared) by that parser to decide whether the
    /// body it's about to read should start in an async context.
    next_fn_is_async: bool,
    /// One-shot, as `next_fn_is_async`: the function whose body is
    /// parsed next is a generator (`function*`, `*m() {}`), in which
    /// `yield` is an operator.
    next_fn_is_generator: bool,
    /// Whether the body being parsed is a generator's own (not a
    /// function's nested in it): `yield` is an operator there.
    in_generator: bool,
    /// Where each `/** this.x: T */` annotation a constructor's
    /// `this.x = …` line took starts: any other is reported (see
    /// [`Self::parse_program`]).
    this_annotations_used: crate::fxhash::HashSet<usize>,
    /// Lexical depth of `class { … }` bodies we're currently inside.
    /// Private identifiers (`#name`) can only be referenced when this
    /// is > 0; outside any class body, `#name` is a parse error
    /// (matching ECMA-262's syntactic restriction). Nested function
    /// expressions inside a class method don't reset the depth —
    /// `this.#x` from inside a callback that's still inside the class
    /// body is legal.
    class_depth: usize,
    /// Parsing the constructor of a class that extends a base: `super(…)`
    /// is read there (see `crate::types::EXTEND_BASE`).
    in_derived_ctor: bool,
    /// Names of `class` declarations lowered to factory functions, in
    /// declaration order. Surfaced on `Program::class_brands` so inference
    /// brands each class's instance row nominally — two structurally
    /// identical classes are then distinct types (JS classes are nominal
    /// by default, matching `new`/`instanceof` semantics).
    class_brands: Vec<String>,
    /// The modules `import("x")` loads, each with its call's span: a
    /// namespace import of each is added to the top of the program (see
    /// `crate::types::DYNAMIC_IMPORT`).
    dynamic_imports: Vec<(String, Span)>,
    /// The spans of the factory functions `class` declarations lowered to
    /// (`Program::class_decls`).
    class_decls: Vec<Span>,
    /// The declarations of the class expressions read so far in the
    /// statement being parsed: they go before it (see
    /// [`Self::parse_class_expression`]).
    class_expressions: Vec<Stmt>,
    /// Why a class expression isn't taken here, if it isn't.
    no_class_expression: Option<&'static str>,
    /// What the value starting at a token (its index) is stored as
    /// (`o.NAME = class { … }`): the name of an anonymous class there.
    value_name: Option<(usize, String)>,
    /// The names taken for class expressions.
    class_expression_names: crate::fxhash::HashSet<String>,
    /// Whether TypeScript-only syntax was taken (`Program::typescript_syntax`).
    typescript_syntax: bool,
    /// Original source text. Used to slice byte ranges out of the source
    /// when we need to reconstruct content the lexer didn't capture as a
    /// JSDoc annotation — currently only TS-style `field: T` annotations
    /// in class-body field declarations. Empty when the parser is
    /// constructed without a source (legacy callers in tests).
    source: String,
    /// What the token spans were shifted by (see [`parse_at`]): a span's
    /// offset into `source` is `span - base`.
    base: usize,
}

impl Parser {
    pub fn new(tokens: Vec<Spanned<Token>>, type_annotations: Vec<TypeAnnotation>) -> Self {
        Self::with_source(tokens, type_annotations, String::new())
    }

    pub fn with_source(
        tokens: Vec<Spanned<Token>>,
        type_annotations: Vec<TypeAnnotation>,
        source: String,
    ) -> Self {
        let dollar_names = tokens
            .iter()
            .filter_map(|t| match &t.value {
                Token::Ident(n) if n.starts_with('$') => Some(n.clone()),
                _ => None,
            })
            .collect();
        Self {
            tokens,
            pos: 0,
            type_annotations,
            annotation_pos: 0,
            no_in: false,
            temp_counter: 0,
            dollar_names,
            statement_start: None,
            places_at_start: None,
            async_depth: 0,
            next_fn_is_async: false,
            next_fn_is_generator: false,
            in_generator: false,
            this_annotations_used: crate::fxhash::HashSet::default(),
            class_depth: 0,
            in_derived_ctor: false,
            class_brands: Vec::new(),
            dynamic_imports: Vec::new(),
            class_decls: Vec::new(),
            class_expressions: Vec::new(),
            no_class_expression: None,
            value_name: None,
            class_expression_names: crate::fxhash::HashSet::default(),
            typescript_syntax: false,
            source,
            base: 0,
        }
    }

    fn fresh_temp_name(&mut self) -> String {
        let n = self.temp_counter;
        self.temp_counter += 1;
        format!("$destr${}", n)
    }

    /// Lower a private identifier `#name` to its on-the-row sentinel
    /// key. The key starts with `\x02` (a control character that JS
    /// source can't tokenise), so external code cannot reach the
    /// field via member access. Same trick the callable-row design
    /// uses for `<CALL>` (`\x01call\x01`). See
    /// `examples/fizzy/design.md` § "Private fields".
    ///
    /// Cross-instance access (`other.#name` from inside a method)
    /// works because the same lowering is applied at the access site
    /// and the storage site, so both refer to the same sentinel
    /// property. Cross-class collisions (two unrelated classes both
    /// using `#x`) are accepted as a pragmatic trade-off — the
    /// alternative (per-class sentinel suffix) requires threading a
    /// "current class" context through the parser and the actual
    /// collision rate in real code is negligible.
    fn private_name(name: &str) -> String {
        format!("\x02priv:{}\x02", name)
    }

    /// Parse an expression with 'in' disallowed as a binary operator
    fn parse_expression_no_in(&mut self) -> Result<Expr> {
        let old = self.no_in;
        self.no_in = true;
        let result = self.parse_expression();
        self.no_in = old;
        result
    }

    /// Parse the entire program
    pub fn parse_program(&mut self) -> Result<Program> {
        let start = self.current_span().start;
        let mut statements = Vec::new();

        while !self.is_at_end() {
            self.parse_statement_into(&mut statements)?;
        }
        // A `/** this.x: T */` annotation types a field only above a
        // constructor's `this.x = …` line: one anywhere else would be
        // ignored, so it is an error.
        if let Some(ann) = self.type_annotations.iter().find(|a| {
            a.name.starts_with("this.") && !self.this_annotations_used.contains(&a.span.start)
        }) {
            return Err(ParseError::UnexpectedToken {
                found: format!("`/** {}: {} */`", ann.name, ann.content),
                expected: format!(
                    "a field annotation directly above a constructor's `{} = …` line",
                    ann.name
                ),
                span: ann.span,
            }
            .into());
        }

        let end = if statements.is_empty() {
            start
        } else {
            statements.last().unwrap().span().end
        };

        // `import("x")`: a namespace import of `"x"`, which the call reads.
        let mut seen = crate::fxhash::HashSet::default();
        let hoisted: Vec<Stmt> = std::mem::take(&mut self.dynamic_imports)
            .into_iter()
            .filter(|(source, _)| seen.insert(source.clone()))
            .map(|(source, span)| Stmt::Import {
                specifiers: vec![ImportSpecifier::Namespace {
                    local: crate::types::dynamic_import_local(&source),
                    span,
                }],
                source,
                span,
            })
            .collect();
        statements.splice(0..0, hoisted);

        Ok(Program {
            statements,
            span: Span::new(start, end),
            type_aliases: Vec::new(),
            class_brands: std::mem::take(&mut self.class_brands),
            class_decls: std::mem::take(&mut self.class_decls),
            type_imports: Vec::new(),
            typescript_syntax: self.typescript_syntax,
            language: crate::ast::SourceLanguage::JavaScript,
        })
    }

    // ========== Statement Parsing ==========

    /// Parse a statement, after the declarations of the classes its
    /// expressions hold (see [`Self::parse_class_expression`]).
    fn parse_statement_into(&mut self, out: &mut Vec<Stmt>) -> Result<()> {
        let outer = std::mem::take(&mut self.class_expressions);
        let refused = self.no_class_expression.take();
        let stmt = self.parse_one_statement()?;
        self.no_class_expression = refused;
        out.append(&mut self.class_expressions);
        self.class_expressions = outer;
        out.push(stmt);
        Ok(())
    }

    /// Parse a statement that isn't in a list (the body of an `if` or of a
    /// loop).
    fn parse_statement(&mut self) -> Result<Stmt> {
        let mut stmts = Vec::new();
        self.parse_statement_into(&mut stmts)?;
        let stmt = stmts.pop().expect("a statement");
        if stmts.is_empty() {
            return Ok(stmt);
        }
        let span = stmt.span();
        stmts.push(stmt);
        Ok(Stmt::Block { body: stmts, span })
    }

    /// Parse with class expressions refused, for `why`: a class there would
    /// be declared outside a scope it may read.
    fn without_class_expressions<T>(
        &mut self,
        why: &'static str,
        parse: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let outer = self.no_class_expression.replace(why);
        let parsed = parse(self);
        self.no_class_expression = outer;
        parsed
    }

    /// `class { … }` (or `class N { … }`, `class extends B { … }`) in an
    /// expression: declared just before the statement it is in, and read
    /// here by its name. Making a class runs nothing (inty takes no static
    /// field, static block or computed member), so making it earlier in
    /// the statement changes nothing, as long as every name it can read is
    /// in scope there (see `no_class_expression`).
    ///
    /// Its name is its own, or for an anonymous class what it is stored as
    /// (`o.NAME = class { … }`) where the source has no other use of that,
    /// so that the declaration is in no one's way.
    fn parse_class_expression(&mut self) -> Result<Expr> {
        let start = self.current_span().start;
        let at = self.pos;
        if let Some(why) = self.no_class_expression {
            return Err(ParseError::Unsupported {
                feature: format!(
                    "a class expression in {why}: declare the class (`class C {{ … }}`) in a \
                     statement before"
                ),
                span: self.current_span(),
            }
            .into());
        }
        let stored_as = match self.value_name.take() {
            Some((i, name)) if i == at => Some(name),
            _ => None,
        };
        let own = match self.tokens.get(at + 1).map(|t| &t.value) {
            Some(Token::Ident(name)) => Some(name.clone()),
            _ => None,
        };
        let name = match &own {
            Some(name) => name.clone(),
            None => stored_as
                // (`Promise` is what an `async` body lowers to a call of.)
                .filter(|n| n != "Promise" && declarable(n) && !self.names_elsewhere(n, at, at))
                .unwrap_or_else(|| self.unused_name("$class$")),
        };
        self.class_expression_names.insert(name.clone());
        let mut decl = self.parse_class_declaration_named(own.is_none().then(|| name.clone()))?;
        let span = Span::new(start, self.prev_span().end);
        if let Some(own) = &own {
            // The name is in scope in the class only: where the source has
            // it elsewhere, it is something else's.
            if own == "Promise" || self.names_elsewhere(own, at, self.pos) {
                return Err(ParseError::Unsupported {
                    feature: format!(
                        "a class expression named `{own}`, a name used outside the class too \
                         (where it isn't this class): leave its name out, or declare the class"
                    ),
                    span,
                }
                .into());
            }
        }
        match &mut decl {
            // An anonymous class: no position in the source is its name.
            Stmt::FunctionDecl { name_span, .. } if own.is_none() => {
                *name_span = Some(Span::new(start, start));
            }
            Stmt::FunctionDecl { .. } => {}
            _ => {
                return Err(ParseError::UnexpectedToken {
                    found: ";".to_string(),
                    expected: "a class body".to_string(),
                    span,
                }
                .into())
            }
        }
        self.class_expressions.push(decl);
        Ok(Expr::Ident { name, span })
    }

    /// Whether the comma at `comma` is in a `case`'s test (`case 0, B:`),
    /// not between an object's properties.
    fn in_case_test(&self, comma: usize) -> bool {
        let mut depth = 0usize;
        for t in self.tokens[..comma].iter().rev() {
            match &t.value {
                Token::RParen | Token::RBracket | Token::RBrace | Token::TemplateTail(_) => {
                    depth += 1
                }
                Token::LParen | Token::LBracket | Token::LBrace | Token::TemplateHead(_) => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                Token::Case if depth == 0 => return true,
                _ => {}
            }
        }
        false
    }

    /// The token after the class at the token `class`.
    fn after_class(&self, class: usize) -> Option<&Token> {
        let mut depth = 0usize;
        for (i, t) in self.tokens.iter().enumerate().skip(class) {
            match &t.value {
                Token::LParen | Token::LBracket | Token::LBrace => depth += 1,
                Token::RParen | Token::RBracket | Token::RBrace => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 && t.value == Token::RBrace {
                        return self.tokens.get(i + 1).map(|t| &t.value);
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// Whether the source has `name` outside the tokens `from..to`, other
    /// than as a property's (`o.name`, `{name: …}`), or a class expression
    /// took it.
    fn names_elsewhere(&self, name: &str, from: usize, to: usize) -> bool {
        let is = |i: usize, t: &Token| self.tokens.get(i).is_some_and(|x| &x.value == t);
        let used = self.tokens.iter().enumerate().any(|(i, t)| {
            matches!(&t.value, Token::Ident(n) if n == name)
                && !(from..to).contains(&i)
                && !(i > 0 && (is(i - 1, &Token::Dot) || is(i - 1, &Token::QuestionDot)))
                && !(i > 0
                    && is(i + 1, &Token::Colon)
                    && (is(i - 1, &Token::LBrace)
                        || is(i - 1, &Token::Comma) && !self.in_case_test(i - 1)))
        });
        let inside = |span: Span| {
            let at = |i: usize| self.tokens.get(i).map(|t| t.span.start);
            from < to
                && at(from).is_some_and(|s| s <= span.start)
                && at(to).is_none_or(|e| span.end <= e)
        };
        let word = |text: &str| {
            text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$'))
                .any(|w| w == name)
        };
        used || self
            .type_annotations
            .iter()
            .any(|a| !inside(a.span) && (a.name == name || word(&a.content)))
            || from == to && self.class_expression_names.contains(name)
    }

    /// `NAME = class { … }`, the whole of a `const` declarator without an
    /// annotation: the class itself is `NAME`, a constant (see
    /// [`Stmt::is_constant_class`]). `None`, nothing read, for any other.
    fn parse_constant_class(&mut self) -> Result<Option<Stmt>> {
        let continues = |t: &Token| {
            // `class { … }.make()`: the value is something made of the class.
            use Token::*;
            matches!(
                t,
                Dot | QuestionDot
                    | LParen
                    | LBracket
                    | TemplateHead(_)
                    | TemplateNoSub(_)
                    | Question
                    | QuestionQuestion
                    | And
                    | Or
                    | Plus
                    | Minus
                    | Star
                    | StarStar
                    | Slash
                    | Percent
                    | Lt
                    | Gt
                    | LtEq
                    | GtEq
                    | EqEq
                    | NotEq
                    | EqEqEq
                    | NotEqEq
                    | BitAnd
                    | BitOr
                    | BitXor
                    | LShift
                    | RShift
                    | URShift
                    | In
                    | Instanceof
            )
        };
        let Token::Ident(name) = self.current().clone() else {
            return Ok(None);
        };
        let next = |i: usize| self.tokens.get(self.pos + i).map(|t| &t.value);
        let own = matches!(next(3), Some(Token::Ident(n)) if *n != name);
        if next(1) != Some(&Token::Eq) || next(2) != Some(&Token::Class) || own {
            return Ok(None);
        }
        if self.after_class(self.pos + 2).is_some_and(continues) {
            return Ok(None);
        }
        let at = self.current_span();
        self.advance();
        // (Its annotation, if any, is this one's to take, not the class's.)
        if let Some(ann) = self.try_get_type_annotation(self.current_span(), &name) {
            return Err(ParseError::Unsupported {
                feature: format!(
                    "an annotation on the class `{name}` (`const {name} = class {{ … }}`): \
                     annotate its members"
                ),
                span: ann.span,
            }
            .into());
        }
        self.advance();
        let named = matches!(
            self.tokens.get(self.pos + 1).map(|t| &t.value),
            Some(Token::Ident(_))
        );
        let mut decl = self.parse_class_declaration_named((!named).then_some(name))?;
        if let Stmt::FunctionDecl { name_span, .. } = &mut decl {
            *name_span = Some(at);
        }
        Ok(Some(decl))
    }

    fn parse_one_statement(&mut self) -> Result<Stmt> {
        match self.current() {
            Token::Var => self.parse_var_declaration(VarKind::Var),
            // `let` is parsed as `var`. inty doesn't yet model per-block
            // lexical scoping or temporal-dead-zone rules, but var-with-block
            // scoping is a sound over-approximation for type checking.
            Token::Let => self.parse_var_declaration(VarKind::Let),
            Token::Const => self.parse_var_declaration(VarKind::Const),
            Token::Function => self.parse_function_declaration(),
            Token::Class => self.parse_class_declaration(),
            // `async function name(...) { body }` parses like a regular
            // function declaration; `async` is consumed by the async-wrap
            // helper which rewrites every `return` inside the body so the
            // function's return type ends up as `Promise<T>`.
            Token::Async
                if matches!(
                    self.tokens.get(self.pos + 1).map(|s| &s.value),
                    Some(Token::Function)
                ) =>
            {
                self.advance(); // consume `async`
                                // Signal to the upcoming function parse that its body
                                // should start in an async context. The flag is a
                                // one-shot: the function parser reads and clears it
                                // before descending into the body.
                self.next_fn_is_async = true;
                let decl_result = self.parse_function_declaration();
                Ok(Self::make_async_function_decl(decl_result?))
            }
            // `import("x")…;`: an expression.
            Token::Import
                if matches!(
                    self.tokens.get(self.pos + 1).map(|t| &t.value),
                    Some(Token::LParen)
                ) =>
            {
                self.parse_expression_statement()
            }
            Token::Import => self.parse_import_declaration(),
            Token::Export => self.parse_export_declaration(),
            Token::If => self.parse_if_statement(),
            Token::While => self.parse_while_statement(),
            Token::Do => self.parse_do_while_statement(),
            Token::For => self.parse_for_statement(),
            Token::Return => self.parse_return_statement(),
            Token::Throw => self.parse_throw_statement(),
            Token::Try => self.parse_try_statement(),
            Token::Switch => self.parse_switch_statement(),
            Token::Break => self.parse_break_statement(),
            Token::Continue => self.parse_continue_statement(),
            Token::LBrace => self.parse_block_statement(),
            Token::Semicolon => {
                let span = self.current_span();
                self.advance();
                Ok(Stmt::Empty { span })
            }
            Token::Ident(_) => {
                // Could be labeled statement or expression statement
                if self.peek_is(&Token::Colon) {
                    self.parse_labeled_statement()
                } else {
                    self.parse_expression_statement()
                }
            }
            _ => self.parse_expression_statement(),
        }
    }

    fn parse_block_statement(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::LBrace)?;

        let mut body = Vec::new();
        while !self.check(&Token::RBrace) && !self.is_at_end() {
            self.parse_statement_into(&mut body)?;
        }

        let end_span = self.current_span();
        self.expect(&Token::RBrace)?;

        Ok(Stmt::Block {
            body,
            span: Span::new(start, end_span.end),
        })
    }

    fn parse_var_declaration(&mut self, kind: VarKind) -> Result<Stmt> {
        let start = self.current_span().start;
        // Consume either 'var' or 'const'
        self.advance();

        let mut declarations = Vec::new();

        if kind == VarKind::Const {
            if let Some(class) = self.parse_constant_class()? {
                if !self.consume_if(&Token::Comma) {
                    self.consume_semicolon();
                    return Ok(class);
                }
                self.class_expressions.push(class);
            }
        }

        loop {
            // A destructuring pattern at the start of a declarator desugars
            // into a small sequence of ordinary declarators sharing a
            // synthesised temp binding. Patterns may nest.
            if self.check(&Token::LBrace) || self.check(&Token::LBracket) {
                declarations.extend(self.parse_destructuring_decl(kind)?);
            } else {
                declarations.push(self.parse_var_declarator(kind)?);
            }

            if !self.consume_if(&Token::Comma) {
                break;
            }
        }

        self.consume_semicolon();

        let end = declarations.last().map(|d| d.span.end).unwrap_or(start);

        Ok(Stmt::Var {
            kind,
            declarations,
            span: Span::new(start, end),
        })
    }

    /// Parse a destructuring pattern (may be nested: `{a: {b: [c, d]}}`).
    /// Doesn't emit declarators — caller passes the result to
    /// [`Self::desugar_pattern`] along with a source expression.
    fn parse_pattern(&mut self) -> Result<Pattern> {
        if self.check(&Token::LBrace) {
            self.parse_object_pattern()
        } else if self.check(&Token::LBracket) {
            self.parse_array_pattern()
        } else {
            let span = self.current_span();
            let name = self.expect_ident()?;
            Ok(Pattern::Ident(name, span))
        }
    }

    /// Parse a pattern entry that may carry a default: `<pattern> [= expr]`.
    /// The default is kept, and desugared to `v === undefined ? d : v`
    /// (see [`with_default`]), so it is type-checked and compiled like
    /// any other expression.
    fn parse_pattern_with_default(&mut self) -> Result<Pattern> {
        let start = self.current_span().start;
        let inner = self.parse_pattern()?;
        if self.consume_if(&Token::Eq) {
            let default = self.parse_assignment_expression()?;
            let span = Span::new(start, default.span().end);
            return Ok(Pattern::Default(Box::new(inner), Box::new(default), span));
        }
        Ok(inner)
    }

    fn parse_object_pattern(&mut self) -> Result<Pattern> {
        let start = self.current_span().start;
        self.expect(&Token::LBrace)?;
        let mut entries: Vec<(String, Pattern, Span)> = Vec::new();
        let mut rest: Option<(String, Span)> = None;
        while !self.check(&Token::RBrace) {
            if self.check(&Token::DotDotDot) {
                let rest_span = self.current_span();
                self.advance();
                let name = self.expect_ident()?;
                rest = Some((name, rest_span));
                // Per spec, rest must be the trailing element.
                break;
            }
            let entry_span = self.current_span();
            let source = self.expect_ident()?;
            let sub = if self.consume_if(&Token::Colon) {
                self.parse_pattern_with_default()?
            } else {
                // Shorthand `{a}` is `{a: a}`. May carry a default —
                // `{a = 1}` is `{a: a = 1}`, where the default applies
                // to the binding `a`.
                let ident_pat = Pattern::Ident(source.clone(), entry_span);
                if self.consume_if(&Token::Eq) {
                    // Default value on a destructuring shorthand (`{a = 1}`).
                    let default = self.parse_assignment_expression()?;
                    let span = Span::new(entry_span.start, default.span().end);
                    Pattern::Default(Box::new(ident_pat), Box::new(default), span)
                } else {
                    ident_pat
                }
            };
            entries.push((source, sub, entry_span));
            if !self.consume_if(&Token::Comma) {
                break;
            }
        }
        self.expect(&Token::RBrace)?;
        let end = self.prev_span().end;
        Ok(Pattern::Object(entries, rest, Span::new(start, end)))
    }

    fn parse_array_pattern(&mut self) -> Result<Pattern> {
        let start = self.current_span().start;
        self.expect(&Token::LBracket)?;
        let mut elems: Vec<Pattern> = Vec::new();
        let mut rest: Option<(String, Span)> = None;
        while !self.check(&Token::RBracket) {
            if self.check(&Token::DotDotDot) {
                let rest_span = self.current_span();
                self.advance();
                let name = self.expect_ident()?;
                rest = Some((name, rest_span));
                // Per spec, rest must be the trailing element.
                break;
            }
            if self.consume_if(&Token::Comma) {
                elems.push(Pattern::Hole);
                continue;
            }
            elems.push(self.parse_pattern_with_default()?);
            if !self.consume_if(&Token::Comma) {
                break;
            }
        }
        self.expect(&Token::RBracket)?;
        let end = self.prev_span().end;
        Ok(Pattern::Array(elems, rest, Span::new(start, end)))
    }

    /// Produce a flat list of declarators that destructure `source` into
    /// the bindings named by `pattern`. Object / array patterns recurse
    /// through a fresh temp binding so arbitrarily nested patterns work.
    fn desugar_pattern(
        &mut self,
        pattern: &Pattern,
        source: Expr,
        kind: VarKind,
        decls: &mut Vec<VarDeclarator>,
    ) {
        match pattern {
            Pattern::Hole => {}
            Pattern::Place(_) => unreachable!("a declaration's pattern binds names only"),
            Pattern::Default(inner, default, span) => {
                // Read once, into a name the test narrows, so that an
                // optional property (`{a = 1}` of an `{a?: Number}`) is
                // bound without its `Undefined`.
                let temp = self.fresh_temp_name();
                decls.push(VarDeclarator {
                    name: temp.clone(),
                    init: Some(source),
                    type_annotation: None,
                    type_ast: None,
                    kind,
                    span: before(default),
                });
                let read = Expr::Ident {
                    name: temp,
                    span: *span,
                };
                self.desugar_pattern(inner, with_default(read, default, *span), kind, decls)
            }
            Pattern::Ident(name, span) => {
                decls.push(VarDeclarator {
                    name: name.clone(),
                    init: Some(source),
                    type_annotation: None,
                    type_ast: None,
                    kind,
                    span: *span,
                });
            }
            Pattern::Object(entries, rest, span) => {
                let temp = self.fresh_temp_name();
                decls.push(VarDeclarator {
                    name: temp.clone(),
                    init: Some(source),
                    type_annotation: None,
                    type_ast: None,
                    kind,
                    span: *span,
                });
                for (prop_name, sub, prop_span) in entries {
                    let access = Expr::Member {
                        object: Box::new(Expr::Ident {
                            name: temp.clone(),
                            span: *prop_span,
                        }),
                        property: prop_name.clone(),
                        span: *prop_span,
                    };
                    self.desugar_pattern(sub, access, kind, decls);
                }
                if let Some((rest_name, rest_span)) = rest {
                    let excluded: Vec<String> = entries.iter().map(|(p, _, _)| p.clone()).collect();
                    let init = Expr::RestRow {
                        source: Box::new(Expr::Ident {
                            name: temp.clone(),
                            span: *rest_span,
                        }),
                        excluded,
                        span: *rest_span,
                    };
                    decls.push(VarDeclarator {
                        name: rest_name.clone(),
                        init: Some(init),
                        type_annotation: None,
                        type_ast: None,
                        kind,
                        span: *rest_span,
                    });
                }
            }
            Pattern::Array(elems, rest, span) => {
                let temp = self.fresh_temp_name();
                decls.push(VarDeclarator {
                    name: temp.clone(),
                    init: Some(source),
                    type_annotation: None,
                    type_ast: None,
                    kind,
                    span: *span,
                });
                for (idx, sub) in elems.iter().enumerate() {
                    let elem_span = *span;
                    let access = Expr::ComputedMember {
                        object: Box::new(Expr::Ident {
                            name: temp.clone(),
                            span: elem_span,
                        }),
                        property: Box::new(Expr::Lit {
                            value: Literal::Number(idx as f64),
                            span: elem_span,
                        }),
                        span: elem_span,
                    };
                    self.desugar_pattern(sub, access, kind, decls);
                }
                if let Some((rest_name, rest_span)) = rest {
                    let init = Expr::RestArray {
                        source: Box::new(Expr::Ident {
                            name: temp.clone(),
                            span: *rest_span,
                        }),
                        skip: elems.len(),
                        span: *rest_span,
                    };
                    decls.push(VarDeclarator {
                        name: rest_name.clone(),
                        init: Some(init),
                        type_annotation: None,
                        type_ast: None,
                        kind,
                        span: *rest_span,
                    });
                }
            }
        }
    }

    /// Parse `{pattern} = expr` or `[pattern] = expr` at declaration
    /// position and return the desugared flat list of declarators.
    fn parse_destructuring_decl(&mut self, kind: VarKind) -> Result<Vec<VarDeclarator>> {
        let pattern = self.parse_pattern()?;
        self.expect(&Token::Eq)?;
        let init = self.parse_assignment_expression()?;
        let mut decls = Vec::new();
        self.desugar_pattern(&pattern, init, kind, &mut decls);
        Ok(decls)
    }

    /// Reinterpret an array/object *literal* on the LHS of `=` as a
    /// destructuring [`Pattern`]. Returns `None` for shapes that can't be
    /// a destructuring target (computed/numeric keys, non-identifier
    /// rest targets, a leaf that is no place to store to) — those keep the original
    /// "invalid assignment target" error.
    fn expr_to_pattern(expr: &Expr) -> Option<Pattern> {
        match expr {
            Expr::Ident { name, span } => Some(Pattern::Ident(name.clone(), *span)),
            // `[o.x, xs[i]] = e`: a place in an object or an array.
            Expr::Member { .. } | Expr::ComputedMember { .. } => {
                Some(Pattern::Place(Box::new(expr.clone())))
            }
            // `[a = 1] = xs`: a target with a default.
            Expr::Assign {
                op: AssignOp::Assign,
                left,
                right,
                span,
            } => Some(Pattern::Default(
                Box::new(Self::expr_to_pattern(left)?),
                right.clone(),
                *span,
            )),
            Expr::Array { elements, span } => {
                let mut elems = Vec::new();
                let mut rest = None;
                for el in elements {
                    match el {
                        Some(Expr::Spread { argument, span: sp }) => {
                            let Expr::Ident { name, .. } = argument.as_ref() else {
                                return None;
                            };
                            rest = Some((name.clone(), *sp));
                        }
                        Some(e) => elems.push(Self::expr_to_pattern(e)?),
                        None => elems.push(Pattern::Hole), // a hole `[, x]`
                    }
                }
                Some(Pattern::Array(elems, rest, *span))
            }
            Expr::Object { properties, span } => {
                let mut entries = Vec::new();
                let mut rest = None;
                for p in properties {
                    match p {
                        PropDef::Property {
                            key,
                            value,
                            span: sp,
                            ..
                        } => {
                            let name = match key {
                                PropKey::Ident(s) | PropKey::String(s) => s.clone(),
                                PropKey::Number(_) => return None,
                            };
                            entries.push((name, Self::expr_to_pattern(value)?, *sp));
                        }
                        PropDef::Spread { argument, span: sp } => {
                            let Expr::Ident { name, .. } = argument else {
                                return None;
                            };
                            rest = Some((name.clone(), *sp));
                        }
                        _ => return None,
                    }
                }
                Some(Pattern::Object(entries, rest, *span))
            }
            _ => None,
        }
    }

    /// Desugar a destructuring *assignment* `pattern = source` into a flat
    /// list of statements. Leaves assign to the (already-declared) target
    /// names; nested patterns introduce a fresh `var` temp for the
    /// sub-source. Mirrors [`Self::desugar_pattern`], but emits
    /// assignments instead of declarations for the bound names.
    fn desugar_pattern_assign(&mut self, pattern: &Pattern, source: Expr, stmts: &mut Vec<Stmt>) {
        match pattern {
            Pattern::Hole => {}
            // A place is evaluated before the source is read, so that one is
            // read where the value is stored.
            Pattern::Default(inner, default, span) if matches!(**inner, Pattern::Place(_)) => {
                self.desugar_pattern_assign(inner, with_default(source, default, *span), stmts)
            }
            Pattern::Default(inner, default, span) => {
                let temp = self.fresh_temp_name();
                stmts.push(Self::temp_var(&temp, source, before(default)));
                let read = Expr::Ident {
                    name: temp,
                    span: *span,
                };
                self.desugar_pattern_assign(inner, with_default(read, default, *span), stmts)
            }
            // Each place is evaluated and stored to in turn, once the source
            // has been evaluated, as in JavaScript.
            Pattern::Place(place) => {
                let span = place.span();
                stmts.push(Stmt::Expr {
                    expression: Expr::Assign {
                        op: AssignOp::Assign,
                        left: place.clone(),
                        right: Box::new(source),
                        span,
                    },
                    span,
                });
            }
            Pattern::Ident(name, span) => {
                stmts.push(Stmt::Expr {
                    expression: Expr::Assign {
                        op: AssignOp::Assign,
                        left: Box::new(Expr::Ident {
                            name: name.clone(),
                            span: *span,
                        }),
                        right: Box::new(source),
                        span: *span,
                    },
                    span: *span,
                });
            }
            Pattern::Object(entries, rest, span) => {
                let temp = self.fresh_temp_name();
                stmts.push(Self::temp_var(&temp, source, *span));
                for (prop_name, sub, prop_span) in entries {
                    let access = Expr::Member {
                        object: Box::new(Expr::Ident {
                            name: temp.clone(),
                            span: *prop_span,
                        }),
                        property: prop_name.clone(),
                        span: *prop_span,
                    };
                    self.desugar_pattern_assign(sub, access, stmts);
                }
                if let Some((rest_name, rest_span)) = rest {
                    let excluded: Vec<String> = entries.iter().map(|(p, _, _)| p.clone()).collect();
                    let init = Expr::RestRow {
                        source: Box::new(Expr::Ident {
                            name: temp.clone(),
                            span: *rest_span,
                        }),
                        excluded,
                        span: *rest_span,
                    };
                    self.desugar_pattern_assign(
                        &Pattern::Ident(rest_name.clone(), *rest_span),
                        init,
                        stmts,
                    );
                }
            }
            Pattern::Array(elems, rest, span) => {
                let temp = self.fresh_temp_name();
                stmts.push(Self::temp_var(&temp, source, *span));
                for (idx, sub) in elems.iter().enumerate() {
                    let access = Expr::ComputedMember {
                        object: Box::new(Expr::Ident {
                            name: temp.clone(),
                            span: *span,
                        }),
                        property: Box::new(Expr::Lit {
                            value: Literal::Number(idx as f64),
                            span: *span,
                        }),
                        span: *span,
                    };
                    self.desugar_pattern_assign(sub, access, stmts);
                }
                if let Some((rest_name, rest_span)) = rest {
                    let init = Expr::RestArray {
                        source: Box::new(Expr::Ident {
                            name: temp.clone(),
                            span: *rest_span,
                        }),
                        skip: elems.len(),
                        span: *rest_span,
                    };
                    self.desugar_pattern_assign(
                        &Pattern::Ident(rest_name.clone(), *rest_span),
                        init,
                        stmts,
                    );
                }
            }
        }
    }

    /// A `var <name> = <init>;` declarator statement for a desugaring temp.
    fn temp_var(name: &str, init: Expr, span: Span) -> Stmt {
        Stmt::Var {
            kind: VarKind::Var,
            declarations: vec![VarDeclarator {
                name: name.to_string(),
                init: Some(init),
                type_annotation: None,
                type_ast: None,
                kind: VarKind::Var,
                span,
            }],
            span,
        }
    }

    /// `export` (at `start`) of the class `decl`.
    fn exported_class(&self, start: usize, decl: Stmt) -> Result<Stmt> {
        let declaration = match decl {
            Stmt::FunctionDecl {
                name,
                params,
                body,
                type_annotation,
                name_span,
                span,
                ..
            } => ExportDecl::Function {
                name,
                params,
                body,
                type_annotation,
                name_span,
                span,
            },
            Stmt::Var {
                kind,
                declarations,
                span,
            } => ExportDecl::Var {
                kind,
                declarations,
                span,
            },
            other => panic!(
                "class declaration did not desugar to a function or a declaration: {:?}",
                other
            ),
        };
        Ok(Stmt::Export {
            declaration,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_var_declarator(&mut self, kind: VarKind) -> Result<VarDeclarator> {
        let start = self.current_span().start;

        let name = self.expect_ident()?;

        // Check for type annotation matching this variable name
        let type_annotation = self.try_get_type_annotation(self.current_span(), &name);

        let init = if self.consume_if(&Token::Eq) {
            self.value_name = Some((self.pos, name.clone()));
            Some(self.parse_assignment_expression()?)
        } else {
            None
        };

        let end = init
            .as_ref()
            .map(|e| e.span().end)
            .unwrap_or(self.prev_span().end);

        Ok(VarDeclarator {
            name,
            init,
            type_annotation,
            type_ast: None,
            kind,
            span: Span::new(start, end),
        })
    }

    fn parse_import_declaration(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::Import)?;

        // Check for side-effect import: import "module"
        if let Token::String(source) = self.current().clone() {
            self.advance();
            self.consume_semicolon();
            return Ok(Stmt::Import {
                specifiers: vec![],
                source,
                span: Span::new(start, self.prev_span().end),
            });
        }

        let mut specifiers = Vec::new();

        // Check for namespace import: import * as name from "module"
        if self.consume_if(&Token::Star) {
            self.expect_word("as")?;
            let local = self.expect_ident()?;
            let spec_span = Span::new(start, self.prev_span().end);
            specifiers.push(ImportSpecifier::Namespace {
                local,
                span: spec_span,
            });
        }
        // Check for default import: import name from "module"
        // or default + named: import name, { ... } from "module"
        else if let Token::Ident(_) = self.current() {
            // Don't consume identifier if next token is 'from' and this looks like
            // a misparse, or if we're looking at just a brace (named imports only)
            if !self.check(&Token::LBrace) {
                let local = self.expect_ident()?;
                let spec_span = Span::new(start, self.prev_span().end);
                specifiers.push(ImportSpecifier::Default {
                    local,
                    span: spec_span,
                });

                // If followed by comma, continue to parse named imports
                // or a namespace import. Otherwise, go directly to 'from'.
                if !self.consume_if(&Token::Comma) {
                    self.expect_word("from")?;
                    let source = self.expect_string()?;
                    self.consume_semicolon();
                    return Ok(Stmt::Import {
                        specifiers,
                        source,
                        span: Span::new(start, self.prev_span().end),
                    });
                }
                // After `default,`, JS allows either `{ … }` (named) or
                // `* as ns` (namespace). Accept the namespace form here;
                // a `{` falls through to the named-imports branch below.
                if self.consume_if(&Token::Star) {
                    self.expect_word("as")?;
                    let ns_local = self.expect_ident()?;
                    specifiers.push(ImportSpecifier::Namespace {
                        local: ns_local,
                        span: Span::new(start, self.prev_span().end),
                    });
                }
            }
        }

        // Parse named imports: { a, b as c }
        if self.consume_if(&Token::LBrace) {
            while !self.check(&Token::RBrace) {
                let spec_start = self.current_span().start;
                let imported = self.expect_ident()?;

                let local = if self.consume_word("as") {
                    self.expect_ident()?
                } else {
                    imported.clone()
                };

                specifiers.push(ImportSpecifier::Named {
                    imported,
                    local,
                    span: Span::new(spec_start, self.prev_span().end),
                });

                if !self.consume_if(&Token::Comma) {
                    break;
                }
            }
            self.expect(&Token::RBrace)?;
        }

        self.expect_word("from")?;
        let source = self.expect_string()?;
        self.consume_semicolon();

        Ok(Stmt::Import {
            specifiers,
            source,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_export_declaration(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::Export)?;

        // Check what we're exporting
        match self.current() {
            Token::Var | Token::Let => {
                // export var x = 1;  /  export let x = 1;
                let was_let = self.check(&Token::Let);
                let kind = if was_let { VarKind::Let } else { VarKind::Var };
                self.advance();
                let mut declarations = Vec::new();
                loop {
                    let decl = self.parse_var_declarator(kind)?;
                    declarations.push(decl);
                    if !self.consume_if(&Token::Comma) {
                        break;
                    }
                }
                self.consume_semicolon();
                let decl_span = Span::new(start, self.prev_span().end);
                Ok(Stmt::Export {
                    declaration: ExportDecl::Var {
                        kind,
                        declarations,
                        span: decl_span,
                    },
                    span: Span::new(start, self.prev_span().end),
                })
            }
            Token::Const => {
                // export const x = 1;
                self.advance();
                // `export const Name = class { … };`, as `export class` is.
                if let Some(class) = self.parse_constant_class()? {
                    if self.check(&Token::Comma) {
                        return Err(ParseError::Unsupported {
                            feature: "a class in an `export const` of several names: export \
                                      each in a statement of its own"
                                .to_string(),
                            span: self.current_span(),
                        }
                        .into());
                    }
                    self.consume_semicolon();
                    return self.exported_class(start, class);
                }
                let mut declarations = Vec::new();
                loop {
                    let decl = self.parse_var_declarator(VarKind::Const)?;
                    declarations.push(decl);
                    if !self.consume_if(&Token::Comma) {
                        break;
                    }
                }
                self.consume_semicolon();
                let decl_span = Span::new(start, self.prev_span().end);
                Ok(Stmt::Export {
                    declaration: ExportDecl::Var {
                        kind: VarKind::Const,
                        declarations,
                        span: decl_span,
                    },
                    span: Span::new(start, self.prev_span().end),
                })
            }
            Token::Function => self.parse_export_function_declaration(start, false),
            // `export class Name { … }`: the class's factory, exported as
            // `export function` is (its span is still the class's, so it
            // stays typed in place as a class); `export class Name;`, an
            // external class's declaration, as `export const` is.
            Token::Class => {
                let decl = self.parse_class_declaration()?;
                self.exported_class(start, decl)
            }
            // `export async function foo() { ... }` — the `async` token is
            // followed by `function`. Hand off to the same export-function
            // path with the async flag set so the body gets wrapped in
            // `Promise.resolve` exactly like a non-exported async function.
            Token::Async
                if matches!(
                    self.tokens.get(self.pos + 1).map(|s| &s.value),
                    Some(Token::Function)
                ) =>
            {
                self.advance(); // consume `async`
                self.parse_export_function_declaration(start, true)
            }
            Token::Default => {
                // export default <function-expression-or-assignment-expression>
                self.advance();
                // `export default class { ... }` and
                // `export default class extends X { ... }` aren't a single
                // expression in mquickjs (classes are statements that
                // desugar to factory functions). Synthesise a name and
                // parse the class as a normal declaration; convert the
                // resulting `Stmt::FunctionDecl` (the class factory) to
                // an `Expr::Function` with the synthetic name and bind it
                // through `ExportDecl::Default`, exactly like
                // `export default function f() { ... }` does. The
                // existing `class extends` rejection still fires from
                // the class parser if applicable, with its gaps.md
                // pointer attached.
                if self.check(&Token::Class) {
                    let synth_name = format!("$default_class${}", self.temp_counter);
                    self.temp_counter += 1;
                    let class_decl =
                        self.parse_class_declaration_named(Some(synth_name.clone()))?;
                    let value = match class_decl {
                        Stmt::FunctionDecl {
                            name,
                            params,
                            body,
                            type_annotation,
                            return_type_ast: _,
                            name_span: _,
                            span,
                        } => Expr::Function {
                            name: Some(name),
                            params,
                            body,
                            type_annotation,
                            arrow: false,
                            span,
                        },
                        // Class desugaring guarantees a FunctionDecl;
                        // anything else means the desugarer changed.
                        other => panic!(
                            "class declaration did not desugar to FunctionDecl: {:?}",
                            other
                        ),
                    };
                    self.consume_semicolon();
                    let decl_span = Span::new(start, self.prev_span().end);
                    return Ok(Stmt::Export {
                        declaration: ExportDecl::Default {
                            value,
                            span: decl_span,
                        },
                        span: decl_span,
                    });
                }
                let value = if self.check(&Token::Function) {
                    self.parse_function_expression(false)?
                } else {
                    self.parse_assignment_expression()?
                };
                self.consume_semicolon();
                let decl_span = Span::new(start, self.prev_span().end);
                Ok(Stmt::Export {
                    declaration: ExportDecl::Default {
                        value,
                        span: decl_span,
                    },
                    span: decl_span,
                })
            }
            Token::LBrace => {
                // Either `export { … };` (List) or `export { … } from "…";` (re-export).
                // Disambiguated by the optional `from` clause after the closing brace.
                self.advance();
                let mut specifiers = Vec::new();
                while !self.check(&Token::RBrace) {
                    let spec_start = self.current_span().start;
                    // For re-exports the LHS is a name in the *target* module
                    // (which can be `default`); for plain lists it's a local
                    // binding. Same lexical shape — `expect_module_name`
                    // covers both.
                    let local = self.expect_module_name()?;
                    let exported = if self.consume_word("as") {
                        self.expect_module_name()?
                    } else {
                        local.clone()
                    };
                    specifiers.push(ExportSpecifier {
                        local,
                        exported,
                        span: Span::new(spec_start, self.prev_span().end),
                    });
                    if !self.consume_if(&Token::Comma) {
                        break;
                    }
                }
                self.expect(&Token::RBrace)?;

                if self.consume_word("from") {
                    let source = self.expect_string()?;
                    self.consume_semicolon();
                    let decl_span = Span::new(start, self.prev_span().end);
                    Ok(Stmt::Export {
                        declaration: ExportDecl::From {
                            kind: ExportFromKind::Named(specifiers),
                            source,
                            span: decl_span,
                        },
                        span: decl_span,
                    })
                } else {
                    self.consume_semicolon();
                    let decl_span = Span::new(start, self.prev_span().end);
                    Ok(Stmt::Export {
                        declaration: ExportDecl::List {
                            specifiers,
                            span: decl_span,
                        },
                        span: decl_span,
                    })
                }
            }
            Token::Star => {
                // export * from "./mod.js";
                // export * as ns from "./mod.js";
                self.advance();
                let kind = if self.consume_word("as") {
                    let ns = self.expect_ident()?;
                    ExportFromKind::AllAs(ns)
                } else {
                    ExportFromKind::All
                };
                self.expect_word("from")?;
                let source = self.expect_string()?;
                self.consume_semicolon();
                let decl_span = Span::new(start, self.prev_span().end);
                Ok(Stmt::Export {
                    declaration: ExportDecl::From {
                        kind,
                        source,
                        span: decl_span,
                    },
                    span: decl_span,
                })
            }
            _ => Err(ParseError::UnexpectedToken {
                found: format!("{}", self.current()),
                expected: "var, const, function, class, default, {, or *".to_string(),
                span: self.current_span(),
            }
            .into()),
        }
    }

    fn expect_string(&mut self) -> Result<String> {
        if let Token::String(s) = self.current().clone() {
            self.advance();
            Ok(s)
        } else {
            Err(ParseError::UnexpectedToken {
                found: format!("{}", self.current()),
                expected: "string".to_string(),
                span: self.current_span(),
            }
            .into())
        }
    }

    /// Parse a class declaration and desugar it into a factory function.
    ///
    /// `class Counter { constructor(n) { this.value = n; } inc() { ... } }`
    /// becomes
    /// `function Counter(n) { return { value: n, inc: function() {...} }; }`.
    ///
    /// The constructor's `this.X = EXPR;` statements (`this.X = this.Y =
    /// EXPR;` and `const x = this.X = EXPR;` are taken apart into them)
    /// become the initial field values of the returned object literal. Its
    /// other statements run where they stand; those after the last field is
    /// set may use the whole instance.
    fn parse_class_declaration(&mut self) -> Result<Stmt> {
        self.parse_class_declaration_named(None)
    }

    /// Parse a class declaration. If `forced_name` is `Some`, the
    /// caller has already chosen the name (used by the
    /// `export default class { ... }` arm to give an anonymous class
    /// a synthetic identifier). Otherwise the next token must be an
    /// identifier — the usual `class Foo { ... }` form.
    fn parse_class_declaration_named(&mut self, forced_name: Option<String>) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::Class)?;
        let (name, name_span) = match forced_name {
            Some(n) => (n, None),
            None => (self.expect_ident()?, Some(self.prev_span())),
        };
        // `class Name;`, without a body: an external class, declared by a
        // `/** class Name(params) extends Base { members } */` annotation
        // (see `class_annotation_type`), bound as a declaration is.
        if self.check(&Token::Semicolon) {
            let span = Span::new(start, self.current_span().end);
            self.advance();
            let annotation = self
                .try_get_type_annotation(Span::new(start, start), &name)
                .filter(|a| a.kind == AnnotationKind::Class);
            let Some(annotation) = annotation else {
                return Err(ParseError::UnexpectedToken {
                    found: ";".to_string(),
                    expected: format!(
                        "a class body, or a `/** class {} … */` annotation declaring \
                         an external class",
                        name
                    ),
                    span,
                }
                .into());
            };
            return Ok(Stmt::Var {
                kind: VarKind::Const,
                declarations: vec![VarDeclarator {
                    name,
                    init: None,
                    type_annotation: Some(annotation),
                    type_ast: None,
                    kind: VarKind::Const,
                    span,
                }],
                span,
            });
        }

        // Record the class for nominal branding (see `class_brands`).
        self.class_brands.push(name.clone());

        // `extends Base`: only a base declared without a body (an external
        // class or constructor, a library's) is taken, which inference
        // checks (see `crate::types::EXTEND_BASE`): a checked base's
        // methods would run on this class's instances, which have more
        // fields than the base's own.
        let base: Option<(String, Span)> = if self.consume_if(&Token::Extends) {
            let at = self.current_span();
            let Token::Ident(base) = self.current().clone() else {
                return Err(ParseError::UnexpectedToken {
                    found: format!("{:?}", self.current()),
                    expected: "the name of the base class (an external class or a library's \
                               constructor) after `extends`"
                        .to_string(),
                    span: at,
                }
                .into());
            };
            self.advance();
            Some((base, at))
        } else {
            None
        };

        self.expect(&Token::LBrace)?;

        // Track class nesting so `#name` references inside the body
        // are allowed and references outside are rejected. Decrement
        // after the body's closing `}` is consumed.
        self.class_depth += 1;

        let mut ctor_params: Vec<Param> = Vec::new();
        // Whether the class writes a constructor (a derived class's must
        // call `super(…)`; the implicit one does).
        let mut has_ctor = false;
        // How many fields were set before the constructor's own lines (the
        // class-body fields written above it): a derived constructor's
        // `this.x = …` before its `super(…)` is an error.
        let mut ctor_fields_start = 0;
        let mut ctor_fields_end = None;
        // Each field's settings, in the order JavaScript runs them: the
        // class-body fields' initialisers, then the constructor's
        // `this.NAME = …` lines. (name, value, span, and a constructor
        // line's `/** this.NAME: T */` annotation)
        let mut field_sets: Vec<(String, Expr, Span, Option<TypeAnnotation>)> = Vec::new();
        // The constructor's other statements, each with the number of
        // field settings that run before it.
        let mut ctor_stmts: Vec<(usize, Stmt)> = Vec::new();
        let mut method_props: Vec<PropDef> = Vec::new();
        // The class's static methods and getters (see `crate::types::STATICS`).
        let mut statics: Vec<PropDef> = Vec::new();

        // The annotations of class-body fields (`x: T`, `/** x: T */ x`),
        // checked against the value the field ends up with.
        let mut field_annotations: crate::fxhash::HashMap<String, TypeAnnotation> =
            crate::fxhash::HashMap::default();
        // Names already declared as class-body fields. Used to catch
        // duplicate declarations like `class Foo { a; a = 1; }`. Note we
        // intentionally allow a class-body declaration AND a `this.a = …`
        // in the constructor — the constructor is the value site, the
        // declaration carries the annotation.
        let mut declared_field_names: crate::fxhash::HashSet<String> =
            crate::fxhash::HashSet::default();
        // The names the methods and the class-body field initialisers
        // read from outside them: see the check on the constructor's
        // parameters below.
        let mut outer_names: crate::fxhash::HashSet<String> = crate::fxhash::HashSet::default();

        while !self.check(&Token::RBrace) && !self.is_at_end() {
            // Skip empty separators (class bodies don't require semicolons
            // between members but tolerate them).
            if self.consume_if(&Token::Semicolon) {
                continue;
            }

            let member_start = self.current_span().start;

            // Modifier tolerance: `public` / `private` / `protected` /
            // `readonly` have no semantic effect under inty's structural
            // typing, so erase them. Eat a run of modifier idents — TS
            // allows e.g. `public readonly name: string`.
            loop {
                let is_modifier = matches!(
                    self.current(),
                    Token::Ident(name)
                        if matches!(
                            name.as_str(),
                            "public" | "private" | "protected" | "readonly"
                        )
                );
                if !is_modifier {
                    break;
                }
                // Lookahead: only treat as a modifier if another ident
                // follows (so `private` used as a field name still works,
                // unusual as that is).
                let saved = self.pos;
                let _ = self.expect_ident()?;
                if !matches!(self.current(), Token::Ident(_)) {
                    self.pos = saved;
                    break;
                }
                self.typescript_syntax = true;
            }

            // `async name() { … }`: a method whose body is lifted into
            // `Promise.resolve(…)`, as an `async function`'s is. `async`
            // followed by `(`, `=` or the end of the member is a member
            // named `async`.
            let is_async = matches!(self.current(), Token::Async)
                && !matches!(
                    self.tokens.get(self.pos + 1).map(|s| &s.value),
                    Some(
                        Token::LParen | Token::Eq | Token::Semicolon | Token::Colon | Token::RBrace
                    )
                );
            if is_async {
                self.advance();
            }
            // `*name() { … }`: a generator method.
            let is_generator = self.consume_if(&Token::Star);

            // Accessor declarations: `get foo() { ... }` or
            // `set foo(v) { ... }`. Recognised before the regular
            // member parser consumes `get` / `set` as a name. The
            // identifier-vs-accessor disambiguation is by lookahead:
            // `get` followed by a name (or `#name`) means an accessor;
            // `get` followed by `(` is a method literally named "get".
            //
            // Lowering: a getter `get foo() { body }` becomes a real
            // `PropDef::Getter` on the returned object literal — same
            // emit path as object-literal getters. The type checker
            // binds the body's `this` to the shared instance row, so
            // `this.field` references are typed against the class.
            //
            // A setter `set foo(v) { body }` lowers to a field `foo`
            // whose value is just the parameter's default form — the
            // body's effect on `foo` itself is what matters for
            // typing, but inty doesn't yet wire that through. For now
            // the field's type comes from its eventual assignment
            // sites; the body is type-checked but its `v` parameter
            // floats as a fresh type variable.
            let accessor_kind = if let Token::Ident(kw) = self.current().clone() {
                if (kw == "get" || kw == "set")
                    && matches!(
                        self.tokens.get(self.pos + 1).map(|s| &s.value),
                        Some(Token::Ident(_) | Token::PrivateIdent(_))
                    )
                {
                    self.advance();
                    Some(kw)
                } else {
                    None
                }
            } else {
                None
            };

            // Class members can carry a regular identifier *or* a
            // private identifier (`#name`). Private members lower to
            // sentinel-keyed row entries that JS source can't reach,
            // matching `this.#name` / `other.#name` access lowering
            // in the expression parser.
            let key_name = if let Token::PrivateIdent(name) = self.current().clone() {
                self.advance();
                Self::private_name(&name)
            } else {
                // A member may be named by a keyword (`delete(…)`,
                // `default`), as an object literal's property may.
                self.expect_ident_or_keyword()?
            };
            let key_span = self.prev_span();
            if is_generator && (is_async || accessor_kind.is_some() || key_name == "constructor") {
                return Err(ParseError::Unsupported {
                    feature: "an async generator, or a generator getter, setter or constructor"
                        .to_string(),
                    span: key_span,
                }
                .into());
            }
            if is_async && (accessor_kind.is_some() || key_name == "constructor") {
                return Err(ParseError::UnexpectedToken {
                    found: "async".to_string(),
                    expected: "a method name (a getter, setter or constructor can't be async)"
                        .to_string(),
                    span: key_span,
                }
                .into());
            }

            if let Some(kind) = accessor_kind {
                // Accessor body: parse `(params) { body }` and lower.
                self.expect(&Token::LParen)?;
                let params = self.parse_parameters()?;
                self.expect(&Token::RParen)?;
                let body = Box::new(self.parse_function_body_block()?);
                let body_span = body.span();
                if kind == "get" {
                    // `get foo() { body }` → real `PropDef::Getter`
                    // on the emitted object literal. The type checker
                    // binds `this` in the body to the instance row.
                    if !params.is_empty() {
                        return Err(ParseError::UnexpectedToken {
                            found: "parameter".to_string(),
                            expected: "() (getters take no arguments)".to_string(),
                            span: key_span,
                        }
                        .into());
                    }
                    let _ = body_span;
                    if !declared_field_names.insert(key_name.clone()) {
                        return Err(ParseError::UnexpectedToken {
                            found: format!("duplicate `{}`", key_name),
                            expected: "each class-body field may be declared at most once"
                                .to_string(),
                            span: key_span,
                        }
                        .into());
                    }
                    method_props.push(PropDef::Getter {
                        key: PropKey::Ident(key_name),
                        body,
                        proto: true,
                        span: Span::new(member_start, self.prev_span().end),
                    });
                    continue;
                } else {
                    // `set foo(v) { body }`: a store to `foo` runs the
                    // body, which inty doesn't model.
                    let _ = (params, body);
                    return Err(ParseError::Unsupported {
                        feature: format!(
                            "a setter (`set {}(…)`): inty doesn't model accessors that run on \
                             a store",
                            key_name
                        ),
                        span: key_span,
                    }
                    .into());
                }
            }

            // `static m(…) { … }`: a member of the class itself. (A member
            // named `static` is followed by `(`, `=`, `:`, `;` or the end
            // of the body; anything else, a name, `async`, `*` or `get`,
            // makes it a modifier.)
            if key_name == "static"
                && !matches!(
                    self.current(),
                    Token::LParen | Token::Eq | Token::Colon | Token::Semicolon | Token::RBrace
                )
            {
                if is_async || is_generator {
                    return Err(ParseError::UnexpectedToken {
                        found: "static".to_string(),
                        expected: "a method name (`static` comes first)".to_string(),
                        span: key_span,
                    }
                    .into());
                }
                let member = self.parse_static_member(&name, member_start)?;
                let key = static_name(&member);
                if statics.iter().any(|m| static_name(m) == key) {
                    return Err(ParseError::Unsupported {
                        feature: format!("a second static member `{}` of class `{}`", key, name),
                        span: Span::new(member_start, self.prev_span().end),
                    }
                    .into());
                }
                statics.push(member);
                continue;
            }

            // Field declaration vs method/constructor: methods always
            // open with `(`. Anything else after the key name (`:`, `=`,
            // `;`, `,`, `}`) is a field declaration — empty body, with
            // an optional TS-style `: T` annotation and/or `= EXPR`
            // initializer.
            let is_field = !matches!(self.current(), Token::LParen);
            if is_field {
                // TS-style inline annotation `field: T`. We slice the
                // source between the colon and the next `=`/`;`/`,`/`}`,
                // wrap it in a TypeAnnotation, and let the type parser
                // handle the rest at inference time. JSDoc-style
                // `/** field: T */` annotations are picked up below via
                // `try_get_type_annotation`.
                let mut ts_annotation: Option<TypeAnnotation> = None;
                if self.check(&Token::Colon) {
                    let colon_span = self.current_span();
                    self.advance();
                    // Consume tokens until we hit `=`, `;`, `,`, or `}`.
                    let type_start = self.current_span().start;
                    let mut type_end = type_start;
                    let mut depth = 0i32;
                    loop {
                        match self.current() {
                            Token::Eof => break,
                            Token::LParen | Token::LBracket => {
                                depth += 1;
                                type_end = self.current_span().end;
                                self.advance();
                            }
                            Token::RParen | Token::RBracket => {
                                depth -= 1;
                                type_end = self.current_span().end;
                                self.advance();
                            }
                            Token::Lt => {
                                depth += 1;
                                type_end = self.current_span().end;
                                self.advance();
                            }
                            Token::Gt => {
                                depth -= 1;
                                type_end = self.current_span().end;
                                self.advance();
                            }
                            Token::Eq | Token::Semicolon | Token::RBrace | Token::Comma
                                if depth <= 0 =>
                            {
                                break
                            }
                            _ => {
                                type_end = self.current_span().end;
                                self.advance();
                            }
                        }
                    }
                    if type_end <= type_start {
                        return Err(ParseError::UnexpectedToken {
                            found: "empty type".to_string(),
                            expected: "a type after `:` in field declaration".to_string(),
                            span: colon_span,
                        }
                        .into());
                    }
                    let content = if !self.source.is_empty()
                        && type_start >= self.base
                        && type_end - self.base <= self.source.len()
                        && type_start <= type_end
                    {
                        self.source[type_start - self.base..type_end - self.base]
                            .trim()
                            .to_string()
                    } else {
                        // Parser was constructed without source — TS-style
                        // inline annotations are only available when going
                        // through `parse(source)`. Emit an empty content
                        // and let downstream type parsing fail loudly.
                        String::new()
                    };
                    self.typescript_syntax = true;
                    ts_annotation = Some(TypeAnnotation {
                        name: key_name.clone(),
                        content,
                        span: Span::new(type_start, type_end),
                        kind: AnnotationKind::Inline,
                        content_start: None,
                    });
                }

                // Initializer (optional).
                let initializer = if self.consume_if(&Token::Eq) {
                    Some(self.parse_assignment_expression()?)
                } else {
                    None
                };

                // Optional separator.
                let _ = self.consume_if(&Token::Semicolon) || self.consume_if(&Token::Comma);

                let member_span = Span::new(member_start, self.prev_span().end);

                if !declared_field_names.insert(key_name.clone()) {
                    return Err(ParseError::UnexpectedToken {
                        found: format!("duplicate field `{}`", key_name),
                        expected: "each class-body field may be declared at most once".to_string(),
                        span: member_span,
                    }
                    .into());
                }

                // Resolve annotation: TS-style wins; JSDoc-style is the
                // fallback. (Both are mutually exclusive in practice; a
                // user who writes both gets the TS-style form.)
                let annotation = ts_annotation
                    .or_else(|| self.try_get_type_annotation(self.current_span(), &key_name));

                if let Some(ann) = annotation {
                    field_annotations.insert(key_name.clone(), ann);
                }
                match initializer {
                    Some(init) => {
                        outer_names
                            .extend(crate::ast::free_idents::free_identifiers_in_expr(&init));
                        field_sets.push((key_name, init, member_span, None));
                    }
                    None => {
                        // Declaration-only: `undefined` until something
                        // sets it (its annotation, if any, is then checked
                        // against what the constructor stores).
                        field_sets.push((
                            key_name,
                            Expr::Lit {
                                value: Literal::Undefined,
                                span: member_span,
                            },
                            member_span,
                            None,
                        ));
                    }
                }
                continue;
            }

            // `get name()` / `set name(param)` — accessor property. The
            // body is a block just like a method; we emit PropDef::Getter /
            // PropDef::Setter so the object-literal machinery types the
            // result as the getter's return and the setter's assignment
            // target.
            if (key_name == "get" || key_name == "set") && matches!(self.current(), Token::Ident(_))
            {
                let is_setter = key_name == "set";
                let accessor_name = self.expect_ident()?;
                self.expect(&Token::LParen)?;
                let (params, prefix) = self.parse_parameters_with_prefix()?;
                self.expect(&Token::RParen)?;
                let body =
                    Self::prepend_param_destructuring(self.parse_function_body_block()?, prefix);
                let member_span = Span::new(member_start, self.prev_span().end);
                let accessor = if is_setter {
                    if params.len() != 1 {
                        return Err(ParseError::UnexpectedToken {
                            found: format!("{} parameters", params.len()),
                            expected: "exactly one parameter for a setter".to_string(),
                            span: member_span,
                        }
                        .into());
                    }
                    PropDef::Setter {
                        key: PropKey::Ident(accessor_name),
                        param: params.into_iter().next().unwrap().name,
                        body: Box::new(body),
                        span: member_span,
                    }
                } else {
                    if !params.is_empty() {
                        return Err(ParseError::UnexpectedToken {
                            found: format!("{} parameters", params.len()),
                            expected: "no parameters for a getter".to_string(),
                            span: member_span,
                        }
                        .into());
                    }
                    PropDef::Getter {
                        key: PropKey::Ident(accessor_name),
                        body: Box::new(body),
                        proto: true,
                        span: member_span,
                    }
                };
                method_props.push(accessor);
                continue;
            }

            // A method's annotation, `/** function m(x: T) => R */`,
            // written above it.
            // A constructor's, `/** method constructor(x: T) => Undefined */`,
            // types its parameters (see `annotate_constructor_params`).
            let method_annotation = self.try_get_type_annotation(self.current_span(), &key_name);
            if let Some(ann) = &method_annotation {
                check_method_annotation(ann, &key_name)?;
            }
            self.expect(&Token::LParen)?;
            // Default and destructuring parameters, as a plain function
            // takes them: unpacked at the top of the body.
            let (params, prefix) = self.parse_parameters_with_prefix()?;
            self.expect(&Token::RParen)?;
            if is_async {
                self.next_fn_is_async = true;
            }
            self.next_fn_is_generator = is_generator;
            let derived = std::mem::replace(
                &mut self.in_derived_ctor,
                key_name == "constructor" && base.is_some(),
            );
            let body = self.parse_function_body_block();
            self.in_derived_ctor = derived;
            let body_stmt = Self::prepend_param_destructuring(body?, prefix);
            let member_span = Span::new(member_start, self.prev_span().end);
            let body_stmt = if is_async {
                *Self::wrap_body_in_promise_resolve(Box::new(body_stmt), member_span)
            } else if is_generator {
                *Self::wrap_generator_body(Box::new(body_stmt), member_span)
            } else {
                body_stmt
            };

            if key_name == "constructor" {
                has_ctor = true;
                ctor_fields_start = field_sets.len();
                let mut params = params;
                if let Some(ann) = &method_annotation {
                    annotate_constructor_params(ann, &mut params)?;
                }
                ctor_params = params;
                // Extract field initialisations from the constructor body.
                let stmts = match &body_stmt {
                    Stmt::Block { body, .. } => body.clone(),
                    _ => vec![body_stmt.clone()],
                };
                // A `this.NAME = …` line sets a field; any other
                // statement runs where it stands, between the fields set
                // before and after it (see `ctor_stmts`). A line may have
                // a `/** this.NAME: T */` annotation directly above it
                // (after the statement before it).
                let mut after = body_stmt.span().start;
                for stmt in stmts {
                    let end = stmt.span().end;
                    for s in class_fields::split_this_sets(stmt) {
                        let field = match &s {
                            Stmt::Expr { expression, .. } => {
                                Parser::extract_this_assignment(expression)
                            }
                            _ => None,
                        };
                        match field {
                            Some((field, value, at)) => {
                                let ann = self.this_field_annotation(&field, after, s.span().start);
                                field_sets.push((field, value, at, ann));
                            }
                            None => ctor_stmts.push((field_sets.len(), s)),
                        }
                    }
                    after = after.max(end);
                }
                ctor_fields_end = Some(field_sets.len());
            } else {
                method_props.push(PropDef::Method {
                    key: PropKey::Ident(key_name),
                    params,
                    body: Box::new(body_stmt),
                    return_type_ast: None,
                    type_annotation: method_annotation,
                    proto: true,
                    span: member_span,
                });
            }

            let _ = key_span; // kept only to document where the member name lived
        }

        self.expect(&Token::RBrace)?;
        // Done parsing this class body — restore the depth.
        self.class_depth = self.class_depth.saturating_sub(1);
        let end = self.prev_span().end;
        let span = Span::new(start, end);

        // The class body's fields are set before the constructor's
        // statements run, wherever they are written.
        if let Some(at) = ctor_fields_end {
            let later = field_sets.split_off(at);
            for (before, _) in &mut ctor_stmts {
                *before += later.len();
            }
            let start = ctor_fields_start;
            ctor_fields_start += later.len();
            field_sets.splice(start..start, later);
        }

        // The class lowers to a factory taking the constructor's
        // parameters, its methods inside it, so a method would see them;
        // in JavaScript it sees the variables outside the class. Where a
        // method or a class-body field initialiser reads a name that is
        // also a constructor parameter, the two would disagree, so the
        // class is rejected.
        outer_names.extend(crate::ast::free_idents::free_identifiers_in_expr(
            &Expr::Object {
                properties: method_props.iter().chain(&statics).cloned().collect(),
                span,
            },
        ));
        if let Some(p) = ctor_params.iter().find(|p| outer_names.contains(&p.name)) {
            return Err(ParseError::Unsupported {
                feature: format!(
                    "a method or field initialiser of class `{}` reading `{}`, which is also \
                     a constructor parameter (in JavaScript it reads the `{}` outside the \
                     class, not the parameter): rename one of them",
                    name, p.name, p.name
                ),
                span,
            }
            .into());
        }
        // Likewise a name the constructor's statements declare: in the
        // factory it would be in scope for the methods.
        if let Some(n) = ctor_stmts
            .iter()
            .flat_map(|(_, st)| class_fields::declared_names(st))
            .find(|n| outer_names.contains(n))
        {
            return Err(ParseError::Unsupported {
                feature: format!(
                    "a method or field initialiser of class `{}` reading `{}`, which the \
                     constructor also declares (in JavaScript it reads the `{}` outside the \
                     class): rename one of them",
                    name, n, n
                ),
                span,
            }
            .into());
        }

        // A field and a method or getter of the same name: the instance's
        // own field would hide the prototype's member.
        let member_names: crate::fxhash::HashSet<String> = method_props
            .iter()
            .filter_map(|p| match p {
                PropDef::Method {
                    key: PropKey::Ident(n),
                    ..
                }
                | PropDef::Getter {
                    key: PropKey::Ident(n),
                    ..
                } => Some(n.clone()),
                _ => None,
            })
            .collect();
        if let Some((n, _, at, _)) = field_sets
            .iter()
            .find(|(n, _, _, _)| member_names.contains(n))
        {
            return Err(ParseError::Unsupported {
                feature: format!(
                    "a field `{}` of class `{}` with the same name as one of its methods or \
                     getters (the field would hide it)",
                    n, name
                ),
                span: *at,
            }
            .into());
        }

        // A constructor line's annotation is its field's: one field is
        // annotated once.
        for (field, _, at, ann) in &field_sets {
            let Some(ann) = ann else { continue };
            if field_annotations.contains_key(field) {
                return Err(ParseError::Unsupported {
                    feature: format!(
                        "a second annotation of the field `{}` of class `{}` (annotate it once)",
                        field, name
                    ),
                    span: *at,
                }
                .into());
            }
            field_annotations.insert(field.clone(), ann.clone());
        }

        // The base is named inside the factory (`new B(…)` and the
        // instance's `EXTEND_BASE(B, …)`), where the constructor's
        // parameters and declarations are in scope; in JavaScript
        // `super(…)` reaches the class's own base whatever they are named.
        if let Some((base, base_span)) = &base {
            let shadows = ctor_params.iter().any(|p| &p.name == base)
                || ctor_stmts
                    .iter()
                    .flat_map(|(_, st)| class_fields::declared_names(st))
                    .any(|n| &n == base);
            if shadows {
                return Err(ParseError::Unsupported {
                    feature: format!(
                        "a constructor parameter or declaration of class `{}` named `{}`, \
                         like the class's base (inty reads the base inside the constructor): \
                         rename it",
                        name, base
                    ),
                    span: *base_span,
                }
                .into());
            }
        }

        // A derived class: its constructor's leading `super(args)` makes
        // the base's instance first (the statements before it, which
        // can't use `this`, run before it), then the fields are set (see
        // `crate::types::EXTEND_BASE`).
        let mut body_stmts: Vec<Stmt> = Vec::new();
        if !statics.is_empty() {
            // Zero-width: the source has no such expression.
            let at = Span::new(end, end);
            body_stmts.push(Stmt::Expr {
                expression: Expr::Call {
                    callee: Box::new(Expr::Ident {
                        name: crate::types::STATICS.to_string(),
                        span: at,
                    }),
                    arguments: vec![Expr::Object {
                        properties: statics,
                        span: at,
                    }],
                    keywords: vec![],
                    span: at,
                },
                span: at,
            });
        }
        let mut ctor_stmts = ctor_stmts;
        if let Some((base, base_span)) = &base {
            let is_super = |st: &Stmt| -> Option<Vec<Expr>> {
                match st {
                    Stmt::Expr {
                        expression:
                            Expr::Call {
                                callee, arguments, ..
                            },
                        ..
                    } if matches!(callee.as_ref(), Expr::Ident { name, .. } if name == crate::types::SUPER_CALL) => {
                        Some(arguments.clone())
                    }
                    _ => None,
                }
            };
            let at = ctor_stmts.iter().position(|(_, st)| is_super(st).is_some());
            let (args, super_span) = match at {
                Some(i) if ctor_stmts[i].0 > ctor_fields_start => {
                    return Err(ParseError::Unsupported {
                        feature: "`this` before `super(…)` in a derived class's constructor (a \
                                  ReferenceError in JavaScript)"
                            .to_string(),
                        span: ctor_stmts[i].1.span(),
                    }
                    .into());
                }
                Some(i) => {
                    let rest = ctor_stmts.split_off(i);
                    let (_, super_stmt) = &rest[0];
                    let args = is_super(super_stmt).expect("found above");
                    let super_span = super_stmt.span();
                    // Its arguments are evaluated before there is a `this`.
                    if args.iter().any(crate::ast::free_idents::mentions_this) {
                        return Err(ParseError::Unsupported {
                            feature: "`this` in the arguments of `super(…)` (a ReferenceError \
                                      in JavaScript)"
                                .to_string(),
                            span: super_span,
                        }
                        .into());
                    }
                    for (_, st) in std::mem::take(&mut ctor_stmts) {
                        if crate::ast::free_idents::mentions_this_in_stmt(&st) {
                            return Err(ParseError::Unsupported {
                                feature: "`this` before `super(…)` in a derived class's \
                                          constructor (a ReferenceError in JavaScript)"
                                    .to_string(),
                                span: st.span(),
                            }
                            .into());
                        }
                        body_stmts.push(st);
                    }
                    ctor_stmts = rest.into_iter().skip(1).collect();
                    (args, super_span)
                }
                // No constructor: the implicit one calls `super()`. (One
                // that never calls it is an error, as in JavaScript.)
                None if !has_ctor => (vec![], *base_span),
                None => {
                    return Err(ParseError::Unsupported {
                        feature: format!(
                            "a constructor of class `{}`, which extends `{}`, without a \
                             leading `super(…)` statement",
                            name, base
                        ),
                        span,
                    }
                    .into());
                }
            };
            body_stmts.push(Stmt::Var {
                kind: VarKind::Const,
                declarations: vec![VarDeclarator {
                    name: crate::types::SUPER_LOCAL.to_string(),
                    init: Some(Expr::New {
                        callee: Box::new(Expr::Ident {
                            name: base.clone(),
                            span: *base_span,
                        }),
                        arguments: args,
                        span: super_span,
                    }),
                    type_annotation: None,
                    type_ast: None,
                    kind: VarKind::Const,
                    // Zero-width, after the base's name: no position in the
                    // source is this synthetic local (an editor's rename or
                    // hover of the base mustn't find it).
                    span: Span::new(base_span.end, base_span.end),
                }],
                span: super_span,
            });
        }

        // Set the fields one by one, as JavaScript does, each value kept
        // in a local, and build the instance from the last value of each:
        // `const $field$0 = …; …; return {x: $field$0, …, methods};`.
        let mut scope = class_fields::Scope {
            // (A derived class's field may be its base's, whose type it
            // keeps: only inference knows it.)
            closures: base.is_none(),
            ..Default::default()
        };
        for (i, (field, ..)) in field_sets.iter().enumerate() {
            scope.last_set.insert(field.clone(), i);
        }
        let mut order: Vec<String> = Vec::new();
        let mut last: crate::fxhash::HashMap<String, PropDef> = crate::fxhash::HashMap::default();
        if base.is_some() {
            scope.set.insert(
                class_fields::BASE_FIELDS.to_string(),
                class_fields::SetField::Value(crate::types::SUPER_LOCAL.to_string()),
            );
            // A method or getter of the class isn't read off the base: on
            // the instance it is the class's own, which may read a field
            // not set yet.
            for member in &member_names {
                scope
                    .set
                    .insert(member.clone(), class_fields::SetField::Member);
            }
        }
        let mut ctor_stmts = ctor_stmts.into_iter().peekable();
        for (i, (field, mut value, at, line_annotation)) in field_sets.into_iter().enumerate() {
            scope.at = i;
            while let Some((_, mut st)) = ctor_stmts.next_if(|(before, _)| *before == i) {
                class_fields::rewrite_stmt(&mut st, &scope, &name)?;
                share_fields(&mut scope, &mut last, &field_annotations, &mut body_stmts);
                body_stmts.push(st);
            }
            if !order.contains(&field) {
                order.push(field.clone());
            }
            // A whole arrow function using `this` is a method of the
            // instance, its own property.
            if matches!(value, Expr::Function { arrow: true, .. })
                && crate::ast::free_idents::mentions_this(&value)
            {
                if let Some(ann) = field_annotations.get(&field) {
                    return Err(ParseError::Unsupported {
                        feature: format!(
                            "an annotation on the arrow-function field `{}` of class `{}`, \
                             whose `this` is the instance",
                            field, name
                        ),
                        span: ann.span,
                    }
                    .into());
                }
                let Expr::Function { params, body, .. } = value else {
                    unreachable!("an arrow function");
                };
                last.insert(
                    field.clone(),
                    PropDef::Method {
                        key: PropKey::Ident(field.clone()),
                        params,
                        body,
                        return_type_ast: None,
                        type_annotation: None,
                        proto: false,
                        span: at,
                    },
                );
                scope.set.insert(field, class_fields::SetField::Arrow);
                continue;
            }
            class_fields::rewrite(&mut value, &scope, &name)?;
            share_fields(&mut scope, &mut last, &field_annotations, &mut body_stmts);
            let local = self.unused_name("$field$");
            body_stmts.push(Stmt::Var {
                kind: VarKind::Const,
                declarations: vec![VarDeclarator {
                    name: local.clone(),
                    init: Some(value),
                    // An annotated constructor line's value is checked
                    // against it, as a `const`'s is.
                    type_annotation: line_annotation,
                    type_ast: None,
                    kind: VarKind::Const,
                    span: at,
                }],
                span: at,
            });
            last.insert(
                field.clone(),
                PropDef::Property {
                    key: PropKey::Ident(field.clone()),
                    value: Expr::Ident {
                        name: local.clone(),
                        span: at,
                    },
                    type_annotation: None,
                    type_ast: None,
                    span: at,
                },
            );
            scope
                .set
                .insert(field, class_fields::SetField::Value(local));
        }

        // The statements after the last field is set: they run on the
        // complete instance. One that only reads fields (`this.x`) reads
        // their locals, as those before it do; from the first that uses
        // `this` otherwise (`this.m()`, `f(this)`, `this.x++`, a closure),
        // `this` is the instance, in a local of its own.
        scope.closures = false;
        let mut on_instance: Vec<Stmt> = Vec::new();
        let instance_local = self.unused_name(crate::types::INSTANCE_LOCAL);
        for (_, mut st) in ctor_stmts {
            if on_instance.is_empty() {
                let mut read = st.clone();
                match class_fields::rewrite_stmt(&mut read, &scope, &name) {
                    Ok(()) => {
                        body_stmts.push(read);
                        continue;
                    }
                    Err(e) if !crate::ast::free_idents::mentions_this_in_stmt(&st) => {
                        return Err(e)
                    }
                    Err(_) => {}
                }
            }
            class_fields::on_instance(&mut st, &name, &instance_local)?;
            on_instance.push(st);
        }

        // The object literal: fields first, then methods.
        let mut all_props: Vec<PropDef> = order
            .iter()
            .map(|f| {
                let mut prop = last.remove(f).expect("each field is set");
                if let PropDef::Property {
                    type_annotation, ..
                } = &mut prop
                {
                    *type_annotation = field_annotations.remove(f);
                }
                prop
            })
            .collect();
        all_props.extend(method_props);
        if let Some((base, base_span)) = &base {
            all_props.insert(
                0,
                PropDef::Spread {
                    argument: Expr::Call {
                        callee: Box::new(Expr::Ident {
                            name: crate::types::EXTEND_BASE.to_string(),
                            span: *base_span,
                        }),
                        arguments: vec![
                            Expr::Ident {
                                name: base.clone(),
                                span: *base_span,
                            },
                            Expr::Ident {
                                name: crate::types::SUPER_LOCAL.to_string(),
                                span: Span::new(base_span.end, base_span.end),
                            },
                        ],
                        keywords: vec![],
                        span: *base_span,
                    },
                    span: *base_span,
                },
            );
            // `super(…)` anywhere else (a second call, one in a nested
            // function or a method) isn't taken.
            let stray = body_stmts
                .iter()
                .chain(std::iter::once(&Stmt::Expr {
                    expression: Expr::Object {
                        properties: all_props.clone(),
                        span,
                    },
                    span,
                }))
                .any(|st| {
                    crate::ast::free_idents::free_identifiers_in_stmt(st)
                        .contains(crate::types::SUPER_CALL)
                });
            if stray {
                return Err(ParseError::Unsupported {
                    feature: "`super(…)` other than as the leading statement of a derived \
                              class's constructor"
                        .to_string(),
                    span,
                }
                .into());
            }
        }
        // The type's fields are those set in lines of their own. (A derived
        // class's may be its base's, which only its type says.)
        if base.is_none() {
            let has = |field: &str| {
                all_props.iter().any(|p| match p {
                    PropDef::Property { key, .. }
                    | PropDef::Method { key, .. }
                    | PropDef::Getter { key, .. } => {
                        matches!(key, PropKey::Ident(k) if k == field)
                    }
                    _ => false,
                })
            };
            if let Some((field, at)) =
                class_fields::instance_store(&on_instance, &instance_local, &has)
            {
                return Err(ParseError::Unsupported {
                    feature: format!(
                        "a field of class `{name}` first set inside another statement: set it in \
                         a line of the constructor before (`this.{field} = …;`, with `null` or \
                         another first value)"
                    ),
                    span: at,
                }
                .into());
            }
        }
        let instance = Expr::Object {
            properties: all_props,
            span,
        };
        if on_instance.is_empty() {
            body_stmts.push(Stmt::Return {
                argument: Some(instance),
                span,
            });
        } else {
            // Zero-width: no position in the source is this local.
            let at = Span::new(end, end);
            body_stmts.push(Stmt::Var {
                kind: VarKind::Const,
                declarations: vec![VarDeclarator {
                    name: instance_local.clone(),
                    init: Some(instance),
                    type_annotation: None,
                    type_ast: None,
                    kind: VarKind::Const,
                    span: at,
                }],
                span: at,
            });
            body_stmts.extend(on_instance);
            body_stmts.push(Stmt::Return {
                argument: Some(Expr::Ident {
                    name: instance_local.clone(),
                    span: at,
                }),
                span: at,
            });
        }
        let body_block = Stmt::Block {
            body: body_stmts,
            span,
        };

        self.class_decls.push(span);
        Ok(Stmt::FunctionDecl {
            name,
            params: ctor_params,
            body: Box::new(body_block),
            type_annotation: None,
            return_type_ast: None,
            name_span,
            span,
        })
    }

    /// A static member of class `class`, after `static`: a method (`async`
    /// and generator ones too) or a getter, as an object literal's member.
    /// Its `this` is the class it is called on, which inty has no type for
    /// there, so it may not use it (the class's name says the same).
    fn parse_static_member(&mut self, class: &str, start: usize) -> Result<PropDef> {
        let unsupported = |feature: String, span: Span| -> crate::error::IntyError {
            ParseError::Unsupported { feature, span }.into()
        };
        let next = |p: &Self| p.tokens.get(p.pos + 1).map(|t| t.value.clone());
        if self.check(&Token::LBrace) {
            return Err(unsupported(
                format!("a `static {{ … }}` block in class `{class}`"),
                self.current_span(),
            ));
        }
        let is_async = self.check(&Token::Async)
            && !matches!(
                next(self),
                Some(Token::LParen | Token::Eq | Token::Semicolon | Token::Colon | Token::RBrace)
            );
        if is_async {
            self.advance();
        }
        let is_generator = self.consume_if(&Token::Star);
        let accessor = match self.current() {
            Token::Ident(kw)
                if (kw == "get" || kw == "set")
                    && !matches!(
                        next(self),
                        Some(
                            Token::LParen
                                | Token::Eq
                                | Token::Semicolon
                                | Token::Colon
                                | Token::RBrace
                        )
                    ) =>
            {
                Some(kw.clone())
            }
            _ => None,
        };
        if accessor.is_some() {
            self.advance();
        }
        if self.check_private() {
            return Err(unsupported(
                format!("a private static member of class `{class}`"),
                self.current_span(),
            ));
        }
        let name = self.expect_ident_or_keyword()?;
        let name_span = self.prev_span();
        if is_generator && (is_async || accessor.is_some()) || is_async && accessor.is_some() {
            return Err(unsupported(
                "an async generator, or an async or generator accessor".to_string(),
                name_span,
            ));
        }
        if accessor.as_deref() == Some("set") {
            return Err(unsupported(
                format!(
                    "a setter (`static set {name}(…)`): inty doesn't model accessors that run \
                     on a store"
                ),
                name_span,
            ));
        }
        if !self.check(&Token::LParen) {
            return Err(unsupported(
                format!(
                    "a static field (`static {name}`) of class `{class}`: declare a `const` or \
                     `let` beside the class"
                ),
                name_span,
            ));
        }
        // JavaScript throws where the class is defined.
        if name == "prototype" {
            return Err(unsupported(
                "a static member named `prototype` (a TypeError in JavaScript)".to_string(),
                name_span,
            ));
        }
        let annotation = self.try_get_type_annotation(self.current_span(), &name);
        if let Some(ann) = &annotation {
            check_method_annotation(ann, &name)?;
        }
        self.expect(&Token::LParen)?;
        let (params, prefix) = self.parse_parameters_with_prefix()?;
        self.expect(&Token::RParen)?;
        if accessor.is_some() && !params.is_empty() {
            return Err(ParseError::UnexpectedToken {
                found: "parameter".to_string(),
                expected: "() (getters take no arguments)".to_string(),
                span: name_span,
            }
            .into());
        }
        self.next_fn_is_async = is_async;
        self.next_fn_is_generator = is_generator;
        let mut body = Self::prepend_param_destructuring(self.parse_function_body_block()?, prefix);
        let span = Span::new(start, self.prev_span().end);
        let mut this = None;
        let mut find = |e: &mut Expr| {
            this.get_or_insert(e.span());
        };
        let mut params = params;
        for d in params.iter_mut().filter_map(|p| p.default.as_mut()) {
            crate::ast::visit::own_this_in_expr(d, &mut find);
        }
        crate::ast::visit::own_this(&mut body, &mut find);
        if let Some(at) = this {
            return Err(unsupported(
                format!("`this` in the static member `{name}` of class `{class}`: write `{class}`"),
                at,
            ));
        }
        let key = PropKey::Ident(name);
        // Not enumerable, as a method of the prototype isn't: a spread of
        // the class doesn't copy it.
        if accessor.is_some() {
            return Ok(PropDef::Getter {
                key,
                body: Box::new(body),
                proto: true,
                span,
            });
        }
        let body = if is_async {
            Self::wrap_body_in_promise_resolve(Box::new(body), span)
        } else if is_generator {
            Self::wrap_generator_body(Box::new(body), span)
        } else {
            Box::new(body)
        };
        Ok(PropDef::Method {
            key,
            params,
            body,
            return_type_ast: None,
            type_annotation: annotation,
            proto: true,
            span,
        })
    }

    /// A name the source doesn't have, starting with `prefix`.
    fn unused_name(&mut self, prefix: &str) -> String {
        loop {
            let name = format!("{prefix}{}", self.temp_counter);
            self.temp_counter += 1;
            if !self.dollar_names.contains(&name) {
                return name;
            }
        }
    }

    fn check_private(&self) -> bool {
        matches!(self.current(), Token::PrivateIdent(_))
    }

    /// The `/** this.FIELD: T */` annotation written between `after` and
    /// `before` (directly above a constructor's `this.FIELD = …` line),
    /// marked as taken.
    fn this_field_annotation(
        &mut self,
        field: &str,
        after: usize,
        before: usize,
    ) -> Option<TypeAnnotation> {
        let name = format!("this.{field}");
        let ann = self
            .type_annotations
            .iter()
            .rev()
            .find(|a| a.name == name && a.span.start >= after && a.span.end <= before)?
            .clone();
        self.this_annotations_used.insert(ann.span.start);
        Some(ann)
    }

    /// Match `this.FIELD = EXPR` exactly and return `(FIELD, EXPR, span)`.
    /// Any other expression returns None.
    fn extract_this_assignment(expr: &Expr) -> Option<(String, Expr, Span)> {
        if let Expr::Assign {
            op: AssignOp::Assign,
            left,
            right,
            span,
        } = expr
        {
            if let Expr::Member {
                object, property, ..
            } = left.as_ref()
            {
                if matches!(object.as_ref(), Expr::This { .. }) {
                    return Some((property.clone(), (**right).clone(), *span));
                }
            }
        }
        None
    }

    /// Parse `export function foo(...){ ... }` or, when `is_async` is
    /// true, `export async function foo(...){ ... }`. Shared between
    /// the two `parse_export_declaration` arms; the async path runs
    /// the body through `wrap_body_in_promise_resolve` so the
    /// exported function's return type ends up as `Promise<T>`,
    /// matching the non-exported `async function` rule.
    fn parse_export_function_declaration(&mut self, start: usize, is_async: bool) -> Result<Stmt> {
        let func_start = self.current_span();
        self.advance(); // consume `function`
        if is_async {
            self.next_fn_is_async = true;
        }
        let generator = self.parse_generator_star()?;
        self.next_fn_is_async = false;
        let name = self.expect_ident()?;
        let name_span = self.prev_span();
        let type_annotation = self.try_get_type_annotation_for_function(func_start, &name);
        self.expect(&Token::LParen)?;
        // Use `parse_parameters_with_prefix` so destructuring patterns
        // and rest/default parameters work in `export function`
        // declarations the same way they do for plain ones.
        let (params, prefix) = self.parse_parameters_with_prefix()?;
        self.expect(&Token::RParen)?;
        if is_async {
            // Tell `parse_function_body_block` to track an enclosing
            // async context so `await` inside this body is legal.
            self.next_fn_is_async = true;
        }
        self.next_fn_is_generator = generator;
        let body_block = self.parse_function_body_block()?;
        let body = Box::new(Self::prepend_param_destructuring(body_block, prefix));
        let body = if is_async {
            // Reuse the same Promise.resolve(IIFE) wrapping the
            // non-exported async path uses, so inference produces
            // `(...) => Promise<T>` without any new rules.
            Self::wrap_body_in_promise_resolve(body, func_start)
        } else if generator {
            Self::wrap_generator_body(body, Span::new(start, self.prev_span().end))
        } else {
            body
        };
        let func_span = Span::new(start, self.prev_span().end);
        Ok(Stmt::Export {
            declaration: ExportDecl::Function {
                name,
                params,
                body,
                type_annotation,
                name_span: Some(name_span),
                span: func_span,
            },
            span: func_span,
        })
    }

    /// Wrap an `async function` declaration so its return type becomes
    /// `Promise<T>`. The body is lifted into an IIFE and handed to
    /// `Promise.resolve`, turning `async function foo(x) { return x + 1; }`
    /// into `function foo(x) { return Promise.resolve((() => { return x + 1; })()); }`.
    ///
    /// Inference then types `foo` as `(T) => Promise<T>` with no extra
    /// cases. `await e` inside the original body continues to be
    /// expressed via `UnaryOp::Await`, which the inference rule for
    /// unary ops turns into the inner type of its operand's `Promise<T>`.
    fn make_async_function_decl(decl: Stmt) -> Stmt {
        if let Stmt::FunctionDecl {
            name,
            params,
            body,
            type_annotation,
            return_type_ast,
            name_span,
            span,
        } = decl
        {
            let new_body = Self::wrap_body_in_promise_resolve(body, span);
            Stmt::FunctionDecl {
                name,
                params,
                body: new_body,
                type_annotation,
                return_type_ast,
                name_span,
                span,
            }
        } else {
            decl
        }
    }

    fn wrap_body_in_promise_resolve(mut body: Box<Stmt>, span: Span) -> Box<Stmt> {
        // `return e` gives the promise `e`'s value, or the value of the
        // promise `e` is (as `then`'s callback does): each is marked.
        Self::mark_async_returns(&mut body);
        // (() => { ...body... })(): an arrow, so the body keeps the
        // function's own `this` (an async method reads its instance).
        let iife = Expr::Function {
            name: None,
            params: vec![],
            body,
            type_annotation: None,
            arrow: true,
            span,
        };
        let iife_call = Expr::Call {
            callee: Box::new(iife),
            arguments: vec![],
            keywords: vec![],
            span,
        };
        // Promise.resolve(<iife_call>)
        let resolve_call = Expr::Call {
            callee: Box::new(Expr::Member {
                object: Box::new(Expr::Ident {
                    name: "Promise".to_string(),
                    span,
                }),
                property: "resolve".to_string(),
                span,
            }),
            arguments: vec![iife_call],
            keywords: vec![],
            span,
        };
        // { return <resolve_call>; }
        Box::new(Stmt::Block {
            body: vec![Stmt::Return {
                argument: Some(resolve_call),
                span,
            }],
            span,
        })
    }

    /// Rewrite each `return e` of an `async` body (not of a function
    /// nested in it) to `return ASYNC_RETURN(e)` (see
    /// [`crate::types::ASYNC_RETURN`]).
    fn mark_async_returns(stmt: &mut Stmt) {
        match stmt {
            Stmt::Return {
                argument: Some(arg),
                ..
            } => {
                let span = arg.span();
                let value = std::mem::replace(
                    arg,
                    Expr::Lit {
                        value: Literal::Undefined,
                        span,
                    },
                );
                *arg = Expr::Call {
                    callee: Box::new(Expr::Ident {
                        name: crate::types::ASYNC_RETURN.to_string(),
                        span,
                    }),
                    arguments: vec![value],
                    keywords: vec![],
                    span,
                };
            }
            Stmt::Block { body, .. } => body.iter_mut().for_each(Self::mark_async_returns),
            Stmt::If {
                consequent,
                alternate,
                ..
            } => {
                Self::mark_async_returns(consequent);
                if let Some(alt) = alternate {
                    Self::mark_async_returns(alt);
                }
            }
            Stmt::While { body, .. }
            | Stmt::DoWhile { body, .. }
            | Stmt::For { body, .. }
            | Stmt::ForIn { body, .. }
            | Stmt::ForOf { body, .. }
            | Stmt::Labeled { body, .. } => Self::mark_async_returns(body),
            Stmt::Try {
                block,
                handler,
                finalizer,
                ..
            } => {
                Self::mark_async_returns(block);
                if let Some(h) = handler {
                    Self::mark_async_returns(&mut h.body);
                }
                if let Some(f) = finalizer {
                    Self::mark_async_returns(f);
                }
            }
            Stmt::Switch { cases, .. } => {
                for case in cases {
                    case.consequent
                        .iter_mut()
                        .for_each(Self::mark_async_returns);
                }
            }
            // A nested function's `return`s are its own.
            _ => {}
        }
    }

    fn parse_function_declaration(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        let func_span = self.current_span();

        self.expect(&Token::Function)?;
        let generator = self.parse_generator_star()?;

        let name = self.expect_ident()?;
        let name_span = self.prev_span();

        // Check for type annotation that matches this function name
        let type_annotation = self.try_get_type_annotation_for_function(func_span, &name);

        self.expect(&Token::LParen)?;
        let (params, prefix) = self.parse_parameters_with_prefix()?;
        self.expect(&Token::RParen)?;

        self.next_fn_is_generator = generator;
        let body = Box::new(Self::prepend_param_destructuring(
            self.parse_function_body_block()?,
            prefix,
        ));
        let body = if generator {
            Self::wrap_generator_body(body, Span::new(start, self.prev_span().end))
        } else {
            body
        };

        Ok(Stmt::FunctionDecl {
            name,
            params,
            body,
            type_annotation,
            return_type_ast: None,
            name_span: Some(name_span),
            span: Span::new(start, self.prev_span().end),
        })
    }

    /// Parse a comma-separated parameter list. A parameter may be a plain
    /// identifier or a destructuring pattern; pattern parameters synthesise
    /// a fresh temp name in the returned name list and emit the
    /// corresponding destructuring into `prefix_stmts`, which callers
    /// prepend to the function body.
    fn parse_parameters_with_prefix(&mut self) -> Result<(Vec<Param>, Vec<Stmt>)> {
        self.without_class_expressions("a parameter's default", Self::parse_parameter_list)
    }

    fn parse_parameter_list(&mut self) -> Result<(Vec<Param>, Vec<Stmt>)> {
        let mut params = Vec::new();
        let mut prefix = Vec::new();

        if !self.check(&Token::RParen) {
            loop {
                if self.check(&Token::LBrace) || self.check(&Token::LBracket) {
                    let pattern_start = self.current_span().start;
                    let pattern = self.parse_pattern()?;
                    let pattern_end = self.prev_span().end;
                    let pattern_span = Span::new(pattern_start, pattern_end);
                    let annotated = self.param_annotation();
                    let temp = self.fresh_temp_name();
                    // `{a = 1} = {}`: a default for the whole argument,
                    // typed as a plain parameter's default is (below).
                    let defaulted = self.consume_if(&Token::Eq);
                    if defaulted {
                        let default_expr = self.parse_assignment_expression()?;
                        prefix.push(Self::param_default(&temp, pattern_span, default_expr));
                    }
                    let mut decls = Vec::new();
                    self.desugar_pattern(
                        &pattern,
                        Expr::Ident {
                            name: temp.clone(),
                            span: pattern_span,
                        },
                        VarKind::Var,
                        &mut decls,
                    );
                    prefix.push(Stmt::Var {
                        kind: VarKind::Var,
                        declarations: decls,
                        span: pattern_span,
                    });
                    // The synthesised temp has no source name, so we
                    // anchor its span at the pattern's start. Editors
                    // hovering on the pattern still see something.
                    params.push(if defaulted {
                        Param::optional(temp, pattern_span)
                    } else {
                        Param::new(temp, pattern_span)
                    });
                    params.last_mut().expect("just pushed").type_ast = annotated;
                } else if self.check(&Token::DotDotDot) {
                    // `...args` rest parameter, the last: lowered to
                    // `REST_PARAMS` optional parameters, collected into
                    // `args` at the start of the body (see
                    // `crate::types::REST_ARGS`).
                    let dots_span = self.current_span();
                    self.advance();
                    let name = self.expect_ident()?;
                    let span = Span::new(dots_span.start, self.prev_span().end);
                    if !self.check(&Token::RParen) {
                        return Err(ParseError::UnexpectedToken {
                            found: format!("{:?}", self.current()),
                            expected: ") (a rest parameter is the last)".to_string(),
                            span: self.current_span(),
                        }
                        .into());
                    }
                    let names: Vec<String> = (0..crate::types::REST_PARAMS)
                        .map(|i| crate::types::rest_param_name(&name, i))
                        .collect();
                    for n in &names {
                        params.push(Param::optional(n.clone(), span));
                    }
                    let collect = Expr::Call {
                        callee: Box::new(Expr::Ident {
                            name: crate::types::REST_ARGS.to_string(),
                            span,
                        }),
                        arguments: names
                            .iter()
                            .map(|n| Expr::Ident {
                                name: n.clone(),
                                span,
                            })
                            .collect(),
                        keywords: vec![],
                        span,
                    };
                    let name_span = Span::new(dots_span.start + 3, span.end);
                    prefix.insert(
                        0,
                        Stmt::Var {
                            kind: VarKind::Let,
                            declarations: vec![VarDeclarator {
                                name,
                                init: Some(collect),
                                type_annotation: None,
                                type_ast: None,
                                kind: VarKind::Let,
                                span: name_span,
                            }],
                            span,
                        },
                    );
                    break;
                } else {
                    let name_span = self.current_span();
                    let name = self.expect_ident()?;
                    let actual_span = Span::new(name_span.start, name_span.start + name.len());
                    let annotated = self.param_annotation();
                    // `param = expr` — default value. The parameter is
                    // optional (`Param::optional`): a call may leave it
                    // out. The default constrains the parameter's type
                    // to match the default's type, and type-checks the
                    // default expression: it lowers to a dead `if
                    // (false) { param = default; }` block at the start
                    // of the body. The branch never executes at runtime
                    // (so the default doesn't clobber the caller's
                    // value when the dynamics interpreter runs the
                    // function), but inference still walks into it,
                    // which unifies the param's type variable with the
                    // default's type via the assignment. Inside the
                    // body the parameter is the default's type, never
                    // `undefined`.
                    let defaulted = self.consume_if(&Token::Eq);
                    if defaulted {
                        let default_expr = self.parse_assignment_expression()?;
                        prefix.push(Self::param_default(&name, actual_span, default_expr));
                    }
                    params.push(if defaulted {
                        Param::optional(name, actual_span)
                    } else {
                        Param::new(name, actual_span)
                    });
                    params.last_mut().expect("just pushed").type_ast = annotated;
                }

                if !self.consume_if(&Token::Comma) {
                    break;
                }
            }
        }

        Ok((params, prefix))
    }

    /// A parameter's own annotation, `(x /*: T */) => …`: the inline one
    /// between what was just consumed and the token that comes next.
    fn param_annotation(&self) -> Option<crate::types::TypeAst> {
        let (from, to) = (self.prev_span().end, self.current_span().start);
        let first = self
            .type_annotations
            .partition_point(|a| a.span.start < from);
        let ann = self.type_annotations.get(first)?;
        (ann.kind == AnnotationKind::Inline && ann.span.end <= to).then(|| {
            crate::types::TypeAst::Annotation {
                text: ann.content.clone(),
                start: ann.content_start,
            }
        })
    }

    /// The dead `if (false) { param = default; }` a parameter's default
    /// lowers to (see `parse_parameters_with_prefix`).
    fn param_default(name: &str, span: Span, default_expr: Expr) -> Stmt {
        let default_span = default_expr.span();
        let assign = Stmt::Expr {
            expression: Expr::Assign {
                op: AssignOp::Assign,
                left: Box::new(Expr::Ident {
                    name: name.to_string(),
                    span,
                }),
                right: Box::new(default_expr),
                span: default_span,
            },
            span: default_span,
        };
        Stmt::If {
            test: Expr::Lit {
                value: Literal::Boolean(false),
                span,
            },
            consequent: Box::new(Stmt::Block {
                body: vec![assign],
                span: default_span,
            }),
            alternate: None,
            span: default_span,
        }
    }

    /// Parse a function body block, establishing a fresh async context.
    /// The body starts in an async context iff `next_fn_is_async` was set
    /// by the caller (e.g. the `async function` arm) — every other path
    /// starts at async_depth = 0, so `await` inside a plain function
    /// nested in an async one correctly errors.
    fn parse_function_body_block(&mut self) -> Result<Stmt> {
        let saved = self.async_depth;
        let saved_generator = self.in_generator;
        let is_async = std::mem::replace(&mut self.next_fn_is_async, false);
        self.in_generator = std::mem::replace(&mut self.next_fn_is_generator, false);
        self.async_depth = if is_async { 1 } else { 0 };
        let result = self.parse_block_statement();
        self.async_depth = saved;
        self.in_generator = saved_generator;
        result
    }

    /// After `function`: a `*` makes it a generator (see
    /// [`Self::wrap_generator_body`]). An `async` one isn't taken. The
    /// caller says so (`next_fn_is_generator`) right before the body, not
    /// here: a function in a parameter's default is parsed in between.
    fn parse_generator_star(&mut self) -> Result<bool> {
        if !self.check(&Token::Star) {
            return Ok(false);
        }
        let span = self.current_span();
        self.advance();
        if self.next_fn_is_async {
            return Err(ParseError::Unsupported {
                feature: "an async generator function (`async function*`)".to_string(),
                span,
            }
            .into());
        }
        Ok(true)
    }

    /// A generator's body `{ … }` as inference reads it:
    /// `{ return GENERATOR(() => { … }); }` (see
    /// [`crate::types::GENERATOR`]), its `yield e` already
    /// `YIELD(e)`. An arrow, so the body keeps the function's `this`.
    fn wrap_generator_body(body: Box<Stmt>, span: Span) -> Box<Stmt> {
        let arrow = Expr::Function {
            name: None,
            params: vec![],
            body,
            type_annotation: None,
            arrow: true,
            span,
        };
        let call = Expr::Call {
            callee: Box::new(Expr::Ident {
                name: crate::types::GENERATOR.to_string(),
                span,
            }),
            arguments: vec![arrow],
            keywords: vec![],
            span,
        };
        Box::new(Stmt::Block {
            body: vec![Stmt::Return {
                argument: Some(call),
                span,
            }],
            span,
        })
    }

    /// `yield`, `yield e` or `yield* e` in a generator's body: a call of
    /// [`crate::types::YIELD`] (or [`crate::types::YIELD_STAR`]) with the
    /// value, if any.
    fn parse_yield_expression(&mut self) -> Result<Expr> {
        let start = self.current_span().start;
        self.advance(); // `yield`
        let delegate = self.consume_if(&Token::Star);
        // A line break after a bare `yield` ends it (ASI), as after
        // `return`: `yield\n1` yields `undefined`, then evaluates `1`.
        let ends = (!delegate && self.line_terminator_before_current())
            || matches!(
                self.current(),
                Token::RParen
                    | Token::RBracket
                    | Token::RBrace
                    | Token::Comma
                    | Token::Semicolon
                    | Token::Colon
                    | Token::Eof
            );
        let arguments = if ends && !delegate {
            vec![]
        } else {
            vec![self.parse_assignment_expression()?]
        };
        let span = Span::new(start, self.prev_span().end);
        let name = if delegate {
            crate::types::YIELD_STAR
        } else {
            crate::types::YIELD
        };
        Ok(Expr::Call {
            callee: Box::new(Expr::Ident {
                name: name.to_string(),
                span: Span::new(start, start + 5),
            }),
            arguments,
            keywords: vec![],
            span,
        })
    }

    /// Thin wrapper for sites that know they don't have patterns (e.g.
    /// the deliberately-restricted class constructor parameters).
    fn parse_parameters(&mut self) -> Result<Vec<Param>> {
        let (params, prefix) = self.parse_parameters_with_prefix()?;
        if !prefix.is_empty() {
            let span = prefix[0].span();
            return Err(ParseError::UnexpectedToken {
                found: "destructuring pattern".to_string(),
                expected: "plain parameter name".to_string(),
                span,
            }
            .into());
        }
        Ok(params)
    }

    /// Given a function body and any destructuring statements synthesised
    /// from pattern parameters, prepend them inside the body's block.
    fn prepend_param_destructuring(body: Stmt, prefix: Vec<Stmt>) -> Stmt {
        if prefix.is_empty() {
            return body;
        }
        match body {
            Stmt::Block {
                body: mut stmts,
                span,
            } => {
                let mut new_stmts = prefix;
                new_stmts.append(&mut stmts);
                Stmt::Block {
                    body: new_stmts,
                    span,
                }
            }
            other => {
                let span = other.span();
                let mut new_stmts = prefix;
                new_stmts.push(other);
                Stmt::Block {
                    body: new_stmts,
                    span,
                }
            }
        }
    }

    fn parse_if_statement(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::If)?;
        self.expect(&Token::LParen)?;

        let test = self.parse_expression()?;

        self.expect(&Token::RParen)?;

        let consequent = Box::new(self.parse_statement()?);

        let alternate = if self.consume_if(&Token::Else) {
            Some(Box::new(self.parse_statement()?))
        } else {
            None
        };

        let end = alternate
            .as_ref()
            .map(|s| s.span().end)
            .unwrap_or(consequent.span().end);

        Ok(Stmt::If {
            test,
            consequent,
            alternate,
            span: Span::new(start, end),
        })
    }

    fn parse_while_statement(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::While)?;
        self.expect(&Token::LParen)?;

        let test = self.parse_expression()?;

        self.expect(&Token::RParen)?;

        let body = Box::new(self.parse_statement()?);

        Ok(Stmt::While {
            test,
            body,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_do_while_statement(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::Do)?;

        let body = Box::new(self.parse_statement()?);

        self.expect(&Token::While)?;
        self.expect(&Token::LParen)?;

        let test = self.parse_expression()?;

        self.expect(&Token::RParen)?;
        self.consume_semicolon();

        Ok(Stmt::DoWhile {
            body,
            test,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_for_statement(&mut self) -> Result<Stmt> {
        self.without_class_expressions("the head of a `for`", Self::parse_for)
    }

    fn parse_for(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::For)?;
        self.expect(&Token::LParen)?;

        // Parse init.
        let init_or_lhs = if self.check(&Token::Var)
            || self.check(&Token::Let)
            || self.check(&Token::Const)
        {
            let var_start = self.current_span().start;
            let kind = match self.current() {
                Token::Let => VarKind::Let,
                Token::Const => VarKind::Const,
                _ => VarKind::Var,
            };
            self.advance();

            // `for (let {a, b} of arr) { ... }` — a destructuring pattern
            // on the LHS. We desugar to a for-of over a synthesised temp,
            // prepending a destructuring declaration at the top of the
            // loop body so the pattern's bindings are in scope.
            if self.check(&Token::LBrace) || self.check(&Token::LBracket) {
                let pattern = self.parse_pattern()?;
                if self.check(&Token::In) || self.check_word("of") {
                    let is_of = self.check_word("of");
                    self.advance();
                    let right = self.parse_expression()?;
                    self.expect(&Token::RParen)?;
                    let body = self.parse_statement()?;

                    let temp = self.fresh_temp_name();
                    let pattern_span = Span::new(var_start, self.prev_span().end);
                    // Build the destructuring declarations, initialised from
                    // the synthesised temp name.
                    let mut destr_decls = Vec::new();
                    self.desugar_pattern(
                        &pattern,
                        Expr::Ident {
                            name: temp.clone(),
                            span: pattern_span,
                        },
                        kind,
                        &mut destr_decls,
                    );
                    let destr_stmt = Stmt::Var {
                        kind,
                        declarations: destr_decls,
                        span: pattern_span,
                    };

                    // Prepend the destructuring to the body.
                    let new_body = match body {
                        Stmt::Block {
                            body: mut body_stmts,
                            span: body_span,
                        } => {
                            let mut new_stmts = Vec::with_capacity(body_stmts.len() + 1);
                            new_stmts.push(destr_stmt);
                            new_stmts.append(&mut body_stmts);
                            Stmt::Block {
                                body: new_stmts,
                                span: body_span,
                            }
                        }
                        other => {
                            let body_span = other.span();
                            Stmt::Block {
                                body: vec![destr_stmt, other],
                                span: body_span,
                            }
                        }
                    };

                    let for_span = Span::new(start, self.prev_span().end);
                    return if is_of {
                        Ok(Stmt::ForOf {
                            left: ForInLhs::VarDecl(temp, None, pattern_span, kind),
                            right,
                            body: Box::new(new_body),
                            span: for_span,
                        })
                    } else {
                        Ok(Stmt::ForIn {
                            left: ForInLhs::VarDecl(temp, None, pattern_span, kind),
                            right,
                            body: Box::new(new_body),
                            span: for_span,
                        })
                    };
                } else {
                    // Destructuring in a C-style `for (init; test; update)`
                    // head would bind names only used for one iteration,
                    // which rarely makes sense. Reject and point the user
                    // at the for-of form.
                    let span = self.current_span();
                    return Err(ParseError::UnexpectedToken {
                        found: format!("{}", self.current()),
                        expected: "'of' or 'in' (destructuring pattern is only supported in for-of/for-in)".to_string(),
                        span,
                    }
                    .into());
                }
            }

            let name_start = self.current_span().start;
            let name = self.expect_ident()?;
            let var_end = self.prev_span().end;
            let type_annotation = self.try_get_type_annotation(self.current_span(), &name);
            // The for-in/of LHS span is just the name's source range, so
            // the resolver records the def at the identifier (not at the
            // `let`/`var` keyword).
            let var_span = Span::new(name_start, var_end);

            // Check for for-in/of
            if self.check(&Token::In) || self.check_word("of") {
                let is_of = self.check_word("of");
                self.advance();

                let right = self.parse_expression()?;
                self.expect(&Token::RParen)?;

                let body = Box::new(self.parse_statement()?);

                return if is_of {
                    Ok(Stmt::ForOf {
                        left: ForInLhs::VarDecl(name, type_annotation, var_span, kind),
                        right,
                        body,
                        span: Span::new(start, self.prev_span().end),
                    })
                } else {
                    Ok(Stmt::ForIn {
                        left: ForInLhs::VarDecl(name, type_annotation, var_span, kind),
                        right,
                        body,
                        span: Span::new(start, self.prev_span().end),
                    })
                };
            }

            // Regular for loop with var
            let init = if self.consume_if(&Token::Eq) {
                Some(self.parse_assignment_expression()?)
            } else {
                None
            };

            let mut declarations = vec![VarDeclarator {
                name,
                init,
                type_annotation,
                type_ast: None,
                kind,
                // Match `parse_var_declarator`: declarator span starts at
                // the name, not the `let`/`var` keyword. `name_span_from_decl`
                // takes `span.start..span.start + name.len()`, so the
                // resolver lands the def on the identifier.
                span: Span::new(name_start, self.prev_span().end),
            }];

            while self.consume_if(&Token::Comma) {
                declarations.push(self.parse_var_declarator(kind)?);
            }

            Some(ForInit::VarDecl(declarations))
        } else if self.check(&Token::Semicolon) {
            None
        } else {
            // Use no_in to prevent 'in' being parsed as binary operator
            let expr = self.parse_expression_no_in()?;

            // Check for for-in/of
            if self.check(&Token::In) || self.check_word("of") {
                if matches!(expr, Expr::Array { .. } | Expr::Object { .. })
                    && Self::expr_to_pattern(&expr).is_some_and(|p| p.has_place())
                {
                    return Err(ParseError::InvalidAssignmentTarget { span: expr.span() }.into());
                }
                let is_of = self.check_word("of");
                self.advance();

                let right = self.parse_expression()?;
                self.expect(&Token::RParen)?;

                let body = Box::new(self.parse_statement()?);

                return if is_of {
                    Ok(Stmt::ForOf {
                        left: ForInLhs::Expr(expr),
                        right,
                        body,
                        span: Span::new(start, self.prev_span().end),
                    })
                } else {
                    Ok(Stmt::ForIn {
                        left: ForInLhs::Expr(expr),
                        right,
                        body,
                        span: Span::new(start, self.prev_span().end),
                    })
                };
            }

            Some(ForInit::Expr(expr))
        };

        // Regular for loop
        self.expect(&Token::Semicolon)?;

        let test = if self.check(&Token::Semicolon) {
            None
        } else {
            Some(self.parse_expression()?)
        };

        self.expect(&Token::Semicolon)?;

        let update = if self.check(&Token::RParen) {
            None
        } else {
            Some(self.parse_expression()?)
        };

        self.expect(&Token::RParen)?;

        let body = Box::new(self.parse_statement()?);

        Ok(Stmt::For {
            init: init_or_lhs,
            test,
            update,
            body,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_return_statement(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::Return)?;

        // ASI: a line terminator between `return` and the next token
        // ends the statement here, regardless of whether the following
        // token could start an expression. This is what makes
        //
        //   if (reset) return
        //   const x = 1;
        //
        // parse correctly — without ASI, `return const x = 1` is a
        // parse error because `const` isn't an expression starter.
        // The block-end and end-of-input cases are also covered.
        let argument = if self.check(&Token::Semicolon)
            || self.check(&Token::RBrace)
            || self.is_at_end()
            || self.line_terminator_before_current()
        {
            None
        } else {
            Some(self.parse_expression()?)
        };
        self.consume_semicolon();

        Ok(Stmt::Return {
            argument,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_throw_statement(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::Throw)?;

        // ASI: `throw` is one of the few statements where a line
        // terminator after the keyword is a syntax error in JS — it's
        // actively rejected, not silently treated as `throw;` (because
        // `throw;` itself is illegal). We mirror that: the next token
        // must be on the same line.
        if self.line_terminator_before_current() {
            let span = self.current_span();
            return Err(ParseError::UnexpectedToken {
                found: "line terminator".to_string(),
                expected: "expression on the same line as `throw`".to_string(),
                span,
            }
            .into());
        }
        let argument = self.parse_expression()?;
        self.consume_semicolon();

        Ok(Stmt::Throw {
            argument,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_try_statement(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::Try)?;

        let block = Box::new(self.parse_block_statement()?);

        let handler = if self.consume_if(&Token::Catch) {
            let catch_start = self.prev_span().start;
            // ES2019 optional binding: `catch {}` is shorthand for
            // `catch (e) {}` with the parameter unused. Synthesise a
            // unique name so downstream inference doesn't try to use
            // an empty string and the binding doesn't collide with
            // user-written names.
            let param = if self.check(&Token::LBrace) {
                let synth = format!("$catch${}", self.temp_counter);
                self.temp_counter += 1;
                synth
            } else {
                self.expect(&Token::LParen)?;
                let p = self.expect_ident()?;
                self.expect(&Token::RParen)?;
                p
            };
            let body = Box::new(self.parse_block_statement()?);

            Some(CatchClause {
                param,
                body,
                span: Span::new(catch_start, self.prev_span().end),
            })
        } else {
            None
        };

        let finalizer = if self.consume_if(&Token::Finally) {
            Some(Box::new(self.parse_block_statement()?))
        } else {
            None
        };

        Ok(Stmt::Try {
            block,
            handler,
            finalizer,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_switch_statement(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::Switch)?;
        self.expect(&Token::LParen)?;

        let discriminant = self.parse_expression()?;

        self.expect(&Token::RParen)?;
        self.expect(&Token::LBrace)?;

        let mut cases = Vec::new();

        while !self.check(&Token::RBrace) && !self.is_at_end() {
            let case_start = self.current_span().start;

            let test = if self.consume_if(&Token::Case) {
                Some(self.without_class_expressions("a `case`", Self::parse_expression)?)
            } else {
                self.expect(&Token::Default)?;
                None
            };

            self.expect(&Token::Colon)?;

            let mut consequent = Vec::new();
            while !self.check(&Token::Case)
                && !self.check(&Token::Default)
                && !self.check(&Token::RBrace)
                && !self.is_at_end()
            {
                self.parse_statement_into(&mut consequent)?;
            }

            let case_end = consequent
                .last()
                .map(|s| s.span().end)
                .unwrap_or(self.prev_span().end);

            cases.push(SwitchCase {
                test,
                consequent,
                span: Span::new(case_start, case_end),
            });
        }

        self.expect(&Token::RBrace)?;

        Ok(Stmt::Switch {
            discriminant,
            cases,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_break_statement(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::Break)?;

        // ASI: a line terminator between `break` and the label ends
        // the statement immediately (no label).
        let label = if self.line_terminator_before_current() {
            None
        } else if let Token::Ident(name) = self.current() {
            let name = name.clone();
            self.advance();
            Some(name)
        } else {
            None
        };

        self.consume_semicolon();

        Ok(Stmt::Break {
            label,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_continue_statement(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        self.expect(&Token::Continue)?;

        // ASI: a line terminator between `continue` and the label ends
        // the statement immediately (no label).
        let label = if self.line_terminator_before_current() {
            None
        } else if let Token::Ident(name) = self.current() {
            let name = name.clone();
            self.advance();
            Some(name)
        } else {
            None
        };

        self.consume_semicolon();

        Ok(Stmt::Continue {
            label,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_labeled_statement(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        let label = self.expect_ident()?;
        self.expect(&Token::Colon)?;

        // The classes made in the statement are declared before the label,
        // which has to be the loop's.
        let mut stmts = Vec::new();
        self.parse_statement_into(&mut stmts)?;
        let body = Box::new(stmts.pop().expect("a statement"));
        self.class_expressions.append(&mut stmts);

        Ok(Stmt::Labeled {
            label,
            body,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_expression_statement(&mut self) -> Result<Stmt> {
        let start = self.current_span().start;
        let mut first = self.pos;
        while self.tokens.get(first).map(|t| &t.value) == Some(&Token::LParen) {
            first += 1;
        }
        let outer = (self.statement_start, self.places_at_start.take());
        self.statement_start = Some(first);
        let expression = self.parse_expression();
        let places = self.places_at_start;
        (self.statement_start, self.places_at_start) = outer;
        let expression = expression?;
        self.consume_semicolon();

        // Destructuring assignment statement: `[a, b] = e` / `({a} = e)`.
        // Desugar to a block that binds the RHS to a temp once, then
        // assigns each existing target by index / property.
        if let Expr::Assign {
            op: AssignOp::Assign,
            left,
            right,
            ..
        } = &expression
        {
            if matches!(left.as_ref(), Expr::Array { .. } | Expr::Object { .. }) {
                if let Some(pattern) = Self::expr_to_pattern(left) {
                    let mut body = Vec::new();
                    self.desugar_pattern_assign(&pattern, (**right).clone(), &mut body);
                    return Ok(Stmt::Block {
                        body,
                        span: Span::new(start, self.prev_span().end),
                    });
                }
            }
        }

        // (`[o.x] = e, f();` isn't one.)
        if let Some(span) = places {
            return Err(ParseError::InvalidAssignmentTarget { span }.into());
        }

        Ok(Stmt::Expr {
            expression,
            span: Span::new(start, self.prev_span().end),
        })
    }

    // ========== Expression Parsing (Pratt Parser) ==========

    fn parse_expression(&mut self) -> Result<Expr> {
        self.parse_sequence_expression()
    }

    fn parse_sequence_expression(&mut self) -> Result<Expr> {
        let start = self.current_span().start;
        let mut expr = self.parse_assignment_expression()?;

        if self.check(&Token::Comma) {
            let mut expressions = vec![expr];

            while self.consume_if(&Token::Comma) {
                expressions.push(self.parse_assignment_expression()?);
            }

            let end = expressions.last().unwrap().span().end;

            expr = Expr::Sequence {
                expressions,
                span: Span::new(start, end),
            };
        }

        Ok(expr)
    }

    fn parse_assignment_expression(&mut self) -> Result<Expr> {
        if self.in_generator && matches!(self.current(), Token::Ident(n) if n == "yield") {
            return self.parse_yield_expression();
        }
        // Arrow functions are the only expression whose start overlaps with
        // a parenthesised expression or a bare identifier, so we look ahead
        // for a `=>` and take that path before falling back to the regular
        // assignment grammar.
        if self.looks_like_arrow_function() {
            return self.parse_arrow_function();
        }

        let start = self.pos;
        let expr = self.parse_conditional_expression()?;

        if let Some(op) = self.assignment_op() {
            let span = expr.span();
            if !expr.is_valid_assignment_target() {
                // A plain `=` onto an array/object literal is a
                // *destructuring assignment* (`[a, b] = e`, `({a} = e)`),
                // desugared at statement level. Allow it through here when
                // the literal is a valid pattern; reject everything else.
                // A pattern that stores to places (`[o.x] = e`) is taken as
                // a statement only, whose stores are each checked.
                let pattern = match (&op, &expr) {
                    (AssignOp::Assign, Expr::Array { .. } | Expr::Object { .. }) => {
                        Self::expr_to_pattern(&expr)
                    }
                    _ => None,
                };
                let places = pattern.as_ref().is_some_and(Pattern::has_place);
                if places {
                    if self.statement_start != Some(start) {
                        return Err(ParseError::Unsupported {
                            feature: "an assignment whose pattern stores to a place (`[o.x, \
                                      a[i]] = …`) inside an expression: write it as a \
                                      statement of its own"
                                .to_string(),
                            span,
                        }
                        .into());
                    }
                    self.places_at_start = Some(span);
                }
                let is_destructuring = pattern.is_some();
                if !is_destructuring {
                    return Err(ParseError::InvalidAssignmentTarget { span }.into());
                }
            }

            self.advance();
            if let Expr::Member { property, .. } = &expr {
                self.value_name = Some((self.pos, property.clone()));
            }
            let right = self.parse_assignment_expression()?;

            return Ok(Expr::Assign {
                op,
                left: Box::new(expr),
                right: Box::new(right),
                span: Span::new(span.start, self.prev_span().end),
            });
        }

        Ok(expr)
    }

    fn assignment_op(&self) -> Option<AssignOp> {
        match self.current() {
            Token::Eq => Some(AssignOp::Assign),
            Token::PlusEq => Some(AssignOp::AddAssign),
            Token::MinusEq => Some(AssignOp::SubAssign),
            Token::StarEq => Some(AssignOp::MulAssign),
            Token::StarStarEq => Some(AssignOp::PowAssign),
            Token::SlashEq => Some(AssignOp::DivAssign),
            Token::PercentEq => Some(AssignOp::ModAssign),
            Token::LShiftEq => Some(AssignOp::LShiftAssign),
            Token::RShiftEq => Some(AssignOp::RShiftAssign),
            Token::URShiftEq => Some(AssignOp::URShiftAssign),
            Token::BitAndEq => Some(AssignOp::BitAndAssign),
            Token::BitOrEq => Some(AssignOp::BitOrAssign),
            Token::BitXorEq => Some(AssignOp::BitXorAssign),
            Token::QuestionQuestionEq => Some(AssignOp::NullishAssign),
            Token::AndEq => Some(AssignOp::LogicalAndAssign),
            Token::OrEq => Some(AssignOp::LogicalOrAssign),
            _ => None,
        }
    }

    fn parse_conditional_expression(&mut self) -> Result<Expr> {
        let start = self.current_span().start;
        let test = self.parse_nullish_expression()?;

        if self.consume_if(&Token::Question) {
            let consequent = self.parse_assignment_expression()?;
            self.expect(&Token::Colon)?;
            let alternate = self.parse_assignment_expression()?;

            return Ok(Expr::Conditional {
                test: Box::new(test),
                consequent: Box::new(consequent),
                alternate: Box::new(alternate),
                span: Span::new(start, self.prev_span().end),
            });
        }

        Ok(test)
    }

    /// Parse `??` chains. Sits below the conditional and above the
    /// binary precedence ladder — `??` binds looser than `||` (so
    /// `a || b ?? c` is `(a || b) ?? c`) and tighter than `?:`.
    /// Left-associative: `a ?? b ?? c` ≡ `(a ?? b) ?? c`.
    fn parse_nullish_expression(&mut self) -> Result<Expr> {
        let mut left = self.parse_binary_expression(0)?;
        while self.check(&Token::QuestionQuestion) {
            self.advance();
            let right = self.parse_binary_expression(0)?;
            let span = Span::new(left.span().start, right.span().end);
            left = Expr::NullishCoalesce {
                left: Box::new(left),
                right: Box::new(right),
                span,
            };
        }
        Ok(left)
    }

    fn parse_binary_expression(&mut self, min_prec: u8) -> Result<Expr> {
        let mut left = self.parse_unary_expression()?;

        while let Some(op) = self.binary_op() {
            let prec = op.precedence();
            if prec < min_prec {
                break;
            }

            self.advance();

            let next_min_prec = if op.is_right_assoc() { prec } else { prec + 1 };
            let right = self.parse_binary_expression(next_min_prec)?;

            let span = Span::new(left.span().start, right.span().end);
            left = Expr::Binary {
                op,
                left: Box::new(left),
                right: Box::new(right),
                span,
            };
        }

        Ok(left)
    }

    fn binary_op(&self) -> Option<BinOp> {
        match self.current() {
            Token::Plus => Some(BinOp::Add),
            Token::Minus => Some(BinOp::Sub),
            Token::Star => Some(BinOp::Mul),
            Token::StarStar => Some(BinOp::Pow),
            Token::Slash => Some(BinOp::Div),
            Token::Percent => Some(BinOp::Mod),
            Token::Lt => Some(BinOp::Lt),
            Token::Gt => Some(BinOp::Gt),
            Token::LtEq => Some(BinOp::LtEq),
            Token::GtEq => Some(BinOp::GtEq),
            Token::EqEq => Some(BinOp::EqEq),
            Token::NotEq => Some(BinOp::NotEq),
            Token::EqEqEq => Some(BinOp::EqEqEq),
            Token::NotEqEq => Some(BinOp::NotEqEq),
            Token::And => Some(BinOp::And),
            Token::Or => Some(BinOp::Or),
            Token::BitAnd => Some(BinOp::BitAnd),
            Token::BitOr => Some(BinOp::BitOr),
            Token::BitXor => Some(BinOp::BitXor),
            Token::LShift => Some(BinOp::LShift),
            Token::RShift => Some(BinOp::RShift),
            Token::URShift => Some(BinOp::URShift),
            Token::In if !self.no_in => Some(BinOp::In),
            Token::Instanceof => Some(BinOp::Instanceof),
            _ => None,
        }
    }

    fn parse_unary_expression(&mut self) -> Result<Expr> {
        let start = self.current_span().start;

        // Prefix operators
        let op = match self.current() {
            Token::Minus => Some(UnaryOp::Neg),
            Token::Plus => Some(UnaryOp::Pos),
            Token::Not => Some(UnaryOp::Not),
            Token::BitNot => Some(UnaryOp::BitNot),
            Token::Typeof => Some(UnaryOp::Typeof),
            Token::Void => Some(UnaryOp::Void),
            // `delete` parses successfully. The inference pass emits a
            // soft diagnostic (`delete` isn't modelled by the row
            // algebra: see `infer_unary`) and returns `Type::Error`,
            // which prevents the result from being mistakenly trusted
            // downstream. We accept it at parse time so a single
            // `delete` in the middle of an otherwise checkable file
            // (htmx, jQuery, lodash, …) doesn't abort the whole run.
            Token::Delete => Some(UnaryOp::Delete),
            Token::Await => Some(UnaryOp::Await),
            Token::PlusPlus => Some(UnaryOp::PreInc),
            Token::MinusMinus => Some(UnaryOp::PreDec),
            _ => None,
        };

        if let Some(op) = op {
            // `await` is a parse error outside of an async function body.
            // Keyword tokens are what trigger this branch, so a stray
            // `await` in a regular function already fails — we just give
            // a nicer message.
            if matches!(op, UnaryOp::Await) && self.async_depth == 0 {
                let span = self.current_span();
                return Err(ParseError::UnexpectedToken {
                    found: "await".to_string(),
                    expected: "expression (await is only valid inside an async function)"
                        .to_string(),
                    span,
                }
                .into());
            }
            self.advance();
            let argument = self.parse_unary_expression()?;

            return Ok(Expr::Unary {
                op,
                argument: Box::new(argument),
                span: Span::new(start, self.prev_span().end),
            });
        }

        self.parse_postfix_expression()
    }

    fn parse_postfix_expression(&mut self) -> Result<Expr> {
        let mut expr = self.parse_call_expression()?;

        // Postfix ++/--. ASI: a line terminator between the operand
        // and the operator causes a semicolon to be inserted, so the
        // operator becomes a *prefix* on the next statement instead.
        if self.line_terminator_before_current() {
            return Ok(expr);
        }
        match self.current() {
            Token::PlusPlus => {
                let span = Span::new(expr.span().start, self.current_span().end);
                self.advance();
                expr = Expr::Unary {
                    op: UnaryOp::PostInc,
                    argument: Box::new(expr),
                    span,
                };
            }
            Token::MinusMinus => {
                let span = Span::new(expr.span().start, self.current_span().end);
                self.advance();
                expr = Expr::Unary {
                    op: UnaryOp::PostDec,
                    argument: Box::new(expr),
                    span,
                };
            }
            _ => {}
        }

        Ok(expr)
    }

    fn parse_call_expression(&mut self) -> Result<Expr> {
        let start = self.current_span().start;

        // `new` produces either a NewTarget meta-property or a `new X(...)`
        // construction. After construction we fall through to the call/
        // member chain loop below so trailing `.foo`, `[k]`, `(args)`, and
        // `?.` segments compose normally (`new URL(p, b).pathname`,
        // `new FormData(elt).forEach(...)`, etc.).
        let mut expr = if self.consume_if(&Token::New) {
            if self.consume_if(&Token::Dot) {
                self.expect_keyword("target")?;
                return Ok(Expr::NewTarget {
                    span: Span::new(start, self.prev_span().end),
                });
            }

            let callee = self.parse_member_expression()?;

            let arguments = if self.consume_if(&Token::LParen) {
                self.parse_arguments()?
            } else {
                Vec::new()
            };

            Expr::New {
                callee: Box::new(callee),
                arguments,
                span: Span::new(start, self.prev_span().end),
            }
        } else {
            self.parse_member_expression()?
        };

        // Handle call and member expressions, including optional-chain
        // links. Once we see the first `?.` the chain switches to an
        // `OptionalChain` accumulator and all subsequent `.x` / `[k]` /
        // `(args)` and `?.` segments fold into it so the short-circuit
        // propagates over the whole tail.
        let mut chain_segments: Option<Vec<crate::ast::ChainSegment>> = None;

        loop {
            // `?.` — the chain switch. Subsequent forms get folded into
            // the segment list rather than wrapped as separate AST
            // nodes. The next-segment shape is determined by the token
            // immediately after `?.`: `(` for an optional call, `[` for
            // an optional computed access, otherwise an optional member.
            if self.check(&Token::QuestionDot) {
                self.advance();
                let segments = chain_segments.get_or_insert_with(Vec::new);
                let seg_start = self.prev_span().start;
                if self.consume_if(&Token::LParen) {
                    let arguments = self.parse_arguments()?;
                    segments.push(crate::ast::ChainSegment::Call {
                        arguments,
                        optional: true,
                        span: Span::new(seg_start, self.prev_span().end),
                    });
                } else if self.consume_if(&Token::LBracket) {
                    let property = self.parse_expression()?;
                    self.expect(&Token::RBracket)?;
                    segments.push(crate::ast::ChainSegment::Computed {
                        property: Box::new(property),
                        optional: true,
                        span: Span::new(seg_start, self.prev_span().end),
                    });
                } else {
                    // `?.foo` regular ident/keyword or `?.#name`
                    // private. Same private-name sentinel lowering as
                    // the non-optional dot arm.
                    let property = if let Token::PrivateIdent(name) = self.current().clone() {
                        self.advance();
                        Self::private_name(&name)
                    } else {
                        self.expect_ident_or_keyword()?
                    };
                    segments.push(crate::ast::ChainSegment::Member {
                        property,
                        optional: true,
                        span: Span::new(seg_start, self.prev_span().end),
                    });
                }
                continue;
            }

            if self.consume_if(&Token::LParen) {
                let arguments = self.parse_arguments()?;
                if let Some(segments) = chain_segments.as_mut() {
                    segments.push(crate::ast::ChainSegment::Call {
                        arguments,
                        optional: false,
                        span: Span::new(start, self.prev_span().end),
                    });
                } else {
                    expr = Expr::Call {
                        callee: Box::new(expr),
                        arguments,
                        keywords: vec![],
                        span: Span::new(start, self.prev_span().end),
                    };
                }
            } else if self.consume_if(&Token::Dot) {
                // `.foo` (regular ident or keyword) or `.#name`
                // (private). Both lower into the same `Expr::Member`
                // shape; private names go through the sentinel
                // lowering so they can't be reached from outside the
                // class body.
                let property = if let Token::PrivateIdent(name) = self.current().clone() {
                    if self.class_depth == 0 {
                        let span = self.current_span();
                        return Err(ParseError::UnexpectedToken {
                            found: format!("#{}", name),
                            expected: "identifier (private member access #name is only \
                                allowed inside a class body)"
                                .to_string(),
                            span,
                        }
                        .into());
                    }
                    self.advance();
                    Self::private_name(&name)
                } else {
                    self.expect_ident_or_keyword()?
                };
                if let Some(segments) = chain_segments.as_mut() {
                    segments.push(crate::ast::ChainSegment::Member {
                        property,
                        optional: false,
                        span: Span::new(start, self.prev_span().end),
                    });
                } else {
                    expr = Expr::Member {
                        object: Box::new(expr),
                        property,
                        span: Span::new(start, self.prev_span().end),
                    };
                }
            } else if self.consume_if(&Token::LBracket) {
                let property = self.parse_expression()?;
                self.expect(&Token::RBracket)?;
                if let Some(segments) = chain_segments.as_mut() {
                    segments.push(crate::ast::ChainSegment::Computed {
                        property: Box::new(property),
                        optional: false,
                        span: Span::new(start, self.prev_span().end),
                    });
                } else {
                    expr = Expr::ComputedMember {
                        object: Box::new(expr),
                        property: Box::new(property),
                        span: Span::new(start, self.prev_span().end),
                    };
                }
            } else {
                break;
            }
        }

        if let Some(segments) = chain_segments {
            expr = Expr::OptionalChain {
                head: Box::new(expr),
                segments,
                span: Span::new(start, self.prev_span().end),
            };
        }

        Ok(expr)
    }

    fn parse_member_expression(&mut self) -> Result<Expr> {
        let start = self.current_span().start;
        let mut expr = self.parse_primary_expression()?;

        loop {
            if self.consume_if(&Token::Dot) {
                let property = if let Token::PrivateIdent(name) = self.current().clone() {
                    if self.class_depth == 0 {
                        let span = self.current_span();
                        return Err(ParseError::UnexpectedToken {
                            found: format!("#{}", name),
                            expected: "identifier (private member access #name is only \
                                allowed inside a class body)"
                                .to_string(),
                            span,
                        }
                        .into());
                    }
                    self.advance();
                    Self::private_name(&name)
                } else {
                    self.expect_ident_or_keyword()?
                };
                expr = Expr::Member {
                    object: Box::new(expr),
                    property,
                    span: Span::new(start, self.prev_span().end),
                };
            } else if self.consume_if(&Token::LBracket) {
                let property = self.parse_expression()?;
                self.expect(&Token::RBracket)?;
                expr = Expr::ComputedMember {
                    object: Box::new(expr),
                    property: Box::new(property),
                    span: Span::new(start, self.prev_span().end),
                };
            } else {
                break;
            }
        }

        Ok(expr)
    }

    fn parse_arguments(&mut self) -> Result<Vec<Expr>> {
        let mut args = Vec::new();

        if !self.check(&Token::RParen) {
            loop {
                if self.check(&Token::DotDotDot) {
                    // `...expr` spread argument. The runtime semantics
                    // (flatten into N arguments) aren't representable
                    // in inty's fixed-arity call model. We parse the
                    // spread into an `Expr::Spread`; `infer_call` peels
                    // the wrapper off and treats the inner expression
                    // as a single argument, which gives a useful error
                    // when arities mismatch but lets variadic-style
                    // code parse.
                    let spread_start = self.current_span().start;
                    self.advance();
                    let argument = self.parse_assignment_expression()?;
                    let spread_span = Span::new(spread_start, self.prev_span().end);
                    args.push(Expr::Spread {
                        argument: Box::new(argument),
                        span: spread_span,
                    });
                } else {
                    args.push(self.parse_assignment_expression()?);
                }

                if !self.consume_if(&Token::Comma) {
                    break;
                }
            }
        }

        self.expect(&Token::RParen)?;
        Ok(args)
    }

    fn parse_primary_expression(&mut self) -> Result<Expr> {
        let start = self.current_span().start;

        match self.current().clone() {
            Token::This => {
                self.advance();
                Ok(Expr::This {
                    span: Span::new(start, self.prev_span().end),
                })
            }

            // `super(args)` in a derived class's constructor (see
            // `crate::types::EXTEND_BASE`).
            Token::Super
                if self.in_derived_ctor
                    && matches!(
                        self.tokens.get(self.pos + 1).map(|t| &t.value),
                        Some(Token::LParen)
                    ) =>
            {
                self.advance();
                Ok(Expr::Ident {
                    name: crate::types::SUPER_CALL.to_string(),
                    span: Span::new(start, self.prev_span().end),
                })
            }

            // `import("x")`: see `crate::types::DYNAMIC_IMPORT`.
            Token::Import => {
                self.advance();
                self.expect(&Token::LParen)?;
                let Token::String(source) = self.current().clone() else {
                    return Err(ParseError::Unsupported {
                        feature: "`import(…)` of a computed specifier: inty resolves the \
                                  module a string literal names"
                            .to_string(),
                        span: self.current_span(),
                    }
                    .into());
                };
                self.advance();
                self.expect(&Token::RParen)?;
                let span = Span::new(start, self.prev_span().end);
                self.dynamic_imports.push((source.clone(), span));
                Ok(Expr::Call {
                    callee: Box::new(Expr::Ident {
                        name: crate::types::DYNAMIC_IMPORT.to_string(),
                        span,
                    }),
                    arguments: vec![Expr::Ident {
                        name: crate::types::dynamic_import_local(&source),
                        span,
                    }],
                    keywords: vec![],
                    span,
                })
            }

            Token::Ident(name) => {
                self.advance();
                Ok(Expr::Ident {
                    name,
                    span: Span::new(start, self.prev_span().end),
                })
            }

            Token::Number(n) => {
                self.advance();
                Ok(Expr::Lit {
                    value: Literal::Number(n),
                    span: Span::new(start, self.prev_span().end),
                })
            }

            Token::String(s) => {
                self.advance();
                Ok(Expr::Lit {
                    value: Literal::String(s),
                    span: Span::new(start, self.prev_span().end),
                })
            }

            Token::True => {
                self.advance();
                Ok(Expr::Lit {
                    value: Literal::Boolean(true),
                    span: Span::new(start, self.prev_span().end),
                })
            }

            Token::False => {
                self.advance();
                Ok(Expr::Lit {
                    value: Literal::Boolean(false),
                    span: Span::new(start, self.prev_span().end),
                })
            }

            Token::Null => {
                self.advance();
                Ok(Expr::Lit {
                    value: Literal::Null,
                    span: Span::new(start, self.prev_span().end),
                })
            }

            Token::Regex { pattern, flags } => {
                self.advance();
                Ok(Expr::Lit {
                    value: Literal::Regex { pattern, flags },
                    span: Span::new(start, self.prev_span().end),
                })
            }

            Token::LParen => {
                self.advance();
                let expr = self.parse_expression()?;
                self.expect(&Token::RParen)?;
                Ok(expr)
            }

            Token::LBracket => self.parse_array_literal(),

            Token::LBrace => self.parse_object_literal(),

            Token::Function => self.parse_function_expression(false),

            // `async function (…) { … }`, as an `async` declaration is.
            Token::Async
                if matches!(
                    self.tokens.get(self.pos + 1).map(|s| &s.value),
                    Some(Token::Function)
                ) =>
            {
                self.advance();
                self.parse_function_expression(true)
            }

            Token::TemplateNoSub(_) | Token::TemplateHead(_) => self.parse_template_literal(),

            Token::Class => self.parse_class_expression(),

            _ => {
                let span = self.current_span();
                Err(ParseError::UnexpectedToken {
                    found: format!("{}", self.current()),
                    expected: "expression".to_string(),
                    span,
                }
                .into())
            }
        }
    }

    fn parse_template_literal(&mut self) -> Result<Expr> {
        let start = self.current_span().start;

        match self.current().clone() {
            Token::TemplateNoSub(s) => {
                // Simple template with no substitutions
                self.advance();
                Ok(Expr::TemplateLiteral {
                    quasis: vec![s],
                    expressions: vec![],
                    span: Span::new(start, self.prev_span().end),
                })
            }
            Token::TemplateHead(s) => {
                // Template with substitutions
                self.advance();
                let mut quasis = vec![s];
                let mut expressions = Vec::new();

                loop {
                    // Parse the expression inside ${}
                    let expr = self.parse_expression()?;
                    expressions.push(expr);

                    // Expect either TemplateMiddle or TemplateTail
                    match self.current().clone() {
                        Token::TemplateMiddle(s) => {
                            self.advance();
                            quasis.push(s);
                            // Continue to next expression
                        }
                        Token::TemplateTail(s) => {
                            self.advance();
                            quasis.push(s);
                            break;
                        }
                        _ => {
                            return Err(ParseError::UnexpectedToken {
                                found: format!("{}", self.current()),
                                expected: "template continuation".to_string(),
                                span: self.current_span(),
                            }
                            .into());
                        }
                    }
                }

                Ok(Expr::TemplateLiteral {
                    quasis,
                    expressions,
                    span: Span::new(start, self.prev_span().end),
                })
            }
            _ => unreachable!("parse_template_literal called with non-template token"),
        }
    }

    fn parse_array_literal(&mut self) -> Result<Expr> {
        let start = self.current_span().start;
        self.expect(&Token::LBracket)?;

        let mut elements = Vec::new();

        while !self.check(&Token::RBracket) {
            if self.check(&Token::Comma) {
                // Hole in array
                elements.push(None);
            } else if self.check(&Token::DotDotDot) {
                let spread_start = self.current_span().start;
                self.advance();
                let argument = self.parse_assignment_expression()?;
                let spread_span = Span::new(spread_start, self.prev_span().end);
                elements.push(Some(Expr::Spread {
                    argument: Box::new(argument),
                    span: spread_span,
                }));
            } else {
                elements.push(Some(self.parse_assignment_expression()?));
            }

            if !self.consume_if(&Token::Comma) {
                break;
            }
        }

        self.expect(&Token::RBracket)?;

        Ok(Expr::Array {
            elements,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_object_literal(&mut self) -> Result<Expr> {
        let start = self.current_span().start;
        self.expect(&Token::LBrace)?;

        let mut properties = Vec::new();

        while !self.check(&Token::RBrace) {
            properties.push(self.parse_property_definition()?);

            if !self.consume_if(&Token::Comma) {
                break;
            }
        }

        self.expect(&Token::RBrace)?;

        Ok(Expr::Object {
            properties,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_property_definition(&mut self) -> Result<PropDef> {
        let start = self.current_span().start;

        // JSDoc `@type` annotation directly preceding this property.
        // Recorded by the scanner with an empty name + JsDoc kind so we
        // attach it to the NEXT named binding rather than the previous
        // one (the inline `/*: T */` form attaches backwards). Captured
        // here unconditionally so spreads and methods can still pick it
        // up if needed. Looking for it passes over named annotations, so
        // a method looks for its own from where this started.
        let annotations_from = self.annotation_pos;
        let pending_jsdoc = self.try_get_jsdoc_type_annotation(self.current_span());

        // `...expr` spread element. Right-bias is implicit in the
        // typing rule: properties later in source order win.
        if self.check(&Token::DotDotDot) {
            self.advance();
            let argument = self.parse_assignment_expression()?;
            return Ok(PropDef::Spread {
                argument,
                span: Span::new(start, self.prev_span().end),
            });
        }

        // Check for getter/setter
        // Must be: get/set followed by property key. Before `:`, `(`, `,` or
        // `}` it is a property that is itself named `get` or `set`.
        let plain = matches!(
            self.tokens.get(self.pos + 1).map(|s| &s.value),
            Some(Token::LParen | Token::Colon | Token::Comma | Token::RBrace)
        );
        if let (false, Token::Ident(name)) = (plain, self.current().clone()) {
            if name == "get" {
                self.advance();
                let key = self.parse_property_key()?;
                self.expect(&Token::LParen)?;
                self.expect(&Token::RParen)?;
                let body = Box::new(self.parse_function_body_block()?);

                return Ok(PropDef::Getter {
                    key,
                    body,
                    proto: false,
                    span: Span::new(start, self.prev_span().end),
                });
            }

            if name == "set" {
                self.advance();
                let key = self.parse_property_key()?;
                self.expect(&Token::LParen)?;
                let param = self.expect_ident()?;
                self.expect(&Token::RParen)?;
                let body = Box::new(self.parse_function_body_block()?);

                return Ok(PropDef::Setter {
                    key,
                    param,
                    body,
                    span: Span::new(start, self.prev_span().end),
                });
            }
        }

        // `async name() { … }`: an async method (see the class-body
        // case). `async` followed by `(`, `:`, `,` or `}` is a property
        // named `async`.
        let is_async = matches!(self.current(), Token::Async)
            && !matches!(
                self.tokens.get(self.pos + 1).map(|s| &s.value),
                Some(Token::LParen | Token::Colon | Token::Comma | Token::RBrace)
            );
        if is_async {
            self.advance();
        }
        // `*name() { … }`: a generator method.
        let is_generator = !is_async && self.consume_if(&Token::Star);

        let key = self.parse_property_key()?;

        // Check for method shorthand
        if is_async || is_generator || self.check(&Token::LParen) {
            // Its annotation: a `@type`, else one by name
            // (`/** function m(x: T) => R */`) written above it.
            let type_annotation = match (pending_jsdoc, &key) {
                (Some(ann), _) => Some(ann),
                (None, PropKey::Ident(name)) => {
                    let after = self.annotation_pos;
                    self.annotation_pos = annotations_from;
                    let found = self.try_get_type_annotation(self.current_span(), name);
                    if found.is_none() {
                        self.annotation_pos = after;
                    }
                    found
                }
                (None, _) => None,
            };
            if let (Some(ann), PropKey::Ident(name)) = (&type_annotation, &key) {
                check_method_annotation(ann, name)?;
            }
            self.expect(&Token::LParen)?;
            let (params, prefix) = self.parse_parameters_with_prefix()?;
            self.expect(&Token::RParen)?;
            if is_async {
                self.next_fn_is_async = true;
            }
            self.next_fn_is_generator = is_generator;
            let body = Box::new(Self::prepend_param_destructuring(
                self.parse_function_body_block()?,
                prefix,
            ));
            let body = if is_async {
                Self::wrap_body_in_promise_resolve(body, Span::new(start, self.prev_span().end))
            } else if is_generator {
                Self::wrap_generator_body(body, Span::new(start, self.prev_span().end))
            } else {
                body
            };

            return Ok(PropDef::Method {
                key,
                params,
                body,
                return_type_ast: None,
                type_annotation,
                proto: false,
                span: Span::new(start, self.prev_span().end),
            });
        }

        // Property shorthand: `{ name }` is `{ name: name }`. The key
        // must be an identifier (string/number keys can't carry the
        // implicit reference to a same-named binding). Triggers when
        // the next token closes the entry (`,` or `}`) without an
        // intervening `:`.
        if let PropKey::Ident(name) = &key {
            if self.check(&Token::Comma) || self.check(&Token::RBrace) {
                let key_span = self.prev_span();
                return Ok(PropDef::Property {
                    key: key.clone(),
                    value: Expr::Ident {
                        name: name.clone(),
                        span: key_span,
                    },
                    type_annotation: pending_jsdoc,
                    type_ast: None,
                    span: Span::new(start, self.prev_span().end),
                });
            }
        }

        // Per-field type annotation: `key /*: T */: value`. We look it up by
        // the key name *before* consuming the colon, so the scanner's
        // `last_ident = key` at the time of the `/*:` lines up. The
        // inline form wins over a preceding JSDoc `@type` if both are
        // present (the user is being more specific) — that's the same
        // tie-break the class-body field parser uses (see line ~1146).
        let inline_annotation = if let PropKey::Ident(name) = &key {
            self.try_get_type_annotation(self.current_span(), name)
        } else {
            None
        };
        let type_annotation = inline_annotation.or(pending_jsdoc);

        // Regular property
        self.expect(&Token::Colon)?;
        if let PropKey::Ident(name) = &key {
            self.value_name = Some((self.pos, name.clone()));
        }
        let value = self.parse_assignment_expression()?;

        Ok(PropDef::Property {
            key,
            value,
            type_annotation,
            type_ast: None,
            span: Span::new(start, self.prev_span().end),
        })
    }

    fn parse_property_key(&mut self) -> Result<PropKey> {
        match self.current().clone() {
            Token::Ident(name) => {
                self.advance();
                Ok(PropKey::Ident(name))
            }
            Token::String(s) => {
                self.advance();
                Ok(PropKey::String(s))
            }
            Token::Number(n) => {
                self.advance();
                Ok(PropKey::Number(n))
            }
            // Allow keywords as property names
            tok if self.is_keyword(&tok) => {
                let name = self.keyword_to_string(&tok);
                self.advance();
                Ok(PropKey::Ident(name))
            }
            _ => {
                let span = self.current_span();
                Err(ParseError::UnexpectedToken {
                    found: format!("{}", self.current()),
                    expected: "property name".to_string(),
                    span,
                }
                .into())
            }
        }
    }

    /// Check if a token is a keyword
    fn is_keyword(&self, token: &Token) -> bool {
        matches!(
            token,
            Token::Var
                | Token::Let
                | Token::Const
                | Token::Function
                | Token::If
                | Token::Else
                | Token::While
                | Token::Do
                | Token::For
                | Token::In
                | Token::Return
                | Token::Throw
                | Token::Try
                | Token::Catch
                | Token::Finally
                | Token::Switch
                | Token::Case
                | Token::Default
                | Token::Break
                | Token::Continue
                | Token::New
                | Token::Delete
                | Token::Typeof
                | Token::Void
                | Token::Instanceof
                | Token::This
                | Token::Null
                | Token::True
                | Token::False
                | Token::Import
                | Token::Export
                | Token::Class
                | Token::Extends
                | Token::Super
                | Token::Async
                | Token::Await
        )
    }

    /// Convert a keyword token to its string representation
    fn keyword_to_string(&self, token: &Token) -> String {
        match token {
            Token::Var => "var",
            Token::Let => "let",
            Token::Const => "const",
            Token::Function => "function",
            Token::If => "if",
            Token::Else => "else",
            Token::While => "while",
            Token::Do => "do",
            Token::For => "for",
            Token::In => "in",
            Token::Return => "return",
            Token::Throw => "throw",
            Token::Try => "try",
            Token::Catch => "catch",
            Token::Finally => "finally",
            Token::Switch => "switch",
            Token::Case => "case",
            Token::Default => "default",
            Token::Break => "break",
            Token::Continue => "continue",
            Token::New => "new",
            Token::Delete => "delete",
            Token::Typeof => "typeof",
            Token::Void => "void",
            Token::Instanceof => "instanceof",
            Token::This => "this",
            Token::Null => "null",
            Token::True => "true",
            Token::False => "false",
            Token::Import => "import",
            Token::Export => "export",
            Token::Class => "class",
            Token::Extends => "extends",
            Token::Super => "super",
            Token::Async => "async",
            Token::Await => "await",
            _ => unreachable!("keyword_to_string called on non-keyword"),
        }
        .to_string()
    }

    /// Lookahead: is the token stream at this point the head of an arrow
    /// function? Accepts `ident =>`, `() =>`, and `(ident [, ident]*) =>`,
    /// plus the same forms prefixed with `async`. Does not consume
    /// anything. `async` is a reserved keyword in this lexer, so there's
    /// no ambiguity with a value bound to `async`.
    fn looks_like_arrow_function(&self) -> bool {
        let head_offset = if matches!(self.current(), Token::Async) {
            1
        } else {
            0
        };
        let head = self.tokens.get(self.pos + head_offset).map(|s| &s.value);

        // Simple param: `ident =>`
        if matches!(head, Some(Token::Ident(_))) {
            return self
                .tokens
                .get(self.pos + head_offset + 1)
                .map(|s| matches!(s.value, Token::FatArrow))
                .unwrap_or(false);
        }

        // Parenthesised params: `(` ... `)` `=>`. We only need to know
        // whether the matching `)` is immediately followed by `=>`, so we
        // track nesting for every kind of bracket and ignore everything
        // else. Pattern parameters (`({x})`, `([a, b])`) go through here
        // just fine — the inner braces/brackets are balanced like any
        // other group.
        if matches!(head, Some(Token::LParen)) {
            let mut i = self.pos + head_offset + 1;
            let mut paren_depth: i32 = 1;
            let mut brace_depth: i32 = 0;
            let mut bracket_depth: i32 = 0;
            while let Some(tok) = self.tokens.get(i) {
                match &tok.value {
                    Token::LParen => paren_depth += 1,
                    Token::RParen => {
                        paren_depth -= 1;
                        if paren_depth == 0 && brace_depth == 0 && bracket_depth == 0 {
                            return self
                                .tokens
                                .get(i + 1)
                                .map(|s| matches!(s.value, Token::FatArrow))
                                .unwrap_or(false);
                        }
                    }
                    Token::LBrace => brace_depth += 1,
                    Token::RBrace => brace_depth -= 1,
                    Token::LBracket => bracket_depth += 1,
                    Token::RBracket => bracket_depth -= 1,
                    Token::Eof => return false,
                    _ => {}
                }
                i += 1;
            }
            return false;
        }

        false
    }

    /// Parse an arrow function. Called after [`looks_like_arrow_function`]
    /// has confirmed we're at the head of one, so all of the error paths
    /// below correspond to an actual malformed arrow.
    ///
    /// Lowers to `Expr::Function`: a block body becomes the function body
    /// directly, an expression body becomes a synthesised `return <expr>;`.
    /// An `async` prefix lifts the body into an IIFE handed to
    /// `Promise.resolve`, matching the rewrite that
    /// [`Self::make_async_function_decl`] applies to async function
    /// declarations.
    fn parse_arrow_function(&mut self) -> Result<Expr> {
        let start = self.current_span().start;

        // Optional `async` prefix. `looks_like_arrow_function` has
        // already confirmed an arrow head follows.
        if matches!(self.current(), Token::Async) {
            self.advance();
            self.next_fn_is_async = true;
        }

        // Parse parameters.
        let (params, prefix): (Vec<Param>, Vec<Stmt>) = if matches!(self.current(), Token::Ident(_))
        {
            // Single-identifier form: `x => ...`
            let name_span = self.current_span();
            let name = self.expect_ident()?;
            let span = Span::new(name_span.start, name_span.start + name.len());
            let mut param = Param::new(name, span);
            param.type_ast = self.param_annotation();
            (vec![param], vec![])
        } else {
            self.expect(&Token::LParen)?;
            let result = self.parse_parameters_with_prefix()?;
            self.expect(&Token::RParen)?;
            result
        };

        self.expect(&Token::FatArrow)?;

        // Arrow functions establish their own function body scope, same
        // as any other callable form. Non-async arrows reset async_depth
        // to 0 for the duration of their body, which correctly rejects
        // `await` inside an arrow nested in a regular function.
        let saved_async = self.async_depth;
        let is_async = std::mem::replace(&mut self.next_fn_is_async, false);
        self.async_depth = if is_async { 1 } else { 0 };
        // An arrow is never a generator: `yield` in it is a name.
        let saved_generator = std::mem::replace(&mut self.in_generator, false);

        // Body: block `{ ... }` or a single expression.
        let body = if self.check(&Token::LBrace) {
            Box::new(Self::prepend_param_destructuring(
                self.parse_block_statement()?,
                prefix,
            ))
        } else {
            let expr_start = self.current_span().start;
            let outer = std::mem::take(&mut self.class_expressions);
            let refused = self.no_class_expression.take();
            let expr = self.parse_assignment_expression()?;
            self.no_class_expression = refused;
            let expr_end = self.prev_span().end;
            let return_span = Span::new(expr_start, expr_end);
            let mut stmts = prefix;
            stmts.append(&mut self.class_expressions);
            self.class_expressions = outer;
            stmts.push(Stmt::Return {
                argument: Some(expr),
                span: return_span,
            });
            Box::new(Stmt::Block {
                body: stmts,
                span: return_span,
            })
        };

        self.async_depth = saved_async;
        self.in_generator = saved_generator;

        let span = Span::new(start, self.prev_span().end);
        let body = if is_async {
            Self::wrap_body_in_promise_resolve(body, span)
        } else {
            body
        };

        Ok(Expr::Function {
            name: None,
            params,
            body,
            type_annotation: None,
            arrow: true,
            span,
        })
    }

    /// `function (…) { … }`, or with `is_async` (its `async` consumed)
    /// `async function (…) { … }`, whose body is wrapped as an `async`
    /// declaration's (`wrap_body_in_promise_resolve`).
    fn parse_function_expression(&mut self, is_async: bool) -> Result<Expr> {
        let start = self.current_span().start;
        let func_span = self.current_span();

        self.expect(&Token::Function)?;
        self.next_fn_is_async = is_async;
        let generator = self.parse_generator_star()?;
        self.next_fn_is_async = false;

        let name = if let Token::Ident(name) = self.current().clone() {
            self.advance();
            Some(name)
        } else {
            None
        };

        // Check for type annotation if function has a name
        let type_annotation = if let Some(ref n) = name {
            self.try_get_type_annotation_for_function(func_span, n)
        } else {
            None
        };

        self.expect(&Token::LParen)?;
        let (params, prefix) = self.parse_parameters_with_prefix()?;
        self.expect(&Token::RParen)?;

        self.next_fn_is_generator = generator;
        self.next_fn_is_async = is_async;
        let body = Box::new(Self::prepend_param_destructuring(
            self.parse_function_body_block()?,
            prefix,
        ));
        let body = if is_async {
            Self::wrap_body_in_promise_resolve(body, Span::new(start, self.prev_span().end))
        } else if generator {
            Self::wrap_generator_body(body, Span::new(start, self.prev_span().end))
        } else {
            body
        };

        Ok(Expr::Function {
            name,
            params,
            body,
            type_annotation,
            arrow: false,
            span: Span::new(start, self.prev_span().end),
        })
    }

    // ========== Helper Methods ==========

    fn current(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .map(|s| &s.value)
            .unwrap_or(&Token::Eof)
    }

    fn current_span(&self) -> Span {
        self.tokens
            .get(self.pos)
            .map(|s| s.span)
            .unwrap_or_default()
    }

    fn prev_span(&self) -> Span {
        if self.pos > 0 {
            self.tokens
                .get(self.pos - 1)
                .map(|s| s.span)
                .unwrap_or_default()
        } else {
            Span::default()
        }
    }

    /// True if the byte range between the previous token's end and the
    /// current token's start contains a line terminator (LF / CR).
    /// Used by the ASI rules in `parse_return` / `parse_break` /
    /// `parse_continue` / `parse_throw` and by the postfix `++` / `--`
    /// arm to decide whether the next token belongs to the same
    /// statement.
    fn line_terminator_before_current(&self) -> bool {
        if self.source.is_empty() {
            return false;
        }
        let prev_end = self.prev_span().end.saturating_sub(self.base);
        let cur_start = self.current_span().start.saturating_sub(self.base);
        if cur_start <= prev_end {
            return false;
        }
        let between = &self.source.as_bytes()
            [prev_end.min(self.source.len())..cur_start.min(self.source.len())];
        between.iter().any(|&b| b == b'\n' || b == b'\r')
    }

    fn advance(&mut self) {
        if self.pos < self.tokens.len() {
            self.pos += 1;
        }
    }

    fn is_at_end(&self) -> bool {
        self.current() == &Token::Eof
    }

    fn check(&self, token: &Token) -> bool {
        std::mem::discriminant(self.current()) == std::mem::discriminant(token)
    }

    /// Whether the current token is the contextual keyword `word`
    /// (`of`, `from`, `as`): an identifier everywhere else, so
    /// `const from = 1` is a binding.
    fn check_word(&self, word: &str) -> bool {
        matches!(self.current(), Token::Ident(name) if name == word)
    }

    fn consume_word(&mut self, word: &str) -> bool {
        if self.check_word(word) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect_word(&mut self, word: &str) -> Result<()> {
        if self.consume_word(word) {
            Ok(())
        } else {
            Err(ParseError::UnexpectedToken {
                found: format!("{}", self.current()),
                expected: format!("`{}`", word),
                span: self.current_span(),
            }
            .into())
        }
    }

    fn peek_is(&self, token: &Token) -> bool {
        self.tokens
            .get(self.pos + 1)
            .map(|s| std::mem::discriminant(&s.value) == std::mem::discriminant(token))
            .unwrap_or(false)
    }

    fn consume_if(&mut self, token: &Token) -> bool {
        if self.check(token) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, token: &Token) -> Result<()> {
        if self.check(token) {
            self.advance();
            Ok(())
        } else {
            Err(ParseError::UnexpectedToken {
                found: format!("{}", self.current()),
                expected: format!("{}", token),
                span: self.current_span(),
            }
            .into())
        }
    }

    fn expect_ident(&mut self) -> Result<String> {
        if let Token::Ident(name) = self.current().clone() {
            self.advance();
            Ok(name)
        } else {
            Err(ParseError::UnexpectedToken {
                found: format!("{}", self.current()),
                expected: "identifier".to_string(),
                span: self.current_span(),
            }
            .into())
        }
    }

    /// Identifier or the keyword `default`. Used for names inside
    /// `export { … }` (and eventually `import { … }`) clauses where
    /// `default` is permitted to interoperate with `export default`.
    fn expect_module_name(&mut self) -> Result<String> {
        match self.current().clone() {
            Token::Ident(name) => {
                self.advance();
                Ok(name)
            }
            Token::Default => {
                self.advance();
                Ok("default".to_string())
            }
            _ => Err(ParseError::UnexpectedToken {
                found: format!("{}", self.current()),
                expected: "identifier or `default`".to_string(),
                span: self.current_span(),
            }
            .into()),
        }
    }

    /// Expect an identifier or keyword (for member access like obj.if)
    fn expect_ident_or_keyword(&mut self) -> Result<String> {
        match self.current().clone() {
            Token::Ident(name) => {
                self.advance();
                Ok(name)
            }
            tok if self.is_keyword(&tok) => {
                let name = self.keyword_to_string(&tok);
                self.advance();
                Ok(name)
            }
            _ => Err(ParseError::UnexpectedToken {
                found: format!("{}", self.current()),
                expected: "identifier or keyword".to_string(),
                span: self.current_span(),
            }
            .into()),
        }
    }

    fn expect_keyword(&mut self, kw: &str) -> Result<()> {
        if let Token::Ident(name) = self.current() {
            if name == kw {
                self.advance();
                return Ok(());
            }
        }
        Err(ParseError::UnexpectedToken {
            found: format!("{}", self.current()),
            expected: kw.to_string(),
            span: self.current_span(),
        }
        .into())
    }

    fn consume_semicolon(&mut self) {
        // Automatic semicolon insertion - just consume if present
        self.consume_if(&Token::Semicolon);
    }

    /// Try to get a type annotation that ends before the given span and matches the name
    fn try_get_type_annotation(&mut self, before_span: Span, name: &str) -> Option<TypeAnnotation> {
        // Look for a type annotation that ends before this position and matches the name
        while self.annotation_pos < self.type_annotations.len() {
            let ann = &self.type_annotations[self.annotation_pos];
            if ann.span.end <= before_span.start {
                if ann.name == name {
                    self.annotation_pos += 1;
                    return Some(ann.clone());
                }
                // Skip annotations that don't match
                self.annotation_pos += 1;
                continue;
            }
            break;
        }
        None
    }

    /// Try to get a type annotation that matches the name
    /// This is used for functions where the annotation appears before the function declaration
    fn try_get_type_annotation_for_function(
        &mut self,
        before_span: Span,
        name: &str,
    ) -> Option<TypeAnnotation> {
        // Look for a type annotation that ends before this position and matches the name
        while self.annotation_pos < self.type_annotations.len() {
            let ann = &self.type_annotations[self.annotation_pos];
            if ann.span.end <= before_span.start {
                if ann.name == name {
                    self.annotation_pos += 1;
                    return Some(ann.clone());
                }
                // Skip annotations that don't match
                self.annotation_pos += 1;
                continue;
            }
            break;
        }
        None
    }

    /// Try to get a JSDoc `@type` annotation (recorded by the scanner
    /// with `kind = JsDoc` and an empty `name`, signifying "attaches
    /// to the next binding") that ends before the given position.
    /// Consumes the annotation if found, returning it for the caller
    /// to attach to whichever property / declarator opens next.
    fn try_get_jsdoc_type_annotation(&mut self, before_span: Span) -> Option<TypeAnnotation> {
        while self.annotation_pos < self.type_annotations.len() {
            let ann = &self.type_annotations[self.annotation_pos];
            if ann.span.end > before_span.start {
                break;
            }
            if ann.kind == AnnotationKind::JsDoc && ann.name.is_empty() {
                self.annotation_pos += 1;
                return Some(ann.clone());
            }
            // Non-JSDoc annotation that didn't match by name at its
            // expected attach point — skip so we keep scanning.
            self.annotation_pos += 1;
        }
        None
    }
}

/// A method's annotation states its parameters and result, which hold for
/// every call. It can't have type parameters (`<a>`): a method is a member
/// of its instance, whose type is the same at every use, so `<a>` would
/// not be checked as "for every `a`", as on a function. Nor can it say
/// `this:`: a method's `this` is the object it is on.
fn check_method_annotation(ann: &TypeAnnotation, method: &str) -> Result<()> {
    let content = ann.content.trim_start();
    let says_this = content.strip_prefix('(').is_some_and(|rest| {
        rest.trim_start()
            .strip_prefix("this")
            .is_some_and(|r| r.trim_start().starts_with(':'))
    });
    let feature = if content.starts_with('<') {
        format!(
            "type parameters (`<…>`) in the annotation of the method `{method}`: a \
             method's type is its instance's, the same at every call, and inty has no \
             method generic at each call (a known gap: see \"Functions generic at each \
             call, inside a type\" in docs/type-system.md). Write the types it has, or a \
             generic function taking the instance (`/** function {method}<R>(self: C, …) \
             => R */`)"
        )
    } else if says_this {
        format!(
            "`this:` in the annotation of the method `{method}`: its `this` is the \
             object it is on (leave `this:` out)"
        )
    } else {
        return Ok(());
    };
    Err(ParseError::Unsupported {
        feature,
        span: ann.span,
    }
    .into())
}

/// What a constructor's annotation, `/** method constructor(x: T, y: U)
/// => Undefined */`, says of its parameters: each one's type
/// (`Param::type_ast`, a [`crate::types::TypeAst::Annotation`], read when
/// the class is inferred, so it may name a class declared after this
/// one). The class's factory takes the constructor's parameters but has
/// no annotation of its own, since its instance's type is the class's.
/// The parameters are the constructor's, in order, named as it names
/// them.
fn annotate_constructor_params(ann: &TypeAnnotation, params: &mut [Param]) -> Result<()> {
    let fail = |feature: String| -> crate::error::IntyError {
        ParseError::Unsupported {
            feature,
            span: ann.span,
        }
        .into()
    };
    let content = ann.content.as_str();
    let (pieces, ret) = split_function_annotation(content).ok_or_else(|| {
        fail(
            "a constructor's annotation that isn't a function type: write \
             `/** method constructor(x: T) => Undefined */`"
                .to_string(),
        )
    })?;
    if ret.trim() != "Undefined" {
        return Err(fail(format!(
            "a constructor's annotation returning `{}`: a constructor returns `Undefined` \
             (`new` gives the instance)",
            ret.trim()
        )));
    }
    if pieces.len() != params.len() {
        return Err(fail(format!(
            "a constructor's annotation with {} parameters, for a constructor taking {}",
            pieces.len(),
            params.len()
        )));
    }
    for ((start, piece), param) in pieces.into_iter().zip(params.iter_mut()) {
        let (name, optional, ty_at) = match annotation_param_name(piece) {
            Some((name, optional, at)) => (Some(name), optional, at),
            None => (None, false, 0),
        };
        if let Some(name) = &name {
            if name.starts_with("...") {
                return Err(fail(format!(
                    "a rest parameter, `{name}`, in a constructor's annotation"
                )));
            }
            if *name != param.name && !param.name.starts_with("$destr$") {
                return Err(fail(format!(
                    "a constructor's annotation naming the parameter `{}` where the \
                     constructor has `{}`",
                    name, param.name
                )));
            }
        }
        let ty_text = &piece[ty_at..];
        let lead = ty_text.len() - ty_text.trim_start().len();
        let ty_text = ty_text.trim();
        if optional {
            return Err(fail(format!(
                "a parameter that may be left out, `{0}?:`, in a constructor's annotation: \
                 `new` passes a class's constructor all its parameters (declare it \
                 `{0}: {1} | Undefined`, and pass `undefined`)",
                param.name, ty_text
            )));
        }
        param.type_ast = Some(crate::types::TypeAst::Annotation {
            text: ty_text.to_string(),
            start: ann.content_start.map(|c| c + start + ty_at + lead),
        });
    }
    Ok(())
}

/// The parameters of a function type's text, `(x: T, y: U) => R`: each
/// with its offset in `text`, and the text after the top-level `=>`.
/// Brackets and string literals nest; `None` when it isn't of that form.
fn split_function_annotation(text: &str) -> Option<(Vec<(usize, &str)>, &str)> {
    let open = text.len() - text.trim_start().len();
    if !text[open..].starts_with('(') {
        return None;
    }
    let bytes = text.as_bytes();
    let mut depth = 0usize;
    let mut quote: Option<u8> = None;
    let mut pieces = Vec::new();
    let mut piece_start = open + 1;
    let mut i = open;
    let close = loop {
        let c = *bytes.get(i)?;
        if let Some(q) = quote {
            if c == b'\\' {
                i += 1;
            } else if c == q {
                quote = None;
            }
        } else {
            match c {
                b'"' | b'\'' | b'`' => quote = Some(c),
                b'(' | b'[' | b'{' | b'<' => depth += 1,
                b'>' if i > 0 && bytes[i - 1] == b'=' => {}
                b')' | b']' | b'}' | b'>' => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 {
                        break i;
                    }
                }
                b',' if depth == 1 => {
                    pieces.push((piece_start, &text[piece_start..i]));
                    piece_start = i + 1;
                }
                _ => {}
            }
        }
        i += 1;
    };
    let last = &text[piece_start..close];
    if !last.trim().is_empty() {
        pieces.push((piece_start, last));
    } else if !pieces.is_empty() {
        // A trailing comma.
    }
    let after = text[close + 1..].trim_start();
    let ret = after.strip_prefix("=>")?;
    Some((pieces, ret))
}

/// The name of a parameter in a function type's text (`x: T`, `x?: T`,
/// `...xs: T[]`): the name (with its `...`), whether it is optional, and
/// where its type starts. `None` for a bare type.
fn annotation_param_name(piece: &str) -> Option<(String, bool, usize)> {
    let lead = piece.len() - piece.trim_start().len();
    let rest = &piece[lead..];
    let dots = if rest.starts_with("...") { 3 } else { 0 };
    let ident_len = rest[dots..]
        .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$'))
        .unwrap_or(rest.len() - dots);
    if ident_len == 0 {
        return None;
    }
    let name_end = dots + ident_len;
    let after = &rest[name_end..];
    let trimmed = after.trim_start();
    let (optional, trimmed) = match trimmed.strip_prefix('?') {
        Some(t) => (true, t.trim_start()),
        None => (false, trimmed),
    };
    let colon_rest = trimmed.strip_prefix(':')?;
    let ty_at = lead + rest.len() - colon_rest.len();
    Some((rest[..name_end].to_string(), optional, ty_at))
}

/// Parse source code into an AST
pub fn parse(source: &str) -> Result<Program> {
    parse_at(source, 0)
}

/// [`parse`], with every span shifted by `base`: the span range a
/// [`crate::error::SourceMap`] reserved for the file. (A lexing error's
/// span stays unshifted, local to `source`.)
pub fn parse_at(source: &str, base: usize) -> Result<Program> {
    use crate::frontends::javascript::lexer::Scanner;

    let scanner = Scanner::new(source);
    let (mut tokens, mut type_annotations, mut type_aliases, mut type_imports) =
        scanner.tokenize()?;
    if base != 0 {
        let shift = |s: &mut crate::span::Span| {
            s.start += base;
            s.end += base;
        };
        tokens.iter_mut().for_each(|t| shift(&mut t.span));
        for a in &mut type_annotations {
            shift(&mut a.span);
            a.content_start = a.content_start.map(|c| c + base);
        }
        for a in &mut type_aliases {
            shift(&mut a.span);
            a.content_start = a.content_start.map(|c| c + base);
        }
        for i in &mut type_imports {
            shift(&mut i.span);
            i.names.iter_mut().for_each(|n| shift(&mut n.span));
        }
    }

    let mut parser = Parser::with_source(tokens, type_annotations, source.to_string());
    parser.base = base;
    let mut program = parser.parse_program()?;
    program.type_aliases = type_aliases;
    program.type_imports = type_imports;
    Ok(program)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_expr(source: &str) -> Expr {
        let program = parse(source).unwrap();
        match &program.statements[0] {
            Stmt::Expr { expression, .. } => expression.clone(),
            _ => panic!("Expected expression statement"),
        }
    }

    #[test]
    fn test_literals() {
        assert!(matches!(
            parse_expr("42"),
            Expr::Lit { value: Literal::Number(n), .. } if n == 42.0
        ));
        assert!(matches!(
            parse_expr("\"hello\""),
            Expr::Lit { value: Literal::String(s), .. } if s == "hello"
        ));
        assert!(matches!(
            parse_expr("true"),
            Expr::Lit {
                value: Literal::Boolean(true),
                ..
            }
        ));
    }

    #[test]
    fn test_binary_ops() {
        assert!(matches!(
            parse_expr("1 + 2"),
            Expr::Binary { op: BinOp::Add, .. }
        ));
        assert!(matches!(
            parse_expr("a && b"),
            Expr::Binary { op: BinOp::And, .. }
        ));
    }

    #[test]
    fn test_function_call() {
        assert!(matches!(parse_expr("foo()"), Expr::Call { .. }));
        assert!(matches!(parse_expr("foo(1, 2)"), Expr::Call { .. }));
    }

    #[test]
    fn test_member_access() {
        assert!(matches!(parse_expr("a.b"), Expr::Member { .. }));
        assert!(matches!(parse_expr("a[0]"), Expr::ComputedMember { .. }));
    }

    #[test]
    fn test_var_declaration() {
        let program = parse("var x = 1;").unwrap();
        assert!(matches!(&program.statements[0], Stmt::Var { .. }));
    }

    #[test]
    fn test_function_declaration() {
        let program = parse("function foo(a, b) { return a + b; }").unwrap();
        assert!(matches!(&program.statements[0], Stmt::FunctionDecl { .. }));
    }

    #[test]
    fn test_exponentiation_operator() {
        // Test ** operator
        assert!(matches!(
            parse_expr("2 ** 3"),
            Expr::Binary { op: BinOp::Pow, .. }
        ));

        // Test **= operator
        let program = parse("x **= 2;").unwrap();
        assert!(matches!(
            &program.statements[0],
            Stmt::Expr {
                expression: Expr::Assign {
                    op: AssignOp::PowAssign,
                    ..
                },
                ..
            }
        ));
    }

    #[test]
    fn test_regex_literals() {
        // Test simple regex
        assert!(matches!(
            parse_expr("/hello/"),
            Expr::Lit { value: Literal::Regex { pattern, flags }, .. }
            if pattern == "hello" && flags.is_empty()
        ));

        // Test regex with flags
        assert!(matches!(
            parse_expr("/[a-z]+/gi"),
            Expr::Lit { value: Literal::Regex { pattern, flags }, .. }
            if pattern == "[a-z]+" && flags == "gi"
        ));
    }

    #[test]
    fn test_unicode_identifiers() {
        // Test unicode variable names
        let program = parse("var café = 1;").unwrap();
        if let Stmt::Var { declarations, .. } = &program.statements[0] {
            assert_eq!(declarations[0].name, "café");
        } else {
            panic!("Expected var declaration");
        }

        // Test unicode identifier in expression
        assert!(matches!(
            parse_expr("π"),
            Expr::Ident { name, .. } if name == "π"
        ));
    }

    #[test]
    fn test_for_in_loop() {
        // Test for...in with variable declaration
        let program = parse("for (var key in obj) {}").unwrap();
        assert!(matches!(&program.statements[0], Stmt::ForIn { .. }));

        // Test for...in with existing variable
        let program = parse("var k; for (k in obj) {}").unwrap();
        assert!(matches!(&program.statements[1], Stmt::ForIn { .. }));

        // Test that 'in' in for-loop init doesn't get parsed as binary operator
        let program = parse("for (i in obj) {}").unwrap();
        assert!(matches!(&program.statements[0], Stmt::ForIn { .. }));
    }

    #[test]
    fn test_keywords_as_property_names() {
        // Test keywords as object property keys (wrap in parens to avoid ambiguity with block)
        let expr = parse_expr("({if: 1, else: 2, for: 3})");
        if let Expr::Object { properties, .. } = expr {
            assert_eq!(properties.len(), 3);
            // Check that we parsed 'if', 'else', 'for' as property keys
            if let PropDef::Property {
                key: PropKey::Ident(name),
                ..
            } = &properties[0]
            {
                assert_eq!(name, "if");
            } else {
                panic!("Expected property with 'if' key");
            }
        } else {
            panic!("Expected object literal");
        }

        // Test keywords in member access
        assert!(matches!(
            parse_expr("obj.if"),
            Expr::Member { property, .. } if property == "if"
        ));

        assert!(matches!(
            parse_expr("obj.else"),
            Expr::Member { property, .. } if property == "else"
        ));
    }

    #[test]
    fn test_get_set_methods_vs_accessors() {
        // Test methods named 'get' and 'set' (not accessors)
        let expr = parse_expr("({get() { return 1; }, set() { return 2; }})");
        if let Expr::Object { properties, .. } = expr {
            assert_eq!(properties.len(), 2);
            assert!(
                matches!(&properties[0], PropDef::Method { key: PropKey::Ident(name), .. } if name == "get")
            );
            assert!(
                matches!(&properties[1], PropDef::Method { key: PropKey::Ident(name), .. } if name == "set")
            );
        } else {
            panic!("Expected object with method properties");
        }

        // Test actual getter/setter syntax
        let expr = parse_expr("({get prop() { return 1; }, set prop(v) { }})");
        if let Expr::Object { properties, .. } = expr {
            assert_eq!(properties.len(), 2);
            assert!(
                matches!(&properties[0], PropDef::Getter { key: PropKey::Ident(name), .. } if name == "prop")
            );
            assert!(
                matches!(&properties[1], PropDef::Setter { key: PropKey::Ident(name), .. } if name == "prop")
            );
        } else {
            panic!("Expected object with getter/setter");
        }
    }

    #[test]
    fn test_template_literal_no_substitution() {
        let expr = parse_expr("`hello world`");
        assert!(matches!(
            expr,
            Expr::TemplateLiteral { quasis, expressions, .. }
            if quasis == vec!["hello world".to_string()] && expressions.is_empty()
        ));
    }

    #[test]
    fn test_template_literal_with_substitution() {
        let expr = parse_expr("`hello ${name}!`");
        if let Expr::TemplateLiteral {
            quasis,
            expressions,
            ..
        } = expr
        {
            assert_eq!(quasis, vec!["hello ".to_string(), "!".to_string()]);
            assert_eq!(expressions.len(), 1);
            assert!(matches!(&expressions[0], Expr::Ident { name, .. } if name == "name"));
        } else {
            panic!("Expected template literal");
        }
    }

    #[test]
    fn test_template_literal_multiple_substitutions() {
        let expr = parse_expr("`${a} + ${b} = ${c}`");
        if let Expr::TemplateLiteral {
            quasis,
            expressions,
            ..
        } = expr
        {
            assert_eq!(
                quasis,
                vec![
                    "".to_string(),
                    " + ".to_string(),
                    " = ".to_string(),
                    "".to_string()
                ]
            );
            assert_eq!(expressions.len(), 3);
        } else {
            panic!("Expected template literal");
        }
    }

    #[test]
    fn test_template_literal_complex_expression() {
        let expr = parse_expr("`result: ${1 + 2}`");
        if let Expr::TemplateLiteral {
            quasis,
            expressions,
            ..
        } = expr
        {
            assert_eq!(quasis, vec!["result: ".to_string(), "".to_string()]);
            assert_eq!(expressions.len(), 1);
            assert!(matches!(
                &expressions[0],
                Expr::Binary { op: BinOp::Add, .. }
            ));
        } else {
            panic!("Expected template literal");
        }
    }

    #[test]
    fn test_import_default() {
        let program = parse("import foo from 'module';").unwrap();
        if let Stmt::Import {
            specifiers, source, ..
        } = &program.statements[0]
        {
            assert_eq!(source, "module");
            assert_eq!(specifiers.len(), 1);
            assert!(
                matches!(&specifiers[0], ImportSpecifier::Default { local, .. } if local == "foo")
            );
        } else {
            panic!("Expected import statement");
        }
    }

    #[test]
    fn test_import_named() {
        let program = parse("import { foo, bar as baz } from 'module';").unwrap();
        if let Stmt::Import {
            specifiers, source, ..
        } = &program.statements[0]
        {
            assert_eq!(source, "module");
            assert_eq!(specifiers.len(), 2);
            assert!(
                matches!(&specifiers[0], ImportSpecifier::Named { imported, local, .. } if imported == "foo" && local == "foo")
            );
            assert!(
                matches!(&specifiers[1], ImportSpecifier::Named { imported, local, .. } if imported == "bar" && local == "baz")
            );
        } else {
            panic!("Expected import statement");
        }
    }

    #[test]
    fn test_import_default_and_named() {
        let program = parse("import init, { check_types } from './pkg/inty.js';").unwrap();
        if let Stmt::Import {
            specifiers, source, ..
        } = &program.statements[0]
        {
            assert_eq!(source, "./pkg/inty.js");
            assert_eq!(specifiers.len(), 2);
            assert!(
                matches!(&specifiers[0], ImportSpecifier::Default { local, .. } if local == "init")
            );
            assert!(
                matches!(&specifiers[1], ImportSpecifier::Named { imported, local, .. } if imported == "check_types" && local == "check_types")
            );
        } else {
            panic!("Expected import statement");
        }
    }

    #[test]
    fn test_import_namespace() {
        let program = parse("import * as utils from 'utils';").unwrap();
        if let Stmt::Import {
            specifiers, source, ..
        } = &program.statements[0]
        {
            assert_eq!(source, "utils");
            assert_eq!(specifiers.len(), 1);
            assert!(
                matches!(&specifiers[0], ImportSpecifier::Namespace { local, .. } if local == "utils")
            );
        } else {
            panic!("Expected import statement");
        }
    }

    #[test]
    fn test_import_side_effect() {
        let program = parse("import 'polyfill';").unwrap();
        if let Stmt::Import {
            specifiers, source, ..
        } = &program.statements[0]
        {
            assert_eq!(source, "polyfill");
            assert!(specifiers.is_empty());
        } else {
            panic!("Expected import statement");
        }
    }

    // ----- P4: class field declarations + modifier tolerance -----

    fn parse_class_factory(source: &str) -> Vec<PropDef> {
        let program = parse(source).unwrap();
        // The class declaration desugars to `function Name(args) { return { ... }; }`.
        let stmt = program.statements.last().unwrap();
        if let Stmt::FunctionDecl { body, .. } = stmt {
            if let Stmt::Block { body, .. } = body.as_ref() {
                if let Some(Stmt::Return {
                    argument: Some(Expr::Object { properties, .. }),
                    ..
                }) = body.last()
                {
                    return properties.clone();
                }
            }
        }
        panic!(
            "class did not desugar to expected factory function shape: {:?}",
            stmt
        );
    }

    #[test]
    fn class_fields_with_initializers_become_props() {
        let props = parse_class_factory("class C { a = 0; b = \"hi\"; c = []; constructor() {} }");
        let names: Vec<_> = props
            .iter()
            .filter_map(|p| match p {
                PropDef::Property {
                    key: PropKey::Ident(n),
                    ..
                } => Some(n.clone()),
                _ => None,
            })
            .collect();
        assert!(names.contains(&"a".to_string()));
        assert!(names.contains(&"b".to_string()));
        assert!(names.contains(&"c".to_string()));
    }

    #[test]
    fn class_modifier_tolerance() {
        // Modifiers parse and are erased. Constructor still gets the field
        // values via `this.NAME = …`, so the desugared object literal has
        // the fields.
        let props = parse_class_factory(
            "class C { private name; private count = 0; readonly tag = \"c\"; \
             constructor(name) { this.name = name; } }",
        );
        let names: Vec<_> = props
            .iter()
            .filter_map(|p| match p {
                PropDef::Property {
                    key: PropKey::Ident(n),
                    ..
                } => Some(n.clone()),
                _ => None,
            })
            .collect();
        assert!(names.contains(&"name".to_string()));
        assert!(names.contains(&"count".to_string()));
        assert!(names.contains(&"tag".to_string()));
    }

    #[test]
    fn class_ts_inline_annotation_attaches_to_field() {
        // The TS-style `: Number` annotation on a field declaration
        // becomes a TypeAnnotation whose name matches the field name.
        let props = parse_class_factory("class C { count: Number = 0; constructor() {} }");
        let count_prop = props
            .iter()
            .find(|p| {
                matches!(
                    p,
                    PropDef::Property { key: PropKey::Ident(n), .. } if n == "count"
                )
            })
            .expect("count field");
        if let PropDef::Property {
            type_annotation, ..
        } = count_prop
        {
            let ann = type_annotation.as_ref().expect("annotation present");
            assert_eq!(ann.name, "count");
            assert_eq!(ann.content.trim(), "Number");
        } else {
            panic!("expected Property");
        }
    }

    #[test]
    fn class_ts_annotation_moves_to_constructor_assignment() {
        // A declaration-only annotated field with a constructor that
        // sets it: the annotation moves to the constructor-extracted
        // property so the constructor parameter gets type-checked
        // against the declared type.
        let props = parse_class_factory(
            "class C { name: String; constructor(name) { this.name = name; } }",
        );
        let name_prop = props
            .iter()
            .find(|p| {
                matches!(
                    p,
                    PropDef::Property { key: PropKey::Ident(n), .. } if n == "name"
                )
            })
            .expect("name field");
        if let PropDef::Property {
            value,
            type_annotation,
            ..
        } = name_prop
        {
            assert!(matches!(value, Expr::Ident { .. }));
            let ann = type_annotation.as_ref().expect("annotation moved");
            assert_eq!(ann.name, "name");
            assert_eq!(ann.content.trim(), "String");
        } else {
            panic!("expected Property");
        }
    }

    #[test]
    fn class_duplicate_field_rejected() {
        let result = parse("class C { a; a = 1; constructor() {} }");
        let err = result.expect_err("duplicate field should error");
        let msg = format!("{:?}", err);
        assert!(msg.contains("duplicate field"), "got: {}", msg);
    }

    #[test]
    fn class_field_array_type_annotation() {
        // Array brackets in the type don't terminate the type span
        // (depth-counting on `[ ]`).
        let props = parse_class_factory("class C { items: Item[] = []; constructor() {} }");
        let prop = props
            .iter()
            .find(|p| {
                matches!(
                    p,
                    PropDef::Property { key: PropKey::Ident(n), .. } if n == "items"
                )
            })
            .expect("items field");
        if let PropDef::Property {
            type_annotation, ..
        } = prop
        {
            let ann = type_annotation.as_ref().expect("annotation");
            assert_eq!(ann.content.trim(), "Item[]");
        }
    }
}
