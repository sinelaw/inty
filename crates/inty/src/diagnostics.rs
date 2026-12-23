//! Diagnostic printing for inty errors.

use std::io::Write;

use ariadne::{Color, ColorGenerator, Config, Fmt, Label, Report, ReportKind};

use crate::error::{IntyError, LexError, ParseError, SourceMap, TypeError};
use crate::infer::InferWarning;
use crate::span::Span;

/// Ariadne interprets label offsets as character (Unicode scalar) indices,
/// not byte offsets. Inty's lexer tracks positions in bytes, so every
/// span destined for ariadne must be converted first. If this conversion is
/// skipped, any multi-byte character (including non-ASCII letters, emoji,
/// and typographic symbols) earlier in the source shifts the underline to
/// the right by the extra bytes those characters occupy.
///
/// The conversion also rounds a byte offset that lands inside a multi-byte
/// sequence down to the preceding character boundary, so we never split a
/// grapheme in the middle.
fn byte_to_char_offset(source: &str, byte_offset: usize) -> usize {
    if byte_offset >= source.len() {
        return source.chars().count();
    }
    let mut boundary = byte_offset;
    while boundary > 0 && !source.is_char_boundary(boundary) {
        boundary -= 1;
    }
    source[..boundary].chars().count()
}

/// Convert a inty byte-offset span to the character-offset range that
/// ariadne expects.
fn char_range(source: &str, span: Span) -> std::ops::Range<usize> {
    let start = byte_to_char_offset(source, span.start);
    let end = byte_to_char_offset(source, span.end);
    start..end
}

/// The files a diagnostic's labels can point into: the one it is
/// reported against (`filename` / `source`, where a span below
/// [`SourceMap::BASE`] is) and the imported modules of a [`SourceMap`].
struct Files<'a> {
    filename: &'a str,
    source: &'a str,
    map: &'a SourceMap,
}

impl Files<'_> {
    /// The file `span` is in and its character range there.
    fn loc(&self, span: Span) -> (String, std::ops::Range<usize>) {
        match self.map.locate(span) {
            Some((file, local)) => (file.path.clone(), char_range(&file.text, local)),
            None => (self.filename.to_string(), char_range(self.source, span)),
        }
    }

    /// An ariadne cache holding every file.
    fn cache(&self) -> impl ariadne::Cache<String> + '_ {
        let mut all: Vec<(String, String)> =
            vec![(self.filename.to_string(), self.source.to_string())];
        for (path, text) in self.map.files() {
            if path != self.filename {
                all.push((path.to_string(), text.to_string()));
            }
        }
        ariadne::sources(all)
    }
}

/// Print a inty error with colored diagnostics to stderr.
pub fn print_error(filename: &str, source: &str, error: &IntyError) {
    let _ = write_error(std::io::stderr(), filename, source, error, true);
}

/// Print a inty error to stderr without ANSI color escapes.
pub fn print_error_plain(filename: &str, source: &str, error: &IntyError) {
    let _ = write_error(std::io::stderr(), filename, source, error, false);
}

/// [`print_error`] / [`print_error_plain`] for a program with imported
/// modules: labels are rendered in the file their span is in.
pub fn print_error_in(
    filename: &str,
    source: &str,
    map: &SourceMap,
    error: &IntyError,
    color: bool,
) {
    let _ = write_error_in(std::io::stderr(), filename, source, map, error, color);
}

/// [`print_warning`] for a program with imported modules.
pub fn print_warning_in(
    filename: &str,
    source: &str,
    map: &SourceMap,
    warning: &InferWarning,
    color: bool,
) {
    let _ = write_warning_in(std::io::stderr(), filename, source, map, warning, color);
}

/// Print a non-fatal inference warning with colored diagnostics to stderr.
pub fn print_warning(filename: &str, source: &str, warning: &InferWarning) {
    let _ = write_warning(std::io::stderr(), filename, source, warning, true);
}

/// Print a non-fatal inference warning to stderr without ANSI color escapes.
pub fn print_warning_plain(filename: &str, source: &str, warning: &InferWarning) {
    let _ = write_warning(std::io::stderr(), filename, source, warning, false);
}

/// Render a non-fatal inference warning into `writer`.
pub fn write_warning<W: Write>(
    writer: W,
    filename: &str,
    source: &str,
    warning: &InferWarning,
    color: bool,
) -> std::io::Result<()> {
    write_warning_in(
        writer,
        filename,
        source,
        &SourceMap::default(),
        warning,
        color,
    )
}

/// [`write_warning`] for a program with imported modules.
pub fn write_warning_in<W: Write>(
    mut writer: W,
    filename: &str,
    source: &str,
    map: &SourceMap,
    warning: &InferWarning,
    color: bool,
) -> std::io::Result<()> {
    let files = Files {
        filename,
        source,
        map,
    };
    let config = Config::new().with_color(color);
    let loc = files.loc(warning.span);
    let report = Report::build(ReportKind::Warning, loc.clone())
        .with_config(config)
        .with_message(&warning.message)
        .with_label(
            Label::new(loc)
                .with_message(&warning.message)
                .with_color(Color::Yellow),
        );

    writeln!(writer)?;
    report.finish().write(files.cache(), &mut writer)?;
    writeln!(writer)?;
    Ok(())
}

/// Render a inty error into `writer`.
///
/// Extracted from [`print_error`] so tests (and future consumers that
/// pipe diagnostics) can inspect the rendered output without spawning
/// the binary or capturing a global stderr. Set `color = false` to
/// suppress ANSI escape sequences — the CLI uses this for `--no-color`
/// and tests use it to assert on plain text directly.
pub fn write_error<W: Write>(
    writer: W,
    filename: &str,
    source: &str,
    error: &IntyError,
    color: bool,
) -> std::io::Result<()> {
    write_error_in(
        writer,
        filename,
        source,
        &SourceMap::default(),
        error,
        color,
    )
}

/// [`write_error`] for a program with imported modules: each label is
/// rendered in the file its span is in (see [`SourceMap`]).
pub fn write_error_in<W: Write>(
    writer: W,
    filename: &str,
    source: &str,
    map: &SourceMap,
    error: &IntyError,
    color: bool,
) -> std::io::Result<()> {
    // A requirement of a generic function that fails at a use of it: the
    // error at the use, and where the function requires it.
    if let Some(TypeError::RequiredBy { inner, origin }) = error.as_type() {
        let inner = IntyError::Type(inner.clone());
        let required = (
            *origin,
            "required here, in the body of the function this uses".to_string(),
        );
        return write_error_with(writer, filename, source, map, &inner, color, Some(required));
    }
    write_error_with(writer, filename, source, map, error, color, None)
}

#[allow(clippy::too_many_arguments)]
fn write_error_with<W: Write>(
    mut writer: W,
    filename: &str,
    source: &str,
    map: &SourceMap,
    error: &IntyError,
    color: bool,
    related: Option<(Span, String)>,
) -> std::io::Result<()> {
    let files = Files {
        filename,
        source,
        map,
    };
    let config = Config::new().with_color(color);
    // `Fmt::fg` always emits ANSI escapes, independent of ariadne's Config.
    // Wrap it so message strings stay plain when `color` is false.
    let tint = |s: &str, c: Color| -> String {
        if color {
            s.fg(c).to_string()
        } else {
            s.to_string()
        }
    };
    // Handle UnificationError specially since it has multiple labels
    if let Some(TypeError::UnificationError {
        expected,
        found,
        member,
        whole,
        span,
        context,
        expected_origin,
        found_origin,
    }) = error.as_type()
    {
        let mut colors = ColorGenerator::new();
        let expected_color = colors.next();
        let found_color = colors.next();
        let error_color = Color::Red;

        let at = crate::error::in_member(member.as_deref());
        let msg = format!(
            "Type mismatch{at}: {} '{}', {} '{}'",
            tint("expected", expected_color),
            expected,
            tint("found", found_color),
            found
        );

        let main = files.loc(*span);
        let mut report = Report::build(ReportKind::Error, main.clone())
            .with_config(config)
            .with_message(&msg)
            .with_label(Label::new(main).with_message(&msg).with_color(error_color));

        if let Some(ctx) = context {
            report.add_help(ctx.clone());
        }
        if let Some((span, what)) = &related {
            report = report.with_label(
                Label::new(files.loc(*span))
                    .with_message(what)
                    .with_color(Color::Cyan),
            );
        }

        if let Some(origin) = expected_origin {
            report = report.with_label(
                Label::new(files.loc(origin.span()))
                    .with_message(format!(
                        "{} type: from {}",
                        tint("Expected", expected_color),
                        origin.description()
                    ))
                    .with_color(expected_color),
            );
        }

        if let Some(origin) = found_origin {
            report = report.with_label(
                Label::new(files.loc(origin.span()))
                    .with_message(format!(
                        "{} type: from {}",
                        tint("Found", found_color),
                        origin.description()
                    ))
                    .with_color(found_color),
            );
        }

        // Add footer note explaining why this is an error: the larger
        // types the member is in, when known.
        report.add_note(match (member, whole.as_deref()) {
            (Some(m), Some((whole_expected, whole_found))) => format!(
                "`{m}` is a member of the types compared: {} '{}', {} '{}'",
                tint("expected", expected_color),
                whole_expected,
                tint("found", found_color),
                whole_found
            ),
            _ => format!(
                "Cannot unify {} '{}' with {} '{}'",
                tint("expected", expected_color),
                expected,
                tint("found", found_color),
                found
            ),
        });

        writeln!(writer)?;
        report.finish().write(files.cache(), &mut writer)?;
        writeln!(writer)?;
        return Ok(());
    }

    // Handle all other errors with single note
    let (message, span, note) = match error {
        IntyError::Lex(e) => match e {
            LexError::UnexpectedCharacter { ch, span } => {
                (format!("Unexpected character: '{}'", ch), *span, None)
            }
            LexError::UnterminatedString { span } => {
                ("Unterminated string literal".to_string(), *span, None)
            }
            LexError::UnterminatedRegex { span } => {
                ("Unterminated regex literal".to_string(), *span, None)
            }
            LexError::InvalidEscapeSequence { span } => {
                ("Invalid escape sequence".to_string(), *span, None)
            }
            LexError::UnterminatedComment { span } => {
                ("Unterminated comment".to_string(), *span, None)
            }
            LexError::InvalidNumber { span } => ("Invalid number literal".to_string(), *span, None),
            LexError::MalformedTypeImport { span } => (e.to_string(), *span, None),
        },

        IntyError::Parse(e) => match e {
            ParseError::UnexpectedToken {
                found,
                expected,
                span,
            } => (
                format!("Unexpected token: found '{}', expected {}", found, expected),
                *span,
                None,
            ),
            ParseError::UnexpectedEof { span } => {
                ("Unexpected end of file".to_string(), *span, None)
            }
            ParseError::InvalidAssignmentTarget { span } => {
                ("Invalid assignment target".to_string(), *span, None)
            }
            ParseError::DuplicateProperty { name, span } => {
                (format!("Duplicate property: '{}'", name), *span, None)
            }
            ParseError::InvalidForInTarget { span } => (
                "Invalid left-hand side in for-in/of loop".to_string(),
                *span,
                None,
            ),
            ParseError::BreakOutsideLoop { span } => {
                ("'break' outside of loop or switch".to_string(), *span, None)
            }
            ParseError::ContinueOutsideLoop { span } => {
                ("'continue' outside of loop".to_string(), *span, None)
            }
            ParseError::ReturnOutsideFunction { span } => {
                ("'return' outside of function".to_string(), *span, None)
            }
            ParseError::Unsupported { feature, span } => {
                (format!("Unsupported construct: {}", feature), *span, None)
            }
            ParseError::LocalReferencedBeforeAssignment { name, span } => (
                format!("Local variable '{}' referenced before assignment", name),
                *span,
                Some("Declare it 'global' to rebind a module-level variable".to_string()),
            ),
        },

        IntyError::Type(e) => match &**e {
            TypeError::UnificationError { .. } => {
                unreachable!("UnificationError is handled above")
            }
            TypeError::OccursCheck { var, ty, span } => (
                format!("Infinite type: {} occurs in {}", var, ty),
                *span,
                Some("This would create an infinite type".to_string()),
            ),
            TypeError::UndefinedVariable { name, span } => {
                (format!("Undefined variable: '{}'", name), *span, None)
            }
            TypeError::PropertyNotFound {
                prop,
                obj_type,
                span,
            } => (
                format!(
                    "Property '{}' not found in type {}",
                    crate::error::shown_prop(prop),
                    obj_type
                ),
                *span,
                None,
            ),
            TypeError::PropertyOfNullable {
                prop,
                obj_type,
                nothing,
                span,
            } => (
                format!(
                    "Property '{}' not found in type {}: the value may be {}",
                    prop, obj_type, nothing
                ),
                *span,
                Some(format!(
                    "test it first (`if (x {test}) x.{prop}`) or give a default \
                     (`(x ?? fallback).{prop}`); to test a property, copy it into a \
                     `const` and test that",
                    // `!= null` rules out both nothings.
                    test = match *nothing {
                        "null or undefined" => "!= null".to_string(),
                        n => format!("!== {n}"),
                    },
                )),
            ),
            TypeError::PresenceMismatch {
                expected,
                found,
                span,
            } => (
                format!("Presence mismatch: expected {}, found {}", expected, found),
                *span,
                None,
            ),
            TypeError::NotAFunction { ty, span } => {
                (format!("Type '{}' is not a function", ty), *span, None)
            }
            TypeError::ArityMismatch {
                expected,
                found,
                rest: Some(rest),
                span,
            } => {
                let fixed = expected.saturating_sub(crate::types::REST_PARAMS);
                (
                    format!(
                        "Arity mismatch: the function takes at most {expected} arguments \
                         ({fixed} and {} for `...{rest}`), but {found} are passed",
                        crate::types::REST_PARAMS
                    ),
                    *span,
                    Some(format!(
                        "a rest parameter takes up to {} arguments, all of one type: inty \
                         has no variadic calls. Pass an array instead (`...{rest}` becomes \
                         `{rest}`, called with `[a, b, …]`)",
                        crate::types::REST_PARAMS
                    )),
                )
            }
            TypeError::ArityMismatch {
                expected,
                found,
                span,
                ..
            } => (
                format!(
                    "Arity mismatch: the function takes {} argument{}, but {} {} passed",
                    expected,
                    if *expected == 1 { "" } else { "s" },
                    found,
                    if *found == 1 { "is" } else { "are" }
                ),
                *span,
                Some(
                    "a parameter declared `name?: T` may be left out; a callback may \
                     take fewer parameters than it is passed"
                        .to_string(),
                ),
            ),
            TypeError::FieldPresenceMismatch {
                field,
                with,
                without,
                member,
                span,
            } => (
                format!(
                    "Field '{}' is present in '{}' but missing from '{}'{}",
                    field,
                    with,
                    without,
                    crate::error::in_member(member.as_deref())
                ),
                *span,
                Some(format!(
                    "a record type lists every field its values have, and no other; to \
                     allow a value with or without '{field}', declare it optional \
                     (`{field}?: T`)"
                )),
            ),
            TypeError::ConstraintNotSatisfied { class, ty, span } => (
                format!("Type '{}' is not an instance of {}", ty, class),
                *span,
                None,
            ),
            TypeError::TypeAnnotationParse { message, span } => (
                format!("Failed to parse type annotation: {}", message),
                *span,
                None,
            ),
            TypeError::Rank1Restriction { span } => (
                "Type parameters (`<…>`) on a function type inside another type: inty has no \
                 type for a function generic at each call there"
                    .to_string(),
                *span,
                Some(
                    "a type's `<…>` are its binding's, chosen for each use of the binding, \
                    never at each call of a function inside it (a parameter's, a result's, a \
                    member's: `(u: {id: <T>(T) => T}) => …`). Put them on the binding's own type \
                    and call it by name (`/** function id<T>(x: T) => T */`), or give the \
                    function the one type its uses share. If that one type may differ between uses \
                    of a record (a handle whose `then` is called once), name the record: \
                    `/** type Handle = {then: <R>(…) => Promise<R>} */`, whose `<R>` is one type \
                    for each use of `Handle`, still not one for each call. A \
                    function generic at each call inside a type is a known gap: see \
                    \"Functions generic at each call, inside a type\" in docs/type-system.md"
                        .to_string(),
                ),
            ),
            TypeError::OptionalParameterFollowedByRequired {
                optional_idx,
                required_idx,
                span,
            } => (
                format!(
                    "Required parameter at position {} cannot follow optional parameter at \
                     position {}",
                    required_idx, optional_idx
                ),
                *span,
                Some(
                    "JavaScript calls are positional; an omitted middle argument is \
                     indistinguishable from a missing tail. Reorder the parameter list so \
                     every optional parameter sits after every required one, or mark the \
                     trailing parameter optional too."
                        .to_string(),
                ),
            ),
            TypeError::EscapedSkolem { span } => (
                "Escaped skolem variable: type is not polymorphic enough".to_string(),
                *span,
                None,
            ),
            TypeError::AmbiguousType { span } => (
                "Ambiguous type: multiple valid instantiations".to_string(),
                *span,
                None,
            ),
            TypeError::AssignmentToConstant { name, span } => (
                format!("Cannot assign to constant '{}'", name),
                *span,
                Some("This binding is immutable and cannot be reassigned".to_string()),
            ),
            TypeError::AssignmentToPolymorphicProperty {
                object,
                property,
                span,
            } => (
                format!(
                    "Cannot assign to polymorphic property '{}' of immutable binding '{}'",
                    property, object
                ),
                *span,
                Some(
                    "Assigning to a polymorphic property would violate type safety. \
                    The property type uses type parameters that could be instantiated differently."
                        .to_string(),
                ),
            ),
            TypeError::Module { message, span } => (message.clone(), *span, None),
            TypeError::InvalidSyntax { message, span } => (message.clone(), *span, None),
            TypeError::BranchMismatch { left, right, span } => (
                format!("Branches have different types: '{}' and '{}'", left, right),
                *span,
                Some(format!(
                    "inty doesn't infer a union from branches; annotate the result \
                     (e.g. `/** const v: {} | {} */`) if one is meant",
                    left, right
                )),
            ),
            // Unwrapped by `write_error_in`; nested ones render as their
            // innermost error.
            TypeError::RequiredBy { inner, origin } => (inner.to_string(), *origin, None),
            TypeError::ArrayElementMismatch { left, right, span } => (
                format!(
                    "Array elements have different types: '{}' and '{}'",
                    left, right
                ),
                *span,
                Some(format!(
                    "an array holds one element type. For a fixed group of values \
                     annotate a tuple, e.g. `/** const p: [{l}, {r}] */` (or \
                     `[{l}, {r}][]` for a list of them), or use a record \
                     `{{ a: {l}, b: {r} }}`; for either type in any position, \
                     annotate the element union `({l} | {r})[]`",
                    l = left,
                    r = right
                )),
            ),
            TypeError::TypeMismatch {
                expected,
                found,
                span,
            } => (
                format!("Type mismatch: expected '{}', found '{}'", expected, found),
                *span,
                None,
            ),
            e @ TypeError::ThisMismatch { member, span, .. } => (
                e.to_string(),
                *span,
                Some(match member {
                    Some(m) => format!(
                        "the error is somewhere in the two types compared here; `{m}` is \
                         the member whose function types disagree: one is used or declared \
                         as a plain function, the other reads `this` as a method"
                    ),
                    None => "one function is used or declared as a plain function, the \
                             other reads `this` as a method"
                        .to_string(),
                }),
            ),
            e @ TypeError::DetachedThis { span, .. } => (
                e.to_string(),
                *span,
                Some(
                    "call it on its object (`o.m()`), or give it no `this`: an arrow \
                     function, or a function that doesn't mention `this`, can be called \
                     either way"
                        .to_string(),
                ),
            ),
            TypeError::UnknownTypeRef { name, span } => (
                format!("Unknown type '{}' in annotation", name),
                *span,
                Some(format!(
                    "'{}' isn't a primitive, an alias, a declared type variable, \
                     or a class in scope — did you mean to import it?",
                    name
                )),
            ),
        },
    };

    let loc = files.loc(span);
    let mut report = Report::build(ReportKind::Error, loc.clone())
        .with_config(config)
        .with_message(&message)
        .with_label(
            Label::new(loc)
                .with_message(&message)
                .with_color(Color::Red),
        );

    if let Some(note_text) = note {
        report.add_help(note_text);
    }
    if let Some((span, what)) = &related {
        report = report.with_label(
            Label::new(files.loc(*span))
                .with_message(what)
                .with_color(Color::Cyan),
        );
    }
    // Where each side of a `this` mismatch got its `this`.
    if let Some(TypeError::ThisMismatch {
        without_origins,
        with_origins,
        ..
    }) = error.as_type()
    {
        let mut colors = ColorGenerator::new();
        let (expected_color, found_color) = (colors.next(), colors.next());
        let sides = [
            (without_origins, "expected", false, expected_color),
            (with_origins, "found", true, found_color),
        ];
        for (origins, side, reads, side_color) in sides {
            for origin in origins.iter() {
                report = report.with_label(
                    Label::new(files.loc(origin.span()))
                        .with_message(origin.this_label(&tint(side, side_color), reads))
                        .with_color(side_color),
                );
            }
        }
    }

    report.finish().write(files.cache(), &mut writer)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::TypeError;
    use crate::span::Span;

    #[test]
    fn byte_to_char_offset_handles_multi_byte_chars() {
        // Em dash (—) is 3 bytes, 1 char.
        let s = "a—b";
        assert_eq!(byte_to_char_offset(s, 0), 0); // before 'a'
        assert_eq!(byte_to_char_offset(s, 1), 1); // after 'a', before '—'
        assert_eq!(byte_to_char_offset(s, 4), 2); // after '—', before 'b'
        assert_eq!(byte_to_char_offset(s, 5), 3); // after 'b'
    }

    #[test]
    fn byte_to_char_offset_rounds_down_inside_multi_byte() {
        // If a byte offset lands inside a multi-byte sequence we must round
        // down rather than panic. (`source[..offset]` would otherwise panic.)
        let s = "a—b"; // 'a' + em-dash (3 bytes) + 'b'
        assert_eq!(byte_to_char_offset(s, 2), 1); // inside em-dash
        assert_eq!(byte_to_char_offset(s, 3), 1);
    }

    fn render_error(source: &str, error: &IntyError) -> String {
        let mut buf = Vec::new();
        // color=false keeps tests asserting on plain text without having
        // to strip ANSI escapes after the fact.
        write_error(&mut buf, "test.js", source, error, false).unwrap();
        String::from_utf8(buf).unwrap()
    }

    /// Column (in chars) of the first non-space, non-gutter marker on the
    /// line after the source line. Ariadne uses `─` for wide spans and
    /// `┬` for single-char spans, so accept either.
    fn underline_marker_col(underline_content: &str) -> usize {
        underline_content
            .chars()
            .position(|c| c == '─' || c == '┬')
            .expect("underline marker (─ or ┬) in underline line")
    }

    /// Column (in chars) of the first occurrence of `needle` in
    /// `src_content`. We count chars, not bytes, because ariadne also
    /// lays out the display in chars.
    fn source_col(src_content: &str, needle: &str) -> usize {
        let byte_idx = src_content
            .find(needle)
            .unwrap_or_else(|| panic!("{:?} present in source line", needle));
        src_content[..byte_idx].chars().count()
    }

    /// Regression test for highlighting offset when multi-byte Unicode
    /// characters appear earlier in the source.
    ///
    /// Inty stores spans in bytes. Ariadne interprets span offsets as
    /// character indices. Before the fix, the em-dash below would shift the
    /// underline 2 columns to the right of `x`, because the span's byte
    /// start landed past the dash but ariadne counted it as characters.
    #[test]
    fn unification_underline_aligned_after_multi_byte_char() {
        // Prefix contains an em-dash (3 bytes, 1 char). The error span is
        // for the literal `x` on the second line.
        let source = "// —\nvar x = 1;\n";
        // Byte offset of `x`:
        //   "// " = 3 bytes, "—" = 3 bytes, "\n" = 1 byte, "var " = 4 bytes
        //   -> 3 + 3 + 1 + 4 = 11
        let x_start = source.find("x").unwrap();
        assert_eq!(x_start, 11, "fixture math");
        let span = Span::new(x_start, x_start + 1);

        let error = IntyError::from(TypeError::UnificationError {
            expected: "String".into(),
            found: "Number".into(),
            member: None,
            whole: None,
            span,
            context: None,
            expected_origin: None,
            found_origin: None,
        });

        let rendered = render_error(source, &error);

        // Find the source-display line that contains `var x = 1;` and the
        // underline line that follows it.
        let lines: Vec<&str> = rendered.lines().collect();
        let src_idx = lines
            .iter()
            .position(|l| l.contains("var x = 1;"))
            .expect("source line in rendered output");
        let underline = lines
            .get(src_idx + 1)
            .expect("underline line in rendered output");

        // Split on `│` so we only compare the content side of the gutter.
        let src_content = lines[src_idx].split('│').nth(1).unwrap();
        let under_content = underline.split('│').nth(1).unwrap();

        let x_col = source_col(src_content, "x");
        let under_col = underline_marker_col(under_content);

        assert_eq!(
            x_col, under_col,
            "underline offset does not match `x` column\n\
             rendered:\n{}",
            rendered
        );
    }

    /// Non-unification errors take a different code path — make sure they
    /// also honour multi-byte offsets.
    #[test]
    fn undefined_variable_underline_aligned_after_multi_byte_char() {
        let source = "// ✓ ×\nfoo;\n";
        let foo_start = source.find("foo").unwrap();
        let span = Span::new(foo_start, foo_start + 3);

        let error = IntyError::from(TypeError::UndefinedVariable {
            name: "foo".to_string(),
            span,
        });

        let rendered = render_error(source, &error);
        let lines: Vec<&str> = rendered.lines().collect();
        let src_idx = lines
            .iter()
            .position(|l| l.contains("foo;"))
            .expect("source line in rendered output");
        let src_content = lines[src_idx].split('│').nth(1).unwrap();
        let under_content = lines[src_idx + 1].split('│').nth(1).unwrap();

        let foo_col = source_col(src_content, "foo");
        let under_col = underline_marker_col(under_content);

        assert_eq!(
            foo_col, under_col,
            "underline offset does not match `foo` column\n\
             rendered:\n{}",
            rendered
        );
    }

    /// Baseline: ASCII-only sources must still underline the right span.
    #[test]
    fn underline_aligned_ascii_only() {
        let source = "var x = 1;\n";
        let x_start = source.find("x").unwrap();
        let span = Span::new(x_start, x_start + 1);

        let error = IntyError::from(TypeError::UndefinedVariable {
            name: "x".to_string(),
            span,
        });

        let rendered = render_error(source, &error);
        let lines: Vec<&str> = rendered.lines().collect();
        let src_idx = lines
            .iter()
            .position(|l| l.contains("var x = 1;"))
            .expect("source line");
        let src_content = lines[src_idx].split('│').nth(1).unwrap();
        let under_content = lines[src_idx + 1].split('│').nth(1).unwrap();

        let x_col = source_col(src_content, "x");
        let under_col = underline_marker_col(under_content);
        assert_eq!(x_col, under_col);
    }
}
