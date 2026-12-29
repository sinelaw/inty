//! Type system module for inty.
//!
//! This module provides the core type definitions, substitution implementation,
//! and pretty-printing for the HMF-based type inference system.

mod pretty;
pub mod subst;
mod tidy;
mod ty;
mod type_ast;

pub use pretty::{displayed_vars_of_scheme, PrettyContext};
pub use subst::{Subst, Substitutable};
pub use tidy::TidyEnv;
pub use ty::{
    is_safe_int, ClassName, FieldEntry, FuncParam, HeldLiteral, LitValue, LiteralFn, ModuleType,
    NarrowingTest, Nothing, PVarId, PVarName, Presence, PropName, Props, QualType, RowTail,
    RowType, TVarId, TVarName, TestedFor, Type, TypeDef, TypeId, TypePred, TypeScheme,
    TypedArrayKind,
};
pub use type_ast::TypeAst;

/// Reserved property name for the call signature of a callable row.
///
/// A row carrying this field acts as a function value: calling such a
/// row peels the field's `Type::Func` and uses it as the callable. The
/// key starts with a NUL byte so it cannot be produced by inty's
/// parser from JS source — `PropKey::Ident` and `PropKey::String`
/// don't tokenise control characters as part of identifiers, and the
/// type-annotation parser only emits this key via the dedicated
/// keyless-call-signature arm. That makes the field reachable
/// internally (via member-access and unification rules that look it
/// up by exact name) but unreachable from user code.
///
/// See `examples/fizzy/design.md` § "Callable rows" for the design
/// rationale.
pub const CALLABLE_KEY: &str = "\x01call\x01";

/// True when the given property name is the reserved callable-row
/// sentinel. Hidden by the pretty printer and never produced from
/// user-written JS.
pub fn is_callable_key(name: &PropName) -> bool {
    name.0 == CALLABLE_KEY
}

/// The field of a record that says what `for … of`, a spread and
/// `Array.from` get from it: its element type. Written
/// `[Symbol.iterator]: T` in an annotation (`type NodeList = {length:
/// Number, [Symbol.iterator]: Element}`), and printed so; JavaScript
/// source can't name it.
pub const ITER_KEY: &str = "\x03iter\x03";

/// The function an `async` body's `return e` is lowered to call
/// (`return ASYNC_RETURN(e)`): the returned promise holds what awaiting
/// `e` gives (`Await`). JavaScript source can't name it.
pub const ASYNC_RETURN: &str = "\x04async_return\x04";

/// `super(args)` in the constructor of a class that extends an external
/// base, as the parser reads it before lowering it (see
/// [`EXTEND_BASE`]); it survives only where it isn't the constructor's
/// leading statement, which is an error.
pub const SUPER_CALL: &str = "\x04super\x04";

/// A class with a body that extends an external base, `class C extends B
/// { … }`, as the parser lowers it: the factory's constructor starts with
/// `const $super = new B(args)` (its `super(args)`, checked against `B`'s
/// constructor as any `new` is), and the instance it returns is
/// `{...EXTEND_BASE(B, $super), fields…, methods…}`: every member of the
/// base's instance, its prototype's included, with the class's own beside
/// them (a member it redeclares keeps the base's type). `B` must be
/// declared without a body (a library's class or constructor), so no
/// method inty checks runs with another class's instance as `this`.
/// JavaScript source can't name it.
pub const EXTEND_BASE: &str = "\x04extend_base\x04";

/// The local holding the base's instance (see [`EXTEND_BASE`]).
pub const SUPER_LOCAL: &str = "$\x04super_instance\x04";

/// `import("x")`, as the parser lowers it: `DYNAMIC_IMPORT(ns)`, where
/// `ns` is a namespace import of `"x"` (`import * as ns from "x"`) the
/// parser adds to the top of the module, named by
/// [`dynamic_import_local`]. Typed as a `Promise` of `ns`'s type, the
/// module's namespace record, resolved as the static import of `"x"` is.
/// JavaScript source can't name either.
pub const DYNAMIC_IMPORT: &str = "\x04dynamic_import\x04";

/// The name of the namespace import `import("x")` reads (see
/// [`DYNAMIC_IMPORT`]).
pub fn dynamic_import_local(source: &str) -> String {
    format!("\x04import\x04{source}")
}

/// The module specifier of the namespace import a `import("x")` adds;
/// `None` for any other name.
pub fn dynamic_import_source(local: &str) -> Option<&str> {
    local.strip_prefix("\x04import\x04")
}

/// A rest parameter, as the parser lowers it: `function f(a, ...xs)` is
/// `function f(a, x0?, …, x7?)` ([`REST_PARAMS`] optional parameters,
/// named by [`rest_param_name`]) whose body starts `var xs =
/// REST_ARGS(x0, …, x7);`, an array of the arguments passed (see
/// `infer_rest_args`). So a call passes up to `REST_PARAMS` more
/// arguments, each of one type. JavaScript source can't name it.
pub const REST_ARGS: &str = "\x04rest_args\x04";

/// How many arguments a rest parameter takes (see [`REST_ARGS`]).
pub const REST_PARAMS: usize = 8;

/// The name of the `i`th parameter a rest parameter `name` lowers to.
pub fn rest_param_name(name: &str, i: usize) -> String {
    format!("\x04rest{i}\x04{name}")
}

/// For a parameter a rest parameter lowers to, its position among them
/// and the rest parameter's name; `None` for any other parameter.
pub fn rest_param_of(param: &str) -> Option<(usize, &str)> {
    let rest = param.strip_prefix("\x04rest")?;
    let (i, name) = rest.split_once('\x04')?;
    Some((i.parse().ok()?, name))
}

/// A generator function's body, as the parser lowers it: `function* g()
/// { … }` is `function g() { return GENERATOR(() => { … }); }`, typed as
/// an `Iterator<T>` of what its `yield`s give, or, where it returns a
/// value, a `Generator<T, R>` (see `infer_generator_marker`).
pub const GENERATOR: &str = "\x04generator\x04";

/// `yield e` (or `yield`) in a generator's body: `YIELD(e)` (`YIELD()`).
pub const YIELD: &str = "\x04yield\x04";

/// `yield* it` in a generator's body: `YIELD_STAR(it)`, each of `it`'s
/// elements yielded. Its value is what a `Generator` returned.
pub const YIELD_STAR: &str = "\x04yield_star\x04";

/// A class's static members, in the factory it is lowered to: its first
/// statement is `STATICS({m(…) { … }, …})`, checked there and added to the
/// class's own type (a constructor with statics, as `String` is). It is
/// for checking only: a back end doesn't run it.
pub const STATICS: &str = "\x04statics\x04";

/// What the name starts with of the local holding a class's instance once its constructor has set every
/// field, for the statements that then use it as `this`. (A name JavaScript
/// takes, as `$field$0` is: `inty bundle` emits it.)
pub const INSTANCE_LOCAL: &str = "$instance$";

/// Prefix of the locals holding the fields that a constructor's arrow
/// functions read before the instance is complete: `xs.map(i => i + this.n)`
/// is `const SHARED_FIELDn = {n: $field$0};` and `xs.map(i => i +
/// SHARED_FIELDn.n)`, and the instance's `n` is `SHARED_FIELDn.n`. A property, not a
/// `const`, since the field may be stored to before the function runs: it
/// has one type, the field's (a `const`'s would be generalised), and a
/// test of it says nothing for later. For checking only: the function
/// would read the value of this object, not the instance's, so `inty
/// bundle` and `inty-go` refuse it (see [`crate::ast::visit::shares_field`]).
pub const SHARED_FIELD: &str = "$\x04shared_field\x04";

/// Prefix for private-field sentinel keys produced by the class-body
/// lowering of `#name`. Starts with `\x02` so JS source can't tokenise
/// it; the parser emits these names from `Token::PrivateIdent` only.
/// See `examples/fizzy/design.md` § "Private fields".
pub const PRIVATE_KEY_PREFIX: &str = "\x02priv:";

/// True when the given property name is a private-field sentinel.
/// Pretty-printed as `#name` instead of the raw byte form.
pub fn is_private_key(name: &PropName) -> bool {
    name.0.starts_with(PRIVATE_KEY_PREFIX) && name.0.ends_with('\x02')
}

/// Strip the sentinel framing from a private-field key, returning
/// just the original `name` part. Used by the pretty printer to render
/// `#name`.
pub fn private_key_display(name: &PropName) -> Option<&str> {
    let s = name.0.as_str();
    let stripped = s.strip_prefix(PRIVATE_KEY_PREFIX)?;
    stripped.strip_suffix('\x02')
}
