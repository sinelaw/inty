//! Type inference module for inty.
//!
//! This module provides the core type inference implementation:
//! - `state`: Inference state with fresh variable generation and substitution
//! - `env`: Type environment for variable bindings
//! - `unify`: Unification algorithm with occurs check
//! - `features`: Per-feature inference rules (scalars, arrays, rows, …)
//! - `type_parser`: Parser for TypeScript-style type annotations
//! - `decorate`: AST decoration with inferred types

mod decorate;
mod env;
mod features;
mod generic;
pub(crate) use features::functions::extract_callable;
pub(crate) use features::operators::Thenable;
mod levels;
mod lower;
mod narrow;
mod state;
pub(crate) mod type_parser;
pub use type_parser::parse_type_syntax;
mod unify;
mod var_table;
mod zonk;

#[cfg(test)]
mod tests;

pub use decorate::{decorate_with_classes, decorate_with_types};
pub use env::{EnvFree, TypeEnv};
pub(crate) use narrow::narrow_type;
pub use narrow::{apply_narrowing, Narrowing, Path};
pub(crate) use state::{ambiguous_type, with_callable_result, AliasDef, OptionalSlot};
pub use state::{DeclTiming, InferConfig, InferState, InferWarning, PendingConstraint, TypeClass};
pub use type_parser::{
    parse_type_annotation, parse_type_annotation_with_aliases, parse_type_annotation_with_pvars,
};
pub use unify::UnifyResult;

use crate::ast::{ExportDecl, Expr, Program, Stmt, TypeAnnotation, VarDeclarator, VarKind};
use crate::error::{IntyError, TypeError};
use crate::types::{Type, TypeScheme};

/// Result type for inference operations.
pub type InferResult<T> = Result<T, IntyError>;

/// True when a statement is either a plain `function f() {}` declaration or
/// an `export function f() {}` — both participate in the same hoisting
/// group so peer forward references and mutual recursion work uniformly.
/// (Function-valued `const`s can join the hoisting groups too; see
/// `features::functions::hoistable_const_functions`.)
pub(crate) fn is_function_like_decl(stmt: &Stmt) -> bool {
    matches!(
        stmt,
        Stmt::FunctionDecl { .. }
            | Stmt::Export {
                declaration: ExportDecl::Function { .. },
                ..
            }
    )
}

/// The identifiers in the type annotations a declaration statement
/// carries itself (a function's, or each declarator's): the names its
/// type may refer to.
fn annotation_words(stmt: &Stmt) -> Vec<String> {
    let annotations: Vec<&TypeAnnotation> = match stmt {
        Stmt::FunctionDecl {
            type_annotation, ..
        }
        | Stmt::Export {
            declaration: ExportDecl::Function {
                type_annotation, ..
            },
            ..
        } => type_annotation.iter().collect(),
        Stmt::Var { declarations, .. }
        | Stmt::Export {
            declaration: ExportDecl::Var { declarations, .. },
            ..
        } => declarations
            .iter()
            .filter_map(|d| d.type_annotation.as_ref())
            .collect(),
        _ => Vec::new(),
    };
    annotations
        .iter()
        .flat_map(|a| {
            a.content
                .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$'))
                .filter(|w| !w.is_empty())
                .map(str::to_string)
                .collect::<Vec<_>>()
        })
        .collect()
}

/// Source-order recovery after a `Stmt` fails inference. Binds every
/// name the statement *would have* introduced (`var x`, `const y`,
/// `function f`, the equivalent `export` wrappers) to `Type::Error`
/// in `env`. Statements that don't introduce names (Expr, If, While,
/// Throw, ...) leave the env unchanged. `Type::Error` unifies trivially
/// with anything that doesn't bind free vars and propagates through
/// member access / calls / type-class constraints, so later
/// references don't trigger cascading "undefined variable" or
/// unification errors — they're absorbed by the sentinel and the
/// original error stays the only diagnostic for this site.
fn bind_failed_stmt_names_to_error(state: &InferState, env: &TypeEnv, stmt: &Stmt) -> TypeEnv {
    let mut out = env.clone();
    let error_binding = || env::Binding::mutable(TypeScheme::mono(Type::Error));
    let declarators = match stmt {
        Stmt::Var { declarations, .. } => Some(declarations.as_slice()),
        Stmt::Export {
            declaration: ExportDecl::Var { declarations, .. },
            ..
        } => Some(declarations.as_slice()),
        _ => None,
    };
    if let Some(decls) = declarators {
        for decl in decls {
            if decl.name.starts_with("$destr$") {
                continue;
            }
            out = out.extend_key(
                state.key_of(decl.span, &decl.name),
                &decl.name,
                error_binding(),
            );
        }
        return out;
    }
    let fn_name = match stmt {
        Stmt::FunctionDecl { name, span, .. } => Some((name, span)),
        Stmt::Export {
            declaration: ExportDecl::Function { name, span, .. },
            ..
        } => Some((name, span)),
        _ => None,
    };
    if let Some((name, span)) = fn_name {
        out = out.extend_key(state.key_of(*span, name), name, error_binding());
    }
    out
}

impl InferState {
    /// Infer the type of a program.
    pub fn infer_program(&mut self, env: &TypeEnv, program: &Program) -> InferResult<Type> {
        let (ty, _env) = self.infer_program_with_env(env, program)?;
        Ok(ty)
    }

    /// Infer the type of a program, returning both the type and the final environment.
    ///
    /// Fails exactly when the program collected an error in
    /// [`InferState::errors`], and the error returned is the first of
    /// them, rendered as they are (`render_error`), so a caller that
    /// drains them (to report every one) never needs the returned error
    /// as well. The environment the program left behind despite them is
    /// then [`InferState::take_env_after_errors`].
    pub fn infer_program_with_env(
        &mut self,
        env: &TypeEnv,
        program: &Program,
    ) -> InferResult<(Type, TypeEnv)> {
        let errors_at_entry = self.errors.len();
        self.env_after_errors = None;
        let result = self.infer_program_unrendered(env, program);
        self.settle_unbranded_classes(program);
        let first_collected = |state: &Self| state.errors.get(errors_at_entry).cloned();
        match result {
            Ok(done) if self.errors.len() == errors_at_entry => Ok(done),
            // Collected beside the statement list's own (a type alias
            // that doesn't parse, a read before initialisation).
            Ok((_, env)) => {
                self.env_after_errors = Some(env);
                Err(first_collected(self).expect("an error was collected"))
            }
            Err(e) => {
                if self.errors.len() == errors_at_entry {
                    self.push_error(e.clone());
                }
                // (`push_error` keeps one of equal errors, so `e` may
                // have been collected before this call.)
                Err(first_collected(self).unwrap_or_else(|| self.render_error(e)))
            }
        }
    }

    fn infer_program_unrendered(
        &mut self,
        env: &TypeEnv,
        program: &Program,
    ) -> InferResult<(Type, TypeEnv)> {
        // Clear any stale apply_subst overflow flag from a previous
        // run on a different program. The flag is thread-local so a
        // prior overflow elsewhere would otherwise contaminate this
        // run's diagnostics.
        let _ = crate::types::subst::take_apply_subst_overflow();

        // Record the source language for the few frontend-specific
        // inference rules (unit type, primitive-method surface).
        self.language = program.language;
        // The language's unit / "no value" type — used as the implicit
        // return of a function that falls off the end.
        self.unit_type = if program.language.unit_is_null() {
            Type::Null
        } else {
            Type::Undefined
        };

        // Load any user-defined generic type aliases before
        // checking the program. Aliases are not nominal — referring
        // to `Foo<X>` is exactly equivalent to inlining `Foo`'s body
        // with the type argument substituted.
        self.reserve_class_names(program);
        self.load_type_aliases(&program.type_aliases);
        self.check_alias_refs(env, program);
        // Inject constructors for declared nominal types before checking
        // the body, so `Name(repr)` resolves to a branded value.
        let env = self.nominal_constructor_env(env, &program.type_aliases);
        // Record which factory functions to brand nominally (classes).
        // (This program's only: a function elsewhere that has a class's
        // name is no class.)
        self.class_brand_names = program.class_brands.iter().cloned().collect();
        self.class_decls.extend(program.class_decls.iter().copied());
        // Use before initialisation is invisible to inference, which lets
        // every binding of a scope be referenced from anywhere in it (so
        // hoisted functions can use later declarations): execution order is
        // checked separately, first, so that a read that may be of
        // `undefined` (a `let x;` before it is assigned) is typed so.
        // JavaScript only: Python and Lua scope names differently. (A
        // module imported mid-inference has its own, so the enclosing
        // one's are put back afterwards.)
        let tdz = if program.language == crate::ast::SourceLanguage::JavaScript {
            crate::ast::tdz::analyse(&program.statements)
        } else {
            Default::default()
        };
        let outer_unassigned = std::mem::replace(&mut self.maybe_unassigned, tdz.maybe_unassigned);
        self.unassigned_exports = tdz.unassigned_exports;
        // (A module imported mid-inference resolves its own program, so
        // the enclosing one's resolution is put back afterwards.)
        let outer_resolution = std::mem::replace(
            &mut self.resolution,
            crate::ast::resolve::Resolution::of_program(&program.statements, program.language)
                .with_classes(&program.class_decls),
        );
        // Declaration ids are the program's own: another program's (a
        // module inferred mid-way) must neither see nor clobber them.
        let outer_locals = (
            std::mem::take(&mut self.local_types),
            std::mem::take(&mut self.forward_locals),
            std::mem::take(&mut self.escaped_locals),
            std::mem::take(&mut self.local_decl_spans),
            std::mem::take(&mut self.generator_functions),
            std::mem::take(&mut self.dropped_yields),
        );
        // What the program leaves behind — a module's exports, the
        // top-level symbols — has each binding's own type, not one
        // narrowed by top-level control flow.
        let depth = std::mem::replace(&mut self.stmt_list_depth, 0);
        // The ambient bindings (see `ambient`) under the program's own
        // declaration ids are its own; those it leaves behind become
        // global, by name, as the bindings do.
        let outer_ambient = std::mem::take(&mut self.ambient);
        self.ambient = outer_ambient
            .iter()
            // (Not a name an import binds to something else.)
            .filter(|k| {
                matches!(k, env::Key::Name(name)
                    if env.lookup_binding(name).is_some_and(|b| b.ambient))
            })
            .cloned()
            .collect();
        let result = self.infer_stmt_list(&env, &program.statements);
        // The object literals passed to callees not known at the call, the
        // method calls whose callee's `this` is still unknown, then the
        // detached ones (see `generalize_seeded`).
        // (An imported module's may wait for its importers.)
        if self.module_depth == 0 {
            self.settle_literal_args(None);
        }
        self.settle_receivers(None);
        self.settle_detached(None);
        // Optional parameters calls left open: fine either way, once the
        // whole program is checked. A module's importers can still decide
        // them (read the field off a value it exports), so an imported
        // module keeps them pending, to be checked against what the
        // importers decide; dropped here, an importer's read of a field
        // the module's value doesn't have went unchecked.
        self.settle_optional_params(self.module_depth == 0);
        let mut ambient = outer_ambient;
        if let Ok((_, env)) = &result {
            for (name, key) in env.name_keys() {
                if self.ambient.contains(key) {
                    ambient.insert(env::Key::Name(name.clone()));
                }
            }
        }
        self.ambient = ambient;
        let result = result.map(|(ty, env)| (ty, env.without_narrowings().globalized()));
        self.stmt_list_depth = depth;
        // Every binding read before its declaration must have met it
        // since: one that didn't means a declaration was bound under a
        // key its uses don't resolve to, and its reads were unconstrained.
        for (_, (_, name, span)) in std::mem::take(&mut self.forward_locals) {
            self.push_error(
                TypeError::Module {
                    message: format!(
                        "internal error: `{name}` is used, but its declaration was never checked"
                    ),
                    span,
                }
                .into(),
            );
        }
        self.resolution = outer_resolution;
        (
            self.local_types,
            self.forward_locals,
            self.escaped_locals,
            self.local_decl_spans,
            self.generator_functions,
            self.dropped_yields,
        ) = outer_locals;
        // The reads before initialisation that throw.
        self.maybe_unassigned = outer_unassigned;
        for v in tdz.violations {
            if v.is_warning() {
                self.warn(v.span, v.message());
                continue;
            }
            self.push_error(
                TypeError::Module {
                    message: v.message(),
                    span: v.span,
                }
                .into(),
            );
        }

        // If `Type::apply_subst` hit its recursion-depth cap during
        // this run (see `docs/scaling.md`), surface a clean
        // diagnostic. The walk has already substituted the offending
        // sites with `Type::Error`, so inference completed without a
        // SIGSEGV — but the user needs to know their input pushed
        // past inty's current scaling limit.
        if crate::types::subst::take_apply_subst_overflow() {
            let span = crate::span::Span::new(0, 0);
            self.push_error(
                crate::error::TypeError::Module {
                    message: "type checker hit its recursion-depth cap on \
                        a deeply nested type (see docs/scaling.md). Inference \
                        continued past the limit by substituting `<error>` \
                        for the affected subtree; downstream diagnostics may \
                        be incomplete."
                        .to_string(),
                    span,
                }
                .into(),
            );
        }

        result
    }

    /// Report a name in a Python / Starlark alias body (`type X = …`,
    /// `# type X = …`) that names nothing: not an alias, not in scope (the
    /// prelude, an import), and not bound at the program's top level. Such
    /// a name would otherwise lower to a fresh variable, leaving whatever
    /// it types unchecked. A name the program binds (a class, say) isn't
    /// resolvable while aliases load, so it is left to lower as before.
    fn check_alias_refs(&mut self, env: &TypeEnv, program: &crate::ast::Program) {
        fn top_level<'a>(stmts: &'a [crate::ast::Stmt], out: &mut Vec<&'a str>) {
            use crate::ast::{ImportSpecifier, Stmt};
            for s in stmts {
                match s {
                    Stmt::Var { declarations, .. } => {
                        out.extend(declarations.iter().map(|d| d.name.as_str()))
                    }
                    Stmt::FunctionDecl { name, .. } => out.push(name),
                    Stmt::Import { specifiers, .. } => {
                        out.extend(specifiers.iter().filter_map(|sp| match sp {
                            ImportSpecifier::Named { local, .. }
                            | ImportSpecifier::Namespace { local, .. }
                            | ImportSpecifier::Default { local, .. } => Some(local.as_str()),
                        }))
                    }
                    Stmt::Block { body, .. } => top_level(body, out),
                    _ => {}
                }
            }
        }
        if !program.type_aliases.iter().any(|a| a.body_ast.is_some()) {
            return;
        }
        let mut bound = Vec::new();
        top_level(&program.statements, &mut bound);
        bound.extend(program.class_brands.iter().map(String::as_str));
        for alias in &program.type_aliases {
            let Some(ast) = &alias.body_ast else {
                continue;
            };
            let mut reported: Vec<&str> = Vec::new();
            for name in ast.ref_names() {
                let head = name.split('.').next().unwrap_or(name);
                if self.type_aliases.contains_key(name)
                    || env.lookup(head).is_some()
                    || bound.contains(&head)
                    || reported.contains(&name)
                {
                    continue;
                }
                reported.push(name);
                self.push_error(
                    TypeError::UnknownTypeRef {
                        name: name.to_string(),
                        span: alias.span,
                    }
                    .into(),
                );
            }
        }
    }

    /// Parse each declared type alias's body once, with the alias's
    /// own parameter names bound to fresh skolemised type-var IDs.
    /// Subsequent `Foo<args>` references substitute argument types
    /// for those parameter IDs.
    ///
    /// A structural alias is expanded where it is referenced, so bodies
    /// are parsed in dependency order (an alias may refer to one declared
    /// after it). Aliases that refer to themselves, directly or through
    /// each other, become equi-recursive named types
    /// (`type Tree = { kids: Tree[] }`).
    pub fn load_type_aliases(&mut self, aliases: &[crate::ast::TypeAlias]) {
        use crate::infer::state::AliasDef;
        use crate::types::{TVarName, TypeDef};

        let fresh_ids = |state: &mut Self, n: usize| -> Vec<u32> {
            (0..n)
                .map(|_| {
                    let TVarName::Flex(id) = state.fresh_flex() else {
                        unreachable!("fresh_flex returns Flex");
                    };
                    id
                })
                .collect()
        };

        // Dependency order: alias `i` depends on the structural aliases
        // of this batch its body names. (A nominal alias is referenced by
        // id, so nothing waits for its body.)
        let index: crate::fxhash::HashMap<&str, usize> = aliases
            .iter()
            .enumerate()
            .map(|(i, a)| (a.name.as_str(), i))
            .collect();
        let deps: Vec<Vec<usize>> = aliases
            .iter()
            .map(|a| {
                let names: Vec<&str> = match &a.body_ast {
                    Some(ast) => ast.ref_names(),
                    None => type_body_idents(&a.body).collect(),
                };
                let mut ds: Vec<usize> = names
                    .into_iter()
                    .filter_map(|n| index.get(n).copied())
                    .filter(|&j| !aliases[j].nominal)
                    .collect();
                ds.sort_unstable();
                ds.dedup();
                ds
            })
            .collect();
        let sccs = crate::infer::features::functions::tarjan_scc(&deps);
        let mut recursive = vec![false; aliases.len()];
        // The groups of aliases defined with each other, a nominal alias
        // included (its body is unrolled too, against an open row): for
        // the check that their recursion is non-expansive, below.
        let deps_all: Vec<Vec<usize>> = aliases
            .iter()
            .map(|a| {
                let names: Vec<&str> = match &a.body_ast {
                    Some(ast) => ast.ref_names(),
                    None => type_body_idents(&a.body).collect(),
                };
                let mut ds: Vec<usize> = names
                    .into_iter()
                    .filter_map(|n| index.get(n).copied())
                    .collect();
                ds.sort_unstable();
                ds.dedup();
                ds
            })
            .collect();
        let mut group = vec![0usize; aliases.len()];
        let mut cyclic = vec![false; aliases.len()];
        for (g, scc) in crate::infer::features::functions::tarjan_scc(&deps_all)
            .iter()
            .enumerate()
        {
            for &i in scc {
                group[i] = g;
                cyclic[i] = scc.len() > 1 || deps_all[i].contains(&i);
            }
        }
        for scc in &sccs {
            if scc.len() > 1 || deps[scc[0]].contains(&scc[0]) {
                for &i in scc {
                    recursive[i] = !aliases[i].nominal;
                }
            }
        }
        // Tarjan emits dependencies first; keep source order otherwise.
        let order: Vec<usize> = sccs
            .into_iter()
            .flat_map(|mut scc| {
                scc.sort_unstable();
                scc
            })
            .collect();

        // Pass 1: reserve a slot for every alias so each body can see
        // its peers. Nominal and recursive aliases are referenced by id,
        // so theirs (and their parameter ids) are allocated up front.
        let mut param_ids: Vec<Vec<u32>> = vec![Vec::new(); aliases.len()];
        for (i, alias) in aliases.iter().enumerate() {
            let nominal_id = alias.nominal.then(|| self.fresh_type_id());
            let rec_id = recursive[i].then(|| self.fresh_type_id());
            let params = if alias.nominal || recursive[i] {
                fresh_ids(self, alias.params.len())
            } else {
                Vec::new()
            };
            param_ids[i] = params.clone();
            self.type_aliases.insert(
                alias.name.clone(),
                AliasDef {
                    params,
                    body: Type::Undefined,
                    nominal_id,
                    rec_id,
                    open_arity: false,
                    class: false,
                    param_places: Vec::new(),
                    ambiguous: None,
                },
            );
        }

        // Pass 2: parse each body with the alias env visible, in
        // dependency order.
        for &i in &order {
            let alias = &aliases[i];
            let ids: Vec<u32> = if alias.nominal || recursive[i] {
                param_ids[i].clone()
            } else {
                fresh_ids(self, alias.params.len())
            };

            // Resolve the body. Frontends that lower annotations through
            // the shared `TypeAst` IR (Python) supply `body_ast`; the
            // JavaScript path supplies a `body` string parsed by the
            // `type_parser`.
            let mut body_ty = if let Some(ast) = &alias.body_ast {
                self.lower_type_ast(ast)
            } else {
                let mut parser = crate::infer::type_parser::TypeParser::with_aliases(
                    &alias.body,
                    alias.span,
                    self.next_var_id(),
                    &self.type_aliases,
                )
                .at_source_offset(alias.content_start);
                // Its presence variables (`b?: T`) are numbered from the
                // state's, as an annotation's are: numbered from zero,
                // each alias's optional parameters were the same
                // variables as other aliases' and as those inference
                // makes, so one decided elsewhere (a `Worker`'s
                // `postMessage(x)` with no transfer list) decided another
                // (a `WorkerScope`'s, which then took no transfer list).
                parser.seed_pvar_id(self.next_pvar_id());
                for (name, id) in alias.params.iter().zip(ids.iter()) {
                    parser.preset_var(name.clone(), *id);
                }
                let parsed = parser.parse();
                let next = parser.next_var_id();
                let next_pvar = parser.next_pvar_id_value();
                self.bump_var_id_to(next);
                self.bump_pvar_id_to(next_pvar);
                match parsed {
                    Ok(ty) => ty,
                    // As a statement that fails binds its names to
                    // `Type::Error`: what uses the alias goes on, quietly.
                    Err(e) => {
                        self.push_error(e.into());
                        Type::Error
                    }
                }
            };

            let (nominal_id, rec_id) = self
                .type_aliases
                .get(&alias.name)
                .map(|d| (d.nominal_id, d.rec_id))
                .unwrap_or_default();
            let tvar_params: Vec<TVarName> = ids.iter().map(|i| TVarName::Flex(*i)).collect();

            // For a nominal alias, register the brand's representation
            // in the named-type registry so `unify`/member-access can
            // see through it.
            if let Some(id) = nominal_id {
                self.register_named_type(TypeDef::nominal(
                    id,
                    alias.name.clone(),
                    tvar_params.clone(),
                    body_ty.clone(),
                ));
            }
            if let Some(id) = rec_id {
                if matches!(body_ty, Type::Named(target, _) if target == id) {
                    self.push_error(
                        TypeError::InvalidSyntax {
                            message: format!(
                                "type alias '{}' is defined as itself; a recursive alias \
                                 must refer to itself inside a record, array, union or function",
                                alias.name
                            ),
                            span: alias.span,
                        }
                        .into(),
                    );
                    body_ty = Type::Error;
                }
                let mut def = TypeDef::recursive(id, tvar_params, body_ty.clone());
                def.name = Some(alias.name.clone());
                self.register_named_type(def);
            }

            self.type_aliases.insert(
                alias.name.clone(),
                AliasDef {
                    params: ids,
                    body: body_ty,
                    nominal_id,
                    rec_id,
                    open_arity: false,
                    class: false,
                    param_places: Vec::new(),
                    ambiguous: None,
                },
            );
        }

        // A recursive alias may pass each alias of its group (itself
        // included) one of its own parameters, or a type that mentions
        // none, as an argument: then its unrollings meet finitely many
        // instances (Kennedy and Pierce's non-expansive definitions), so
        // comparing two recursive types, which assumes a pair met again
        // matches, ends. `type Nest<A> = {next: Nest<{w: A}>}` meets
        // `Nest<A>`, `Nest<{w: A}>`, `Nest<{w: {w: A}}>`, … without end:
        // reported, and made an error type, which nothing unrolls.
        let ids_of = |state: &Self, a: &crate::ast::TypeAlias| {
            state
                .type_aliases
                .get(&a.name)
                .map(|d| [d.rec_id, d.nominal_id])
                .unwrap_or_default()
        };
        let in_group: crate::fxhash::HashMap<crate::types::TypeId, usize> = aliases
            .iter()
            .enumerate()
            .flat_map(|(i, a)| ids_of(self, a).into_iter().flatten().map(move |id| (id, i)))
            .map(|(id, i)| (id, group[i]))
            .collect();
        for (i, alias) in aliases.iter().enumerate() {
            if !cyclic[i] {
                continue;
            }
            let Some(def) = self.type_aliases.get(&alias.name) else {
                continue;
            };
            let mut expansive: Option<(String, usize)> = None;
            def.body.for_each_named(&mut |id, args| {
                if expansive.is_some() || in_group.get(&id) != Some(&group[i]) {
                    return;
                }
                for a in args {
                    if matches!(a, Type::Var(TVarName::Flex(p)) if def.params.contains(p)) {
                        continue;
                    }
                    let free = a.free_vars();
                    if let Some(k) = def
                        .params
                        .iter()
                        .position(|p| free.contains(&TVarName::Flex(*p)))
                    {
                        let used = aliases
                            .iter()
                            .find(|b| ids_of(self, b).contains(&Some(id)))
                            .map(|b| b.name.clone())
                            .unwrap_or_default();
                        expansive = Some((used, k));
                        return;
                    }
                }
            });
            if let Some((used, k)) = expansive {
                let param = alias.params.get(k).cloned().unwrap_or_default();
                self.push_error(
                    TypeError::InvalidSyntax {
                        message: format!(
                            "type alias '{}' passes `{used}` an argument built from its \
                             parameter `{param}` (not `{param}` itself): each unrolling \
                             would be a new, larger type, without end, so the alias can't \
                             be used. Pass the parameter itself, or a type that doesn't \
                             mention it",
                            alias.name
                        ),
                        span: alias.span,
                    }
                    .into(),
                );
                let ids = ids_of(self, alias);
                if let Some(def) = self.type_aliases.get_mut(&alias.name) {
                    def.body = Type::Error;
                }
                for id in ids.into_iter().flatten() {
                    self.named_changed(id);
                    if let Some(named) = self.named_types.get_mut(&id) {
                        named.body = Type::Error;
                    }
                }
            }
        }
    }

    /// A class whose name was reserved (see [`Self::reserve_class_names`])
    /// but which was never branded failed to check (an error in its
    /// constructor or a method was reported). Its name is then `Error` in
    /// what refers to it (an annotation of another module, read after
    /// this one): an unknown type, which absorbs what is asked of it,
    /// rather than a type with no definition, which fits nothing and made
    /// every use of it an error of its own. (Only this program's classes:
    /// an importer's are reserved while the modules it imports are
    /// checked.)
    fn settle_unbranded_classes(&mut self, program: &Program) {
        let unbranded: Vec<crate::types::TypeId> = program
            .class_brands
            .iter()
            .filter_map(|name| self.reserved_class_ids.remove(name))
            .collect();
        for id in unbranded {
            if !self.named_types.contains_key(&id) {
                self.register_named_type(crate::types::TypeDef::recursive(
                    id,
                    Vec::new(),
                    Type::Error,
                ));
            }
        }
    }

    /// Reserve a nominal type for each class a JavaScript program
    /// declares, so type aliases parsed before the class is inferred
    /// can name it (`class InsertIx {}` then `type C = { m: InsertIx }`).
    /// The class's factory takes the reserved id when it is branded.
    fn reserve_class_names(&mut self, program: &Program) {
        if program.language != crate::ast::SourceLanguage::JavaScript {
            return;
        }
        // Each top-level class's instance literal, by its span (the
        // class's, which its factory and the literal it returns share).
        for stmt in &program.statements {
            let (name, span) = match stmt {
                Stmt::FunctionDecl { name, span, .. } => (name, span),
                Stmt::Export {
                    declaration: ExportDecl::Function { name, span, .. },
                    ..
                } => (name, span),
                _ => continue,
            };
            if program.class_brands.contains(name) && program.class_decls.contains(span) {
                self.class_instances
                    .insert((span.start, span.end), name.clone());
            }
        }
        let top_level = crate::modules::top_level_classes(program);
        for name in &program.class_brands {
            // A class at the top level is its name's type here, whatever
            // else has the name (a library's type, another module's
            // class); one in a function isn't.
            if program.type_aliases.iter().any(|a| &a.name == name)
                || !top_level.contains(&name) && self.type_aliases.contains_key(name)
            {
                continue;
            }
            let id = self.fresh_type_id();
            self.reserved_class_ids.insert(name.clone(), id);
            self.type_aliases.insert(
                name.clone(),
                crate::infer::state::AliasDef {
                    params: Vec::new(),
                    body: Type::Undefined,
                    nominal_id: Some(id),
                    rec_id: None,
                    open_arity: true,
                    class: true,
                    param_places: Vec::new(),
                    ambiguous: None,
                },
            );
        }
    }

    /// Extend `base` with a value-level constructor for each declared
    /// nominal alias. `nominal type Name<P> = Repr` injects
    /// `Name: <P>(Repr) => Name`, the only way to *introduce* a branded
    /// value (mirroring how calling a Python class is the only way to
    /// mint an instance). Reads see through the brand; identity does not.
    fn nominal_constructor_env(
        &self,
        base: &TypeEnv,
        aliases: &[crate::ast::TypeAlias],
    ) -> TypeEnv {
        use crate::types::{TVarName, TypeScheme};
        let mut env = base.clone();
        for alias in aliases {
            if !alias.nominal {
                continue;
            }
            let Some(def) = self.type_aliases.get(&alias.name) else {
                continue;
            };
            let Some(id) = def.nominal_id else { continue };
            let args: Vec<Type> = def.params.iter().map(|i| Type::flex(*i)).collect();
            let named = Type::Named(id, args);
            let ctor = Type::simple_func(vec![def.body.clone()], named);
            let vars: Vec<TVarName> = def.params.iter().map(|i| TVarName::Flex(*i)).collect();
            let pvars: Vec<_> = ctor.free_pvars().into_iter().collect();
            let scheme = TypeScheme::poly_with_presence(vars, pvars, ctor);
            env = env.extend(alias.name.clone(), scheme);
        }
        env
    }

    /// Infer a list of statements with ECMAScript-strict-mode function
    /// declaration hoisting (ES § 9.2.10).
    ///
    /// Every `function` declaration in this scope is collected before
    /// any body is inferred, regardless of source position. The
    /// dependency graph between those decls (built from a free-
    /// identifier analysis of each body, see
    /// `parser::free_idents`) is decomposed into strongly-connected
    /// components by Tarjan's algorithm. Each SCC is processed as
    /// one mutually-recursive group via `infer_function_group`,
    /// in topological order so a caller SCC always sees its callees'
    /// generalised schemes. Non-function statements then flow in
    /// source order against the fully-populated function env —
    /// which matches what runtime semantics do, since by the time
    /// any non-function statement executes, every `function` decl
    /// in the scope is already visible.
    ///
    /// Forward references and mutual recursion between any pair of
    /// function decls in the same scope type-check, regardless of
    /// intervening non-function statements (the htmx / jQuery /
    /// lodash IIFE library pattern). See `docs/scc-inference.md`
    /// for the full design and the ECMAScript citations.
    pub(crate) fn infer_stmt_list(
        &mut self,
        env: &TypeEnv,
        stmts: &[Stmt],
    ) -> InferResult<(Type, TypeEnv)> {
        self.stmt_list_depth += 1;
        let result = self.infer_stmt_list_inner(env, stmts);
        self.stmt_list_depth -= 1;
        result
    }

    /// The type a hoisted `var` / `let` / `const` placeholder takes from
    /// the declaration's own inline annotation (`/** let x: T */`), when
    /// the annotation is monomorphic: the declaration then binds that same
    /// type (checking its initialiser, if any, against it), so the
    /// placeholder and the binding relate as two copies of one type.
    /// `None` otherwise (the placeholder stays a fresh variable).
    fn hoisted_annotation_type(&mut self, decl: &VarDeclarator) -> Option<Type> {
        let annotation = decl.type_annotation.as_ref()?;
        if annotation.kind != crate::ast::AnnotationKind::Inline {
            return None;
        }
        let span = crate::span::Span::new(annotation.span.start, annotation.span.end);
        let (ty, var_map, next_pvar, preds) =
            crate::infer::type_parser::parse_type_annotation_with_preds(
                &annotation.content,
                span,
                annotation.content_start,
                self.next_var_id(),
                self.next_pvar_id(),
                &self.type_aliases,
            )
            .ok()?;
        if !var_map.is_empty() || !preds.is_empty() {
            return None;
        }
        // The presence variables of its optional fields are this copy's
        // own: later allocations must not reuse them.
        self.bump_pvar_id_to(next_pvar);
        // As `infer_stmt_var` reads the annotation: checked against an
        // initialiser, a function type says what `this` it is called
        // with; a declaration keeps its.
        // An annotated `let x;` is `T | Undefined` (see `infer_stmt_var`).
        if decl.init.is_none() && decl.kind == VarKind::Let {
            return Some(Type::union(vec![ty, Type::Undefined]));
        }
        Some(if decl.init.is_some() {
            crate::infer::lower::annotation_this(&ty, &Type::ArrowThis)
        } else {
            self.declared_callbacks_detached(&ty)
        })
    }

    /// Whether a declaration that is typed with the hoisted functions
    /// (Pass 2 of `infer_stmt_list`) is still typed only once the
    /// statements before it have been: a function-valued `const` or a
    /// class, neither of which can be used before it has run, unlike a
    /// `function` declaration.
    fn typed_in_place(&self, stmt: &Stmt) -> bool {
        if is_function_like_decl(stmt) {
            crate::infer::features::functions::function_decl_parts(stmt)
                .is_some_and(|(.., span)| self.class_decls.contains(&span))
        } else {
            crate::infer::features::functions::const_function_decl(stmt).is_some()
        }
    }

    /// Whether the statement list being checked is a program's top level
    /// and `--timings` is on.
    fn timing_top_level(&self) -> bool {
        self.stmt_list_depth == 1 && self.timings.is_some()
    }

    fn infer_stmt_list_inner(
        &mut self,
        env: &TypeEnv,
        stmts: &[Stmt],
    ) -> InferResult<(Type, TypeEnv)> {
        // Track names declared via `const` in this scope to reject
        // duplicate declarations, which are almost always bugs and match
        // standard JS semantics for const. Synthesised destructuring
        // temps (`$destr$N`) are skipped — they're uniquely generated
        // per pattern and can't collide.
        let mut const_names: crate::fxhash::HashSet<String> = crate::fxhash::HashSet::default();

        // Pre-pass: hoist top-level `var` / `let` / `const` names so
        // hoisted function declarations (Pass 2 below) can reference
        // them even when the declaration appears later in source
        // order. This matches the IIFE-with-forward-declared-methods
        // pattern that htmx / jQuery / lodash use:
        //
        //     const lib = { foo: null, bar: null };
        //     function helper() { return lib.foo; }   // sees `lib`
        //     lib.foo = function() { return helper(); };
        //
        // Each hoisted name is pre-bound to a fresh type variable.
        // When the corresponding Var statement is inferred in Pass 3,
        // we unify the hoisted variable with the actual inferred
        // type so any function body that referenced the hoisted form
        // ends up resolving to the real type via the substitution.
        //
        // This is what TypeScript / Flow do for typing purposes —
        // TDZ violations remain runtime-only and are not enforced
        // here.
        let mut hoisted_data: crate::fxhash::HashMap<env::Key, (String, Type)> =
            crate::fxhash::HashMap::default();
        let collect_hoists =
            |hoisted_data: &mut crate::fxhash::HashMap<env::Key, (String, Type)>,
             state: &mut Self,
             declarations: &[VarDeclarator]| {
                for decl in declarations {
                    if decl.name.starts_with("$destr$") {
                        continue;
                    }
                    let key = state.key_of(decl.span, &decl.name);
                    if hoisted_data.contains_key(&key) {
                        continue;
                    }
                    // A binding annotated with a monomorphic type is that
                    // type from the start, so a function checked before the
                    // declaration (one a top-level call reaches early) reads
                    // it rather than a variable the first use would pin.
                    let ty = state
                        .hoisted_annotation_type(decl)
                        .unwrap_or_else(|| state.fresh_type_var());
                    hoisted_data.insert(key, (decl.name.clone(), ty));
                }
            };
        // Function-valued `const`s inferred with the hoisted functions
        // (Pass 2) get their real scheme there, so they need no placeholder.
        let hoisted_consts = crate::infer::features::functions::hoistable_const_functions(stmts);
        for (i, stmt) in stmts.iter().enumerate() {
            if hoisted_consts.contains(&i) {
                continue;
            }
            match stmt {
                Stmt::Var { declarations, .. } => {
                    collect_hoists(&mut hoisted_data, self, declarations);
                }
                Stmt::Export {
                    declaration: crate::ast::ExportDecl::Var { declarations, .. },
                    ..
                } => {
                    collect_hoists(&mut hoisted_data, self, declarations);
                }
                _ => {}
            }
        }

        // Pass 1: compute the SCC partition of all hoistable function
        // decls in this scope. Each inner Vec holds statement indices
        // in source order; the outer Vec is in topological order.
        let scc_groups =
            crate::infer::features::functions::compute_scc_groups(stmts, &hoisted_consts);

        // Pass 2: type-check each SCC in topological order.
        // `infer_function_group` does the textbook let-rec inference
        // (hoist names with fresh TVars, infer bodies in shared env,
        // generalise at the boundary) — we just hand it one SCC at a
        // time.
        let mut current_env = env.clone();
        for (key, (name, ty)) in &hoisted_data {
            current_env = self.extend_env(
                &current_env,
                key.clone(),
                name,
                env::Binding::mutable(TypeScheme::mono(ty.clone())),
            );
        }

        // Each SCC is inferred *lazily*: as late as possible, but before
        // anything that uses it. A group waits for the `var` / `let` /
        // `const` declarations of this scope it reads, so its body sees
        // their real types rather than the hoisted placeholders:
        //
        //     const state = { n: 1, xs: [] };
        //     function fix() { if (state.n >= state.xs.length) … }
        //
        // types `fix` against `state`'s row, not a fresh variable whose
        // property reads stay deferred (and so miss numeric comparison
        // and narrowing). A group is inferred right before the first
        // statement that references it, or as soon as every declaration
        // it (and the groups it calls) reads has been inferred — at the
        // latest at the end of the scope. Groups referenced before the
        // declarations they read fall back to the placeholders, as
        // before.
        let group_free: Vec<crate::fxhash::HashSet<String>> = scc_groups
            .iter()
            .map(|g| crate::infer::features::functions::group_free_names(stmts, g))
            .collect();
        let mut group_of_name: crate::fxhash::HashMap<String, usize> =
            crate::fxhash::HashMap::default();
        for (gi, g) in scc_groups.iter().enumerate() {
            for &i in g {
                if let Some((name, ..)) =
                    crate::infer::features::functions::function_decl_parts(&stmts[i])
                {
                    group_of_name.insert(name.to_string(), gi);
                }
            }
        }
        // A declaration whose annotation names a class of this scope
        // (`/** function f(c: Counter) => … */`) needs the class's type:
        // it depends on the class's group as on a function it calls.
        let class_names: crate::fxhash::HashSet<&str> = scc_groups
            .iter()
            .flatten()
            .filter(|&&i| is_function_like_decl(&stmts[i]) && self.typed_in_place(&stmts[i]))
            .filter_map(|&i| crate::infer::features::functions::function_decl_parts(&stmts[i]))
            .map(|(name, ..)| name)
            .collect();
        let annotated_classes = |stmt: &Stmt| -> Vec<String> {
            annotation_words(stmt)
                .into_iter()
                .filter(|w| class_names.contains(w.as_str()))
                .collect()
        };
        let group_free: Vec<crate::fxhash::HashSet<String>> = group_free
            .into_iter()
            .zip(&scc_groups)
            .map(|(mut free, g)| {
                for &i in g {
                    free.extend(annotated_classes(&stmts[i]));
                }
                free
            })
            .collect();
        let group_deps: Vec<Vec<usize>> = group_free
            .iter()
            .enumerate()
            .map(|(gi, free)| {
                let mut deps: Vec<usize> = free
                    .iter()
                    .filter_map(|n| group_of_name.get(n).copied())
                    .filter(|&d| d != gi)
                    .collect();
                deps.sort_unstable();
                deps.dedup();
                deps
            })
            .collect();
        // For each group, the groups that declare one of its functions'
        // names again, later in the source (`function a() {…} … function
        // a(x) {…}`): the later declaration is the binding.
        let mut superseded_by: Vec<Vec<usize>> = vec![Vec::new(); scc_groups.len()];
        {
            let mut decls: crate::fxhash::HashMap<&str, Vec<(usize, usize)>> =
                crate::fxhash::HashMap::default();
            for (gi, group) in scc_groups.iter().enumerate() {
                for &i in group {
                    if let Some((name, ..)) =
                        crate::infer::features::functions::function_decl_parts(&stmts[i])
                    {
                        decls.entry(name).or_default().push((i, gi));
                    }
                }
            }
            for same_name in decls.values().filter(|d| d.len() > 1) {
                for &(i, gi) in same_name {
                    for &(j, gj) in same_name {
                        if j > i && gj != gi && !superseded_by[gi].contains(&gj) {
                            superseded_by[gi].push(gj);
                        }
                    }
                }
            }
        }
        // Names still waiting for their declaration statement (Pass 3).
        let mut pending_decls: crate::fxhash::HashMap<String, usize> =
            crate::fxhash::HashMap::default();
        for (name, _) in hoisted_data.values() {
            *pending_decls.entry(name.clone()).or_insert(0) += 1;
        }
        let mut group_done = vec![false; scc_groups.len()];
        self.infer_ready_groups(
            &mut current_env,
            stmts,
            &scc_groups,
            &group_free,
            &group_deps,
            &superseded_by,
            &pending_decls,
            &mut group_done,
            0,
        );

        // Pass 3: walk the statement list in source order. Function
        // decls are skipped (already typed in Pass 2). Non-function
        // statements are inferred normally against the now-fully-
        // populated env. On failure, recover by binding any names the
        // statement *would have* introduced to `Type::Error` so later
        // statements in the same scope can still type-check; downstream
        // uses propagate `Error` silently through unification, member
        // access, and call inference.
        let mut result = Type::Undefined;
        for (i, stmt) in stmts.iter().enumerate() {
            if hoisted_consts.contains(&i)
                || (is_function_like_decl(stmt) && self.typed_in_place(stmt))
            {
                // Typed in Pass 2; only the duplicate-`const` check is left.
                let decl = crate::infer::features::functions::const_function_decl(stmt)
                    .map(|(decl, ..)| decl);
                if let Some(decl) = decl.filter(|d| !const_names.insert(d.name.clone())) {
                    let err = TypeError::Module {
                        message: format!(
                            "duplicate declaration of 'const {}' in the same scope",
                            decl.name
                        ),
                        span: decl.span,
                    };
                    self.push_error(err.into());
                }
                // Its group is typed here, after the statements before it,
                // unless something used it sooner.
                if let Some(gi) = scc_groups.iter().position(|g| g.contains(&i)) {
                    if !group_done[gi] {
                        self.infer_group_with_deps(
                            &mut current_env,
                            stmts,
                            &scc_groups,
                            &group_deps,
                            &superseded_by,
                            gi,
                            &mut group_done,
                        );
                        if group_done.iter().any(|d| !d) {
                            self.infer_ready_groups(
                                &mut current_env,
                                stmts,
                                &scc_groups,
                                &group_free,
                                &group_deps,
                                &superseded_by,
                                &pending_decls,
                                &mut group_done,
                                i + 1,
                            );
                        }
                    }
                }
                // A declaration, like any other `const`.
                result = Type::Undefined;
                continue;
            }
            if is_function_like_decl(stmt) {
                continue;
            }
            // Groups this statement uses are typed before it.
            if group_done.iter().any(|d| !d) {
                let mut used: Vec<usize> = crate::ast::free_idents::free_identifiers_in_stmt(stmt)
                    .into_iter()
                    .chain(annotated_classes(stmt))
                    .filter_map(|n| group_of_name.get(&n).copied())
                    .collect();
                // In source order: the names come from a hash set, and
                // the order groups are inferred in shows in the result.
                used.sort_unstable();
                for gi in used {
                    self.infer_group_with_deps(
                        &mut current_env,
                        stmts,
                        &scc_groups,
                        &group_deps,
                        &superseded_by,
                        gi,
                        &mut group_done,
                    );
                }
            }
            if let Stmt::Var {
                kind: VarKind::Const,
                declarations,
                ..
            } = stmt
            {
                for decl in declarations {
                    if decl.name.starts_with("$destr$") {
                        continue;
                    }
                    if !const_names.insert(decl.name.clone()) {
                        let err = TypeError::Module {
                            message: format!(
                                "duplicate declaration of 'const {}' in the same scope",
                                decl.name
                            ),
                            span: decl.span,
                        };
                        self.push_error(err.into());
                    }
                }
            }
            let timed = self
                .timing_top_level()
                .then(|| (std::time::Instant::now(), self.timing_nested));
            // A statement's value is dropped, but the program's last
            // one, its completion value.
            let program_value = self.stmt_list_depth == 1 && i + 1 == stmts.len();
            let checked = match stmt {
                // An expression statement binds nothing: what it makes is
                // one level deeper, as OCaml checks a top-level phrase, so
                // what it leaves unreached (a detached call's `this`) is
                // the next generalisation's to settle.
                Stmt::Expr { expression, .. } if !program_value => {
                    self.note_dropped_yields(expression);
                    self.deeper(|this| this.infer_discarded(&current_env, expression))
                        .map(|ty| (ty, current_env.clone()))
                }
                _ => self.infer_stmt(&current_env, stmt),
            };
            if let Some((started, nested)) = timed {
                let time = started
                    .elapsed()
                    .saturating_sub(self.timing_nested - nested);
                let name = match stmt {
                    Stmt::Var {
                        kind, declarations, ..
                    }
                    | Stmt::Export {
                        declaration:
                            crate::ast::ExportDecl::Var {
                                kind, declarations, ..
                            },
                        ..
                    } => format!(
                        "{} {}",
                        match kind {
                            VarKind::Const => "const",
                            VarKind::Let => "let",
                            VarKind::Var => "var",
                        },
                        declarations
                            .iter()
                            .map(|d| d.name.as_str())
                            .filter(|n| !n.starts_with('$'))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    _ => "statement".to_string(),
                };
                if let Some(t) = self.timings.as_mut() {
                    t.push(state::DeclTiming {
                        name,
                        span: stmt.span(),
                        time,
                    });
                }
            }
            match checked {
                Ok((ty, new_env)) => {
                    result = ty;
                    current_env = self.after_sole_write(&new_env, stmt);
                    // If this statement bound a name we pre-hoisted,
                    // unify the hoisted variable with the actual
                    // inferred type. The hoisted variable may already
                    // carry constraints from function bodies in
                    // Pass 2 that referenced the name before its
                    // declaration; unifying propagates the real type
                    // to those references via the substitution.
                    // A `const` is only read through the placeholder, so
                    // its value flows into those uses (a literal into its
                    // base type, a value into a sum); a
                    // `let` / `var` can also be written through one, so the
                    // types must agree.
                    let unify_hoisted =
                        |state: &mut Self,
                         kind: crate::ast::VarKind,
                         declarations: &[VarDeclarator]| {
                            for decl in declarations {
                                let key = state.key_of(decl.span, &decl.name);
                                if let Some((_, hoisted)) = hoisted_data.get(&key) {
                                    if let Some(scheme) =
                                        current_env.lookup_key(&key).map(|b| b.scheme.clone())
                                    {
                                        // An *instance*: unifying with the scheme
                                        // body would bind its quantified
                                        // variables to the placeholder's uses.
                                        let actual = state.instantiate(&scheme);
                                        let related = if kind == crate::ast::VarKind::Const {
                                            state.subsume(decl.span, &actual, hoisted)
                                        } else {
                                            state.unify(decl.span, hoisted, &actual)
                                        };
                                        if let Err(e) = related {
                                            state.push_error(e);
                                        }
                                    }
                                }
                            }
                        };
                    match stmt {
                        Stmt::Var {
                            kind, declarations, ..
                        } => {
                            unify_hoisted(self, *kind, declarations);
                        }
                        Stmt::Export {
                            declaration:
                                crate::ast::ExportDecl::Var {
                                    kind, declarations, ..
                                },
                            ..
                        } => {
                            unify_hoisted(self, *kind, declarations);
                        }
                        _ => {}
                    }
                }
                Err(err) => {
                    // Source-order recovery: bind any names the
                    // statement would have introduced to `Type::Error`
                    // so later references don't cascade into new
                    // "undefined variable" noise. Statements that
                    // don't bind names (Expr, If, While, ...) just
                    // get skipped — the env is unchanged.
                    current_env = bind_failed_stmt_names_to_error(self, &current_env, stmt);
                    self.push_error(err);
                }
            }
            // A declaration may be the last thing a waiting group reads.
            let declared = match stmt {
                Stmt::Var { declarations, .. }
                | Stmt::Export {
                    declaration: crate::ast::ExportDecl::Var { declarations, .. },
                    ..
                } => Some(declarations),
                _ => None,
            };
            if let Some(declarations) = declared {
                let mut any = false;
                for decl in declarations {
                    if let Some(n) = pending_decls.get_mut(&decl.name) {
                        *n = n.saturating_sub(1);
                        any = true;
                    }
                }
                if any && group_done.iter().any(|d| !d) {
                    pending_decls.retain(|_, n| *n > 0);
                    self.infer_ready_groups(
                        &mut current_env,
                        stmts,
                        &scc_groups,
                        &group_free,
                        &group_deps,
                        &superseded_by,
                        &pending_decls,
                        &mut group_done,
                        i + 1,
                    );
                }
            }
        }
        // Whatever is left (unused, or waiting on names never declared).
        for gi in 0..scc_groups.len() {
            self.infer_group_with_deps(
                &mut current_env,
                stmts,
                &scc_groups,
                &group_deps,
                &superseded_by,
                gi,
                &mut group_done,
            );
        }

        // What failed is collected, not re-raised: the statement holding
        // this list (a function's body, a block, a class) goes on with
        // what it typed, as the statements after a failing one do, so a
        // type error in one method doesn't leave the rest of its class
        // unchecked. `infer_program_with_env` fails with the first
        // error collected.
        Ok((result, current_env))
    }

    /// Infer every not-yet-inferred SCC (see `infer_stmt_list`) whose
    /// free names, and whose dependency groups' free names, include no
    /// declaration still pending. `scc_groups` is in topological order,
    /// so one forward sweep sees each group's dependencies first.
    #[allow(clippy::too_many_arguments)]
    fn infer_ready_groups(
        &mut self,
        current_env: &mut TypeEnv,
        stmts: &[Stmt],
        scc_groups: &[Vec<usize>],
        group_free: &[crate::fxhash::HashSet<String>],
        group_deps: &[Vec<usize>],
        superseded_by: &[Vec<usize>],
        pending_decls: &crate::fxhash::HashMap<String, usize>,
        group_done: &mut [bool],
        reached: usize,
    ) {
        let mut ready = vec![false; scc_groups.len()];
        for gi in 0..scc_groups.len() {
            // A group of function-valued `const`s and classes only can't
            // run before its first declaration (the temporal dead zone),
            // so it waits for Pass 3 to reach it and is typed in the
            // environment there, with the facts the statements before it
            // establish (`if (v.kind !== "a") return; const g = () => v.x;`).
            let waits_for_position = scc_groups[gi]
                .iter()
                .all(|&i| self.typed_in_place(&stmts[i]))
                && scc_groups[gi].iter().all(|&i| i >= reached);
            ready[gi] = !waits_for_position
                && !group_free[gi].iter().any(|n| pending_decls.contains_key(n))
                && group_deps[gi]
                    .iter()
                    .all(|&d| d < gi && (ready[d] || group_done[d]));
        }
        for gi in 0..scc_groups.len() {
            if ready[gi] && !group_done[gi] {
                self.infer_group_with_deps(
                    current_env,
                    stmts,
                    scc_groups,
                    group_deps,
                    superseded_by,
                    gi,
                    group_done,
                );
            }
        }
    }

    /// Infer SCC `gi` (after the groups it calls), unless already done.
    #[allow(clippy::too_many_arguments)]
    fn infer_group_with_deps(
        &mut self,
        current_env: &mut TypeEnv,
        stmts: &[Stmt],
        scc_groups: &[Vec<usize>],
        group_deps: &[Vec<usize>],
        superseded_by: &[Vec<usize>],
        gi: usize,
        group_done: &mut [bool],
    ) {
        if group_done[gi] {
            return;
        }
        group_done[gi] = true;
        for &d in &group_deps[gi] {
            self.infer_group_with_deps(
                current_env,
                stmts,
                scc_groups,
                group_deps,
                superseded_by,
                d,
                group_done,
            );
        }
        // Gather the SCC's statements in source order. Cloning is cheap
        // relative to the inference work that follows.
        let group_stmts: Vec<Stmt> = scc_groups[gi].iter().map(|&i| stmts[i].clone()).collect();
        // A function declared again later is, as at runtime, the later
        // declaration: if that one's group was inferred first (it was
        // ready sooner), this group's binding of the name mustn't
        // replace it.
        let later_names: crate::fxhash::HashSet<&str> = superseded_by[gi]
            .iter()
            .filter(|&&gj| group_done[gj])
            .flat_map(|&gj| scc_groups[gj].iter())
            .filter_map(|&j| crate::infer::features::functions::function_decl_parts(&stmts[j]))
            .map(|(name, ..)| name)
            .collect();
        let superseded: Vec<(env::Key, String, env::Binding)> = if !later_names.is_empty() {
            scc_groups[gi]
                .iter()
                .filter_map(|&i| crate::infer::features::functions::function_decl_parts(&stmts[i]))
                .filter(|(name, ..)| later_names.contains(name))
                .filter_map(|(name, _, _, _, _, span)| {
                    let key = self.key_of(span, name);
                    let binding = current_env.lookup_key(&key)?.clone();
                    Some((key, name.to_string(), binding))
                })
                .collect()
        } else {
            Vec::new()
        };
        let started = self.timing_top_level().then(std::time::Instant::now);
        let inferred = self.infer_function_group(current_env, &group_stmts);
        if let Some(started) = started {
            let time = started.elapsed();
            self.timing_nested += time;
            let names: Vec<&str> = group_stmts
                .iter()
                .filter_map(|s| crate::infer::features::functions::function_decl_parts(s))
                .map(|(name, ..)| name)
                .collect();
            if let Some(t) = self.timings.as_mut() {
                t.push(state::DeclTiming {
                    name: format!("function {}", names.join(", ")),
                    span: group_stmts[0].span(),
                    time,
                });
            }
        }
        match inferred {
            Ok(new_env) => {
                *current_env = superseded
                    .into_iter()
                    .fold(new_env, |env, (key, name, binding)| {
                        env.extend_key(key, &name, binding)
                    });
            }
            Err(err) => {
                // Best-effort recovery: bind every member of the failed
                // SCC to `Type::Error`. The user already got one
                // diagnostic (the original `err`); downstream uses of
                // these names propagate Error silently through `unify`,
                // `infer_member`, `infer_call`, and the type-class
                // solver. This keeps unrelated SCCs and source-order
                // statements type-checking without cascading noise. See
                // `docs/scc-inference.md` § "Cross-SCC type errors".
                for stmt in &group_stmts {
                    if let Some((name, _, _, _, _, span)) =
                        crate::infer::features::functions::function_decl_parts(stmt)
                    {
                        *current_env = current_env.extend_key(
                            self.key_of(span, name),
                            name,
                            env::Binding::mutable(TypeScheme::mono(Type::Error)),
                        );
                    }
                }
                self.push_error(err);
            }
        }
    }

    /// Bidirectional checking entry point: check that `expr` has type
    /// `expected`. The default rule is "synth then subsume", which
    /// covers HM-style equality plus the literal-vs-base
    /// subsumption baked into [`InferState::subsume`]. The interesting
    /// case is `Expr::Object` against a row or union of rows: rather
    /// than synthesising an object literal whose primitive field
    /// values get widened (the synthesis-mode behaviour in
    /// `infer_object`), we push the expected per-field type into each
    /// property value, preserving singleton literal types where the
    /// expected type asks for them. This is what makes
    /// `area({ kind: "circle", r: 10 })` type-check against a
    /// discriminated-union parameter without any backtracking inside
    /// `unify` — the synthesised arg already exactly equals the
    /// matching arm.
    ///
    /// Falls back to synthesis + subsume whenever the expected type
    /// is a fresh variable, a primitive, or anything else where
    /// pushing-down has no purchase.
    /// Where a `Promise<T>` is expected: an `async` body as the parser
    /// lowers it, `Promise.resolve((() => { … })())`, checks its
    /// `return`s against `T` (each subsumed, as a synchronous body's are
    /// against its declared result), and `new Promise(executor)` makes a
    /// `Promise<T>`. `None` for anything else.
    fn check_promise_expr(
        &mut self,
        env: &TypeEnv,
        expr: &Expr,
        expected: &Type,
    ) -> Option<InferResult<Type>> {
        let Type::Promise(value) = self.zonk_head(expected) else {
            return None;
        };
        match expr {
            Expr::New {
                callee,
                arguments,
                span,
            } if matches!(callee.as_ref(), Expr::Ident { name, .. } if name == "Promise") => {
                let r = self.infer_new_expecting(env, callee, arguments, Some(expected), *span);
                Some(r.and_then(|t| {
                    self.subsume(*span, &t, expected)?;
                    Ok(t)
                }))
            }
            Expr::Call {
                callee,
                arguments,
                keywords,
                span,
            } if keywords.is_empty() => {
                let Expr::Member {
                    object, property, ..
                } = callee.as_ref()
                else {
                    return None;
                };
                if property != "resolve"
                    || !matches!(object.as_ref(), Expr::Ident { name, .. } if name == "Promise")
                {
                    return None;
                }
                let [Expr::Call {
                    callee: iife,
                    arguments: no_args,
                    keywords: no_keywords,
                    ..
                }] = arguments.as_slice()
                else {
                    return None;
                };
                let Expr::Function {
                    name: None,
                    params,
                    body,
                    type_annotation: None,
                    arrow: true,
                    span: fn_span,
                } = iife.as_ref()
                else {
                    return None;
                };
                if !params.is_empty() || !no_args.is_empty() || !no_keywords.is_empty() {
                    return None;
                }
                let _ = span;
                Some((|| {
                    // The `Promise.resolve` the program sees (an error if
                    // it has none).
                    self.infer_expr(env, callee)?;
                    self.check_function_literal(
                        env,
                        None,
                        params,
                        body,
                        vec![],
                        (*value).clone(),
                        true,
                        *fn_span,
                    )?;
                    Ok(Type::Promise(value.clone()))
                })())
            }
            _ => None,
        }
    }

    /// Of a union's arms, the one an array literal (`array`), or an
    /// object literal, can only be: the one array (`E[]`) among them with
    /// no tuple, or the one dictionary (`Dict<V>`) with no record or
    /// class. (Records are an object literal's arms of their own, chosen
    /// by its keys: `try_check_object`.)
    fn literal_arm(&mut self, arms: &[Type], array: bool) -> Option<Type> {
        let mut found: Option<Type> = None;
        for arm in arms {
            let mut arm = self.zonk_head(arm);
            if let Type::Named(id, args) = &arm {
                if !self.is_nominal_type(*id) {
                    if let Some(unrolled) = self.unroll_named(*id, args) {
                        arm = unrolled;
                    }
                }
            }
            let candidate = match (&arm, array) {
                (Type::Array(_), true) | (Type::Map(_), false) => true,
                (Type::Tuple(_), true) | (Type::Row(_) | Type::Named(..), false) => return None,
                (Type::Var(_), _) => return None,
                _ => false,
            };
            if candidate {
                if found.is_some() {
                    return None;
                }
                found = Some(arm);
            }
        }
        found
    }

    pub fn check_expr(&mut self, env: &TypeEnv, expr: &Expr, expected: &Type) -> InferResult<Type> {
        if let Some((literal, ty)) = self.literal_part(expr) {
            match literal {
                Some(literal) => self.fit_function_literal(expr.span(), literal, &ty, expected)?,
                None => self.subsume(expr.span(), &ty, expected)?,
            }
            return Ok(ty);
        }
        let ty = self.check_expr_inner(env, expr, expected)?;
        // Recorded as `infer_expr` records what it synthesises (and that,
        // when checking fell back to synthesis, stays).
        if let Some(types) = self.expr_types.as_mut() {
            let span = expr.span();
            types
                .entry((span.start, span.end))
                .or_insert_with(|| ty.clone());
        }
        Ok(ty)
    }

    fn check_expr_inner(
        &mut self,
        env: &TypeEnv,
        expr: &Expr,
        expected: &Type,
    ) -> InferResult<Type> {
        if let Some(ty) = self.check_identity_call(env, expr, expected)? {
            return Ok(ty);
        }
        // A generator's body, where its iterator's type is expected (an
        // annotated generator's `=> Iterator<T>`): its `yield`s are
        // checked against `T`.
        if let Expr::Call {
            callee,
            arguments,
            keywords,
            span,
        } = expr
        {
            let known = !matches!(
                self.zonk_head(expected),
                Type::Var(crate::types::TVarName::Flex(_))
            );
            if known && keywords.is_empty() {
                if let Expr::Ident { name, .. } = callee.as_ref() {
                    if name == crate::types::GENERATOR {
                        if let Some(r) = self.infer_generator_marker(
                            env,
                            callee,
                            arguments,
                            Some(expected),
                            *span,
                        ) {
                            return r;
                        }
                    }
                }
            }
        }
        if let Some(r) = self.check_promise_expr(env, expr, expected) {
            return r;
        }
        // Only these push what is expected into them; anything else is
        // synthesised and subsumed, which resolves `expected` as far as
        // it goes (not whole, up front).
        if !matches!(
            expr,
            Expr::Object { .. }
                | Expr::Array { .. }
                | Expr::Function { .. }
                | Expr::Conditional { .. }
                | Expr::NullishCoalesce { .. }
        ) {
            return self.check_by_synthesis(env, expr, expected);
        }
        let mut expected = self.zonk_head(expected);
        // An array literal where an iterable of `E` is expected (a
        // parameter `I` with `Iterable I E`, as `new Map(entries)`'s) is
        // an `E[]`: its elements are checked against `E` (a pair against
        // `[K, V]`).
        if let (Expr::Array { .. }, Type::Var(var @ crate::types::TVarName::Flex(_))) =
            (expr, &expected)
        {
            let candidates: Vec<(Type, Type)> = self
                .pending_constraints
                .iter()
                .filter(|c| c.pred.class == crate::types::ClassName::Iterable)
                .map(|c| (c.pred.types[0].clone(), c.pred.types[1].clone()))
                .collect();
            let var = Type::Var(var.clone());
            let element = candidates
                .into_iter()
                .find(|(container, _)| self.zonk_head(container) == var)
                .map(|(_, element)| element);
            if let Some(element) = element {
                let element = self.zonk_head(&element);
                if !matches!(element, Type::Var(_)) {
                    // The argument is that array, so the parameter is: its
                    // other constraints (a method read, `xs.find(…)`) are
                    // decided on it. (Left a variable, they never were, and
                    // the call's result went unchecked.)
                    expected = Type::array(element);
                    self.unify(expr.span(), &var, &expected)?;
                }
            }
        }
        // A recursive alias pushes its unrolling into a literal.
        if let (Type::Named(id, args), Expr::Object { .. } | Expr::Array { .. }) = (&expected, expr)
        {
            if !self.is_nominal_type(*id) {
                if let Some(unrolled) = self.unroll_named(*id, args) {
                    expected = unrolled;
                }
            }
        }
        // A literal where a sum is expected is its value: the sum's value
        // type is pushed into it (`{b: null}` where a `{b: B | Null} |
        // Null` is expected), and the value injected.
        if let (
            Type::Maybe(_, inner),
            Expr::Object { .. } | Expr::Array { .. } | Expr::Function { .. },
        ) = (&expected, expr)
        {
            return self.check_expr(env, expr, inner);
        }
        // An array (object) literal where a union is expected whose one
        // array (dictionary) arm is the only one it can be is that arm:
        // `["a"]` where a `Json` is expected is a `Json[]`, its elements
        // checked against `Json`. (Synthesised, it was a `String[]`, which
        // fits no arm: an array is invariant.)
        if let (Type::Union(arms), Expr::Object { .. } | Expr::Array { .. }) = (&expected, expr) {
            if let Some(arm) = self.literal_arm(arms, matches!(expr, Expr::Array { .. })) {
                return self.check_expr(env, expr, &arm);
            }
        }
        // A function literal against a known function type takes its
        // parameter and result types from it (see
        // `check_function_literal`).
        if let Expr::Function {
            name,
            params,
            body,
            type_annotation: None,
            arrow,
            span,
        } = expr
        {
            if let Some((_, expected_params, expected_ret)) =
                crate::infer::features::functions::extract_callable(&expected)
            {
                let ty = self.check_function_literal(
                    env,
                    name.as_deref(),
                    params,
                    body,
                    expected_params,
                    expected_ret,
                    *arrow,
                    *span,
                )?;
                self.subsume(*span, &ty, &expected)?;
                return Ok(self.zonk_head_into(ty));
            }
        }
        // An object literal where a `Dict<V>` is expected is one: each
        // value fits `V` (and `...d` spreads another `Dict<V>`).
        if let (Expr::Object { properties, span }, Type::Map(value)) = (expr, &expected) {
            for prop in properties {
                match prop {
                    crate::ast::PropDef::Property { value: v, .. } => {
                        self.check_expr(env, v, value)?;
                    }
                    crate::ast::PropDef::Spread { argument, span, .. } => {
                        let ty = self.infer_expr(env, argument)?;
                        self.subsume(*span, &ty, &expected)?;
                    }
                    _ => {
                        return Err(TypeError::InvalidSyntax {
                            message: "a `Dict` holds values, not methods or accessors".to_string(),
                            span: *span,
                        }
                        .into())
                    }
                }
            }
            let ty = self.zonk_head(&expected);
            return Ok(ty);
        }
        // Object-literal special case: dispatch to the contextual
        // checking path that propagates per-field expected types.
        if let Expr::Object { properties, span } = expr {
            if let Some(ty) = self.try_check_object(env, properties, *span, &expected)? {
                return Ok(ty);
            }
            // With a spread, the fields written out are still checked
            // against their slots (then the whole object is fitted below).
            if properties
                .iter()
                .any(|p| matches!(p, crate::ast::PropDef::Spread { .. }))
            {
                if let Type::Row(row) = self.zonk_head(&expected) {
                    let ty = self.infer_object_expecting(env, properties, *span, Some(&row))?;
                    self.subsume(*span, &ty, &expected)?;
                    return Ok(ty);
                }
            }
        }
        // Branches checked against a known expected type separately, not
        // joined first: the annotation is what makes `b ? 1 : "a"` a
        // `Number | String` (see `InferState::join`).
        let known = !matches!(expected, Type::Var(crate::types::TVarName::Flex(_)));
        if let (
            true,
            Expr::Conditional {
                test,
                consequent,
                alternate,
                ..
            },
        ) = (known, expr)
        {
            let (cons_env, alt_env) = self.infer_branching_test(env, test)?;
            self.check_expr(&cons_env, consequent, &expected)?;
            self.check_expr(&alt_env, alternate, &expected)?;
            let ty = self.zonk_head(&expected);
            return Ok(ty);
        }
        if let (true, Expr::NullishCoalesce { left, right, .. }) = (known, expr) {
            // `a ?? b`: what `a` holds besides nothing, and `b`, each fit.
            let left_ty = self.infer_expr(env, left)?;
            let value = self.strip_sum(left.span(), &left_ty)?;
            self.subsume(left.span(), &value, &expected)?;
            self.check_expr(env, right, &expected)?;
            let ty = self.zonk_head(&expected);
            return Ok(ty);
        }
        // An array literal where a tuple is expected is that tuple.
        if let (Expr::Array { elements, .. }, Type::Tuple(elems)) = (expr, &expected) {
            let plain = elements.iter().all(|e| {
                e.as_ref()
                    .is_some_and(|e| !matches!(e, Expr::Spread { .. }))
            });
            if plain && elements.len() == elems.len() {
                for (e, t) in elements.iter().flatten().zip(elems.iter()) {
                    self.check_expr(env, e, t)?;
                }
                let ty = self.zonk_head(&expected);
                return Ok(ty);
            }
        }
        if let (Expr::Array { elements, .. }, Type::Array(elem)) = (expr, &expected) {
            if elements.iter().all(|e| e.is_some()) {
                for e in elements.iter().flatten() {
                    match e {
                        // `...xs`: an array whose elements fit. They are
                        // copied into the new array, so each fits as a
                        // value (`Int[]` spreads into `(Number | String)[]`).
                        Expr::Spread { argument, span } => {
                            let arg_ty = self.infer_expr(env, argument)?;
                            match self.zonk_head(&arg_ty) {
                                Type::Array(arg_elem) => self.subsume(*span, &arg_elem, elem)?,
                                Type::Var(_) => self.subsume(*span, &arg_ty, &expected)?,
                                // Any other iterable: its elements fit.
                                _ => {
                                    let arg_elem = self.fresh_type_var();
                                    self.require_iterable(&arg_ty, &arg_elem, *span)?;
                                    let arg_elem = self.zonk_head(&arg_elem);
                                    self.subsume(*span, &arg_elem, elem)?;
                                }
                            }
                        }
                        e => {
                            self.check_expr(env, e, elem)?;
                        }
                    }
                }
                let ty = self.zonk_head(&expected);
                return Ok(ty);
            }
        }
        self.check_by_synthesis(env, expr, &expected)
    }

    /// A call of a function that gives back its argument, `<a>(a) => a`
    /// (`Object.freeze(x)`, `structuredClone(x)`, a program's own
    /// identity), where a type is expected: the argument is checked
    /// against it, as it would be written there without the call, so an
    /// object literal's `null` fits a `String | Null` field.
    ///
    /// That is the call's type instantiated at what is expected, so it
    /// is taken only where nothing else is said of `a`: it was made by
    /// reading the callee here (an instance of the callee's scheme, not
    /// a variable the callee shares with anything else, as a method of a
    /// local object's is), no constraint reading the callee posed
    /// mentions it (`check(o)` that reads `o.n`, an iterated `xs`), and
    /// the callee uses no `this`. `None` for any other call, or when
    /// nothing is known of what is expected; reading the callee is then
    /// undone, so the synthesis that follows reads it once. (Only a name
    /// or a member of one is tried, which read nothing else.)
    fn check_identity_call(
        &mut self,
        env: &TypeEnv,
        expr: &Expr,
        expected: &Type,
    ) -> InferResult<Option<Type>> {
        use crate::types::TVarName;
        let Expr::Call {
            callee,
            arguments,
            keywords,
            span,
        } = expr
        else {
            return Ok(None);
        };
        let [arg] = arguments.as_slice() else {
            return Ok(None);
        };
        let read_spans: Vec<crate::span::Span> = match callee.as_ref() {
            // (Not a marker the parser lowers a construct to.)
            Expr::Ident { name, span } if !name.starts_with('\x04') => vec![*span],
            Expr::Member {
                object,
                span: member,
                ..
            } if matches!(object.as_ref(), Expr::Ident { .. }) => vec![*member, object.span()],
            _ => return Ok(None),
        };
        if !keywords.is_empty() || matches!(arg, Expr::Spread { .. }) {
            return Ok(None);
        }
        let expected = self.zonk_head(expected);
        if matches!(expected, Type::Var(TVarName::Flex(_))) {
            return Ok(None);
        }
        let snapshot = self.snapshot_inference();
        let errors = self.errors.len();
        let constraints = self.pending_constraints.len();
        let first_fresh = self.next_var_id();
        let recorded: Vec<bool> = read_spans
            .iter()
            .map(|s| {
                self.expr_types
                    .as_ref()
                    .is_some_and(|t| t.contains_key(&(s.start, s.end)))
            })
            .collect();
        let callee_ty = self.quietly(|s| s.infer_expr(env, callee));
        let identity = match callee_ty {
            Ok(callee_ty) => self.fresh_identity(&callee_ty, first_fresh, constraints),
            Err(_) => None,
        };
        let Some(ret) = identity else {
            // Undone: the call is synthesised, reading its callee anew.
            self.restore_snapshot(snapshot);
            self.errors.truncate(errors);
            if let Some(types) = self.expr_types.as_mut() {
                for (s, was) in read_spans.iter().zip(recorded) {
                    if !was {
                        types.remove(&(s.start, s.end));
                    }
                }
            }
            return Ok(None);
        };
        self.check_expr(env, arg, &expected)
            .map_err(|e| self.locate_in_value(arg, e))?;
        self.unify(*span, &ret, &expected)?;
        Ok(Some(self.zonk_head(&expected)))
    }

    /// The result of `callee_ty` when it is `(a) => a` with `a` made at or
    /// after `first_fresh` and mentioned by no constraint posed since
    /// `constraints` (see [`Self::check_identity_call`]), and no `this`.
    fn fresh_identity(
        &mut self,
        callee_ty: &Type,
        first_fresh: u32,
        constraints: usize,
    ) -> Option<Type> {
        use crate::types::TVarName;
        let callee_ty = self.zonk_head(callee_ty);
        let (this, params, ret) = features::functions::extract_callable(&callee_ty)?;
        let [param] = params.as_slice() else {
            return None;
        };
        // No `this`, or one made with it (a `function` that doesn't
        // mention `this`, whose `this` is undecided).
        let no_this = match this.map(|t| self.zonk_head(&t)) {
            None | Some(Type::ArrowThis) => true,
            Some(Type::Var(TVarName::Flex(t))) => t >= first_fresh,
            Some(_) => false,
        };
        if param.presence != crate::types::Presence::Pre || !no_this {
            return None;
        }
        let (Type::Var(TVarName::Flex(a)), Type::Var(TVarName::Flex(b))) =
            (self.zonk_head(&param.ty), self.zonk_head(&ret))
        else {
            return None;
        };
        if a != b || a < first_fresh {
            return None;
        }
        let var = TVarName::Flex(a);
        let posed: Vec<crate::types::TypePred> = self.pending_constraints[constraints..]
            .iter()
            .map(|c| c.pred.clone())
            .collect();
        for pred in posed {
            if pred
                .types
                .iter()
                .any(|t| self.zonk(t).free_vars().contains(&var))
            {
                return None;
            }
        }
        Some(ret)
    }

    /// `check_expr`'s default: synthesise, then subsume into expected.
    fn check_by_synthesis(
        &mut self,
        env: &TypeEnv,
        expr: &Expr,
        expected: &Type,
    ) -> InferResult<Type> {
        // When the expected type is still a fresh flex variable
        // (e.g. an un-instantiated polymorphic parameter), the
        // subsume below will simply bind it to whatever the synth
        // produced. Without widening here, that binding pins the
        // var to a singleton like `Lit(1)`, and a *second* argument
        // that shares the same var (because of a Plus / equality
        // constraint, like `add(a: a, b: a) => a`) would then be
        // forced to the *same* singleton — `add(1, 2)` would fail
        // because `Lit(2) ≰ Lit(1)`. Widen here so the binding
        // lands on the base type, matching what `var x = 1` would
        // produce at a synthesis site.
        // A call expected to give an array: `infer_call` takes it.
        if matches!(expr, Expr::Call { .. }) {
            if let Type::Array(_) = self.zonk_head(expected) {
                self.call_expected = Some(expected.clone());
            }
        }
        let synth = self.infer_expr(env, expr);
        self.call_expected = None;
        let synth = synth?;
        let widened = if self.head_is(expected, |t| {
            matches!(t, Type::Var(crate::types::TVarName::Flex(_)))
        }) {
            Some(self.widen(expr.span(), &synth))
        } else {
            None
        };
        if let Err(mut err) =
            self.subsume(expr.span(), widened.as_ref().unwrap_or(&synth), expected)
        {
            self.note_unnarrowed_property(expr, &synth, expected, &mut err);
            return Err(err);
        }
        // Its head: an argument may be a large row (a DOM element),
        // which resolving whole copies (and copying a head already
        // resolved would copy it again).
        match synth {
            Type::Var(_) => Ok(self.zonk_head_into(synth)),
            head => Ok(head),
        }
    }

    /// A property read `r.p` that may be `null` or `undefined`, where its
    /// value would fit: a test of `r.p` doesn't narrow it (a record is
    /// mutable: a call, or another reference to the object, could store
    /// `null` there before the use), so say how to narrow it.
    pub(in crate::infer) fn note_unnarrowed_property(
        &mut self,
        expr: &Expr,
        synth: &Type,
        expected: &Type,
        err: &mut crate::error::IntyError,
    ) {
        if self.quiet > 0 {
            return;
        }
        let Some(path @ crate::infer::narrow::Path::Member(..)) =
            crate::infer::narrow::path_from_expr(expr)
        else {
            return;
        };
        let Type::Maybe(nothing, value) = self.zonk_head(synth) else {
            return;
        };
        // What the test compares with: a sum of both nothings is told from
        // its value by `!= null`. (Not truthiness: `0` and `""` are values.)
        let (test, value) = match self.zonk_head(&value) {
            Type::Maybe(_, inner) => ("!= null", inner),
            _ => match nothing {
                crate::types::Nothing::Null => ("!== null", value),
                crate::types::Nothing::Undefined => ("!== undefined", value),
            },
        };
        let snap = self.snapshot_inference();
        let fits = self
            .quietly(|s| s.subsume(expr.span(), &value, expected))
            .is_ok();
        self.restore_snapshot(snap);
        if !fits {
            return;
        }
        fn show(path: &crate::infer::narrow::Path) -> String {
            match path {
                crate::infer::narrow::Path::Ident(name, _) => name.clone(),
                crate::infer::narrow::Path::Member(parent, prop) => {
                    format!("{}.{}", show(parent), prop.0)
                }
            }
        }
        let crate::infer::narrow::Path::Member(_, prop) = &path else {
            unreachable!("matched above")
        };
        let read = show(&path);
        // The property's name, unless a variable of the program or the
        // language has it.
        let root = read.split('.').next().unwrap_or_default();
        let name = match prop.0.as_str() {
            name if name == root
                || crate::frontends::javascript::lexer::Token::keyword(name).is_some() =>
            {
                "value"
            }
            name => name,
        };
        let copy = match self.language {
            crate::ast::SourceLanguage::JavaScript => format!(
                "Copy it into a `const` and test that: `const {name} = {read}; if ({name} \
                 {test}) …`"
            ),
            _ => "Copy it into a variable and test that".to_string(),
        };
        let note = format!(
            "a test of a property doesn't narrow it: a record can be changed between the \
             test and the use (by a call, or through another reference). {copy}"
        );
        if let Some(crate::error::TypeError::UnificationError { context, .. }) = err.as_type_mut() {
            *context = Some(match context.take() {
                Some(c) => format!("{c}; {note}"),
                None => note,
            });
        }
    }

    /// Infer the type of an expression.
    /// The part of the literal being checked that `expr` stands for (see
    /// `crate::types::HeldLiteral`): which kind of function literal it is,
    /// and its type.
    fn literal_part(&self, expr: &Expr) -> Option<(Option<crate::types::LiteralFn>, Type)> {
        let Expr::Ident { name, .. } = expr else {
            return None;
        };
        let part = crate::types::HeldLiteral::part_named(name)?;
        self.literal_parts.get(part).cloned()
    }

    pub fn infer_expr(&mut self, env: &TypeEnv, expr: &Expr) -> InferResult<Type> {
        if let Some((_, ty)) = self.literal_part(expr) {
            return Ok(ty);
        }
        let ty = self.infer_expr_inner(env, expr)?;
        if let Some(types) = self.expr_types.as_mut() {
            let span = expr.span();
            types.insert((span.start, span.end), ty.clone());
        }
        Ok(ty)
    }

    fn infer_expr_inner(&mut self, env: &TypeEnv, expr: &Expr) -> InferResult<Type> {
        match expr {
            Expr::Lit { value, span } => self.infer_literal(value, *span),

            Expr::Ident { name, span } => {
                if let Some(binding) = self.read_binding(env, *span, name) {
                    let scheme = &binding.scheme;
                    let (ty, instantiation) = self.instantiate_recording_at(scheme, *span);
                    if !instantiation.is_empty() {
                        if let Some(record) = self.instantiations.as_mut() {
                            record.insert((span.start, span.end), instantiation);
                        }
                    }
                    // Record origin for type variables from variable references
                    if let Type::Var(var) = &ty {
                        self.record_origin(
                            var.clone(),
                            crate::error::TypeOrigin::Variable {
                                name: name.clone(),
                                span: *span,
                            },
                        );
                    }
                    // A read that may run before the binding is assigned (a
                    // `let x;`): its value or `undefined`.
                    if self.maybe_unassigned.contains(&(span.start, span.end)) {
                        let ty = Type::Maybe(crate::types::Nothing::Undefined, Box::new(ty));
                        return Ok(self.canonical_sum(&ty).unwrap_or(ty));
                    }
                    Ok(ty)
                } else {
                    Err(TypeError::UndefinedVariable {
                        name: name.clone(),
                        span: *span,
                    }
                    .into())
                }
            }

            Expr::This { span: _ } => {
                // 'this' is looked up like any other variable
                if let Some(scheme) = env.lookup("this") {
                    Ok(self.instantiate(scheme))
                } else {
                    // If 'this' is not in scope, return undefined
                    Ok(Type::Undefined)
                }
            }

            Expr::Array { elements, span } => self.infer_array(env, elements, *span),

            Expr::Tuple { elements, span } => self.infer_tuple(env, elements, *span),

            Expr::Object { properties, span } => self.infer_object(env, properties, *span),

            Expr::Function {
                name,
                params,
                body,
                type_annotation,
                arrow,
                span,
            } => self.infer_function(
                env,
                name.as_deref(),
                params,
                body,
                type_annotation,
                None,
                *arrow,
                *span,
            ),

            Expr::Member {
                object,
                property,
                span,
            } => self.infer_member(env, object, property, *span),

            Expr::ComputedMember {
                object,
                property,
                span,
            } => self.infer_computed_member(env, object, property, *span),

            Expr::Call {
                callee,
                arguments,
                keywords,
                span,
            } => self.infer_call(env, callee, arguments, keywords, *span),

            Expr::New {
                callee,
                arguments,
                span,
            } => self.infer_new(env, callee, arguments, *span),

            Expr::NewTarget { span: _ } => {
                // new.target is either undefined or a function
                Ok(self.fresh_type_var())
            }

            Expr::Unary { op, argument, span } => self.infer_unary(env, *op, argument, *span),

            Expr::Binary {
                op,
                left,
                right,
                span,
            } => self.infer_binary(env, *op, left, right, *span),

            Expr::Assign {
                op,
                left,
                right,
                span,
            } => self.infer_assign(env, *op, left, right, *span),

            Expr::Conditional {
                test,
                consequent,
                alternate,
                span,
            } => self.infer_conditional(env, test, consequent, alternate, *span),

            Expr::NullishCoalesce { left, right, span } => {
                self.infer_nullish_coalesce(env, left, right, *span)
            }

            Expr::OptionalChain { head, segments, .. } => {
                self.infer_optional_chain(env, head, segments)
            }

            Expr::Spread { span, .. } => {
                // Spread is only legal inside an array literal element
                // position or a call-argument list; the array and call
                // inference handle `Expr::Spread` directly. Reaching
                // it here means the user wrote `var x = ...y;` or
                // similar — reject with a clear diagnostic.
                Err(crate::error::TypeError::InvalidSyntax {
                    message: "spread (`...`) is only allowed in array elements, call arguments, or object spread".to_string(),
                    span: *span,
                }
                .into())
            }

            Expr::RestArray { source, span, .. } => self.infer_rest_array(env, source, *span),

            Expr::RestRow {
                source,
                excluded,
                span,
            } => self.infer_rest_row(env, source, excluded, *span),

            Expr::Sequence { expressions, span } => self.infer_sequence(env, expressions, *span),

            Expr::TemplateLiteral {
                quasis: _,
                expressions,
                span,
            } => self.infer_template_literal(env, expressions, *span),
        }
    }

    /// Infer the type of a statement.
    /// Returns the type that the statement "produces" and the updated environment.
    pub fn infer_stmt(&mut self, env: &TypeEnv, stmt: &Stmt) -> InferResult<(Type, TypeEnv)> {
        match stmt {
            Stmt::Block { body, .. } => {
                // Function declarations inside a block are hoisted within
                // the block, so we reuse the same grouping logic the
                // top-level program uses.
                let (result, _inner_env) = self.infer_stmt_list(env, body)?;
                // Block introduces a new scope, so we return the original env
                Ok((result, env.clone()))
            }

            Stmt::Empty { .. } => Ok((Type::Undefined, env.clone())),

            Stmt::Expr { expression, .. } => {
                self.note_dropped_yields(expression);
                let ty = self.infer_expr(env, expression)?;
                Ok((ty, self.after_sole_write(env, stmt)))
            }

            Stmt::Var {
                kind, declarations, ..
            } => self.infer_stmt_var(env, *kind, declarations),

            // Import and export are handled at the module level, not during inference
            // For now, we just skip them (module system is not yet implemented)
            Stmt::Import { .. } => {
                // TODO: Implement module resolution and import type bindings
                Ok((Type::Undefined, env.clone()))
            }

            Stmt::Export { declaration, span } => {
                // Desugar to the underlying declaration and infer that, so
                // `export var x = 1;` and `export function f() {}` end up
                // in the env exactly like their un-exported counterparts.
                // The module resolver reads the final env back out.
                let _ = span;
                match declaration {
                    ExportDecl::Var {
                        kind,
                        declarations,
                        span,
                    } => self.infer_stmt(
                        env,
                        &Stmt::Var {
                            kind: *kind,
                            declarations: declarations.clone(),
                            span: *span,
                        },
                    ),
                    ExportDecl::Function {
                        name,
                        params,
                        body,
                        type_annotation,
                        name_span,
                        span,
                    } => self.infer_stmt(
                        env,
                        &Stmt::FunctionDecl {
                            name: name.clone(),
                            params: params.clone(),
                            body: body.clone(),
                            type_annotation: type_annotation.clone(),
                            return_type_ast: None,
                            name_span: *name_span,
                            span: *span,
                        },
                    ),
                    ExportDecl::From { .. } => {
                        // Re-exports introduce no local bindings; the
                        // resolver merges the target module's schemes
                        // directly into this module's exports table.
                        Ok((Type::Undefined, env.clone()))
                    }
                    ExportDecl::List {
                        specifiers,
                        span: _,
                    } => {
                        // `export { a, b as c };` doesn't change types — the
                        // resolver reads the exported names from a separate
                        // table built by `modules::collect_exports`. All we
                        // do here is verify each `local` is in fact declared,
                        // so a typo doesn't survive until import time.
                        for spec in specifiers {
                            if env.lookup(&spec.local).is_none() {
                                return Err(IntyError::from(TypeError::Module {
                                    message: format!(
                                        "exported name `{}` is not declared in this module",
                                        spec.local
                                    ),
                                    span: spec.span,
                                }));
                            }
                        }
                        Ok((Type::Undefined, env.clone()))
                    }
                    ExportDecl::Default { value, span } => {
                        // `export default function f() { … }` is two bindings:
                        // a function declaration `f` and an alias `default = f`.
                        // Other RHS forms desugar to `const default = <value>;`.
                        if let Expr::Function {
                            name: Some(fn_name),
                            params,
                            body,
                            type_annotation,
                            arrow: _,
                            span: f_span,
                        } = value
                        {
                            let (_, env_after_fn) = self.infer_stmt(
                                env,
                                &Stmt::FunctionDecl {
                                    name: fn_name.clone(),
                                    params: params.clone(),
                                    body: body.clone(),
                                    type_annotation: type_annotation.clone(),
                                    return_type_ast: None,
                                    name_span: None,
                                    span: *f_span,
                                },
                            )?;
                            let scheme = env_after_fn
                                .lookup(fn_name)
                                .cloned()
                                .expect("function decl should bind its name");
                            Ok((
                                Type::Undefined,
                                env_after_fn.extend("default".to_string(), scheme),
                            ))
                        } else {
                            self.infer_stmt(
                                env,
                                &Stmt::Var {
                                    kind: VarKind::Const,
                                    declarations: vec![VarDeclarator {
                                        name: "default".to_string(),
                                        init: Some(value.clone()),
                                        type_annotation: None,
                                        type_ast: None,
                                        kind: VarKind::Const,
                                        span: *span,
                                    }],
                                    span: *span,
                                },
                            )
                        }
                    }
                }
            }

            Stmt::If {
                test,
                consequent,
                alternate,
                span,
            } => self.infer_stmt_if(env, test, consequent, alternate, *span),

            Stmt::While { test, body, .. } => self.infer_stmt_while(env, test, body),

            Stmt::DoWhile { body, test, .. } => self.infer_stmt_do_while(env, body, test),

            Stmt::For {
                init,
                test,
                update,
                body,
                ..
            } => self.infer_stmt_for(env, init, test, update, body),

            Stmt::ForIn {
                left,
                right,
                body,
                span,
            } => self.infer_stmt_for_in(env, left, right, body, *span),

            Stmt::ForOf {
                left,
                right,
                body,
                span,
            } => self.infer_stmt_for_of(env, left, right, body, *span),

            Stmt::Break { .. } | Stmt::Continue { .. } => Ok((Type::Undefined, env.clone())),

            Stmt::Return { argument, span: _ } => {
                let expected = self.return_expected_stack.last().cloned().flatten();
                let ret_type = match (argument, expected) {
                    (Some(expr), Some(expected)) => {
                        self.check_expr(env, expr, &expected)?;
                        expected
                    }
                    (Some(expr), None) => self.infer_expr(env, expr)?,
                    (None, _) => Type::Undefined,
                };
                // Contribute to the enclosing function's return type. The
                // function body's *completion* value is no longer used as
                // the implicit return (a trailing bare expression statement
                // must not leak its value), so explicit returns are
                // collected here instead. Returns outside any function
                // (top-level) find no frame and are ignored.
                if let Some(frame) = self.return_value_stack.last_mut() {
                    frame.push(ret_type);
                }
                // A `return` never completes normally, so as a statement it
                // has the bottom type. Its *value* already went to the
                // function's return frame above; also yielding it here made
                // `if (c) return 0; else return f(n - 1);` join the literal
                // `0` with `f`'s return variable and pin that to the
                // singleton `0` (the collected returns are widened).
                Ok((Type::never(), env.clone()))
            }

            Stmt::Throw { argument, .. } => {
                let thrown = self.infer_expr(env, argument)?;
                // What is caught is converted to a string freely (`${e}`,
                // `String(e)`): see `ClassName::Stringable`.
                self.require_stringable(&thrown, argument.span())?;
                // throw doesn't really have a type, but we use Undefined
                Ok((Type::Undefined, env.clone()))
            }

            Stmt::Try {
                block,
                handler,
                finalizer,
                span: _,
            } => self.infer_stmt_try(env, block, handler, finalizer),

            Stmt::Switch {
                discriminant,
                cases,
                span,
            } => self.infer_stmt_switch(env, discriminant, cases, *span),

            // `break L` completes the labeled statement normally, from
            // wherever in its body it is: what follows can't rely on the
            // body's own completion (its early-exit narrowings).
            Stmt::Labeled { label, body, .. } => {
                let (ty, after) = self.infer_stmt(env, body)?;
                if features::control::breaks_to(body, label) {
                    Ok((ty, env.clone()))
                } else {
                    Ok((ty, after))
                }
            }

            Stmt::FunctionDecl {
                name,
                params,
                body,
                type_annotation,
                return_type_ast,
                name_span,
                span,
            } => self.infer_stmt_function_decl(
                env,
                name,
                params,
                body,
                type_annotation,
                return_type_ast.as_ref(),
                *name_span,
                *span,
            ),
        }
    }
}

/// The identifiers in a type annotation's source text that can be type
/// references: a word followed by `:` (or `?:`) is a field or parameter
/// name, not a type.
fn type_body_idents(body: &str) -> impl Iterator<Item = &str> {
    let is_word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
    let mut out = Vec::new();
    let mut rest = body;
    let mut offset = 0;
    while let Some(start) = rest.find(|c: char| c.is_alphabetic() || c == '_' || c == '$') {
        let word_len = rest[start..]
            .find(|c: char| !is_word(c))
            .unwrap_or(rest.len() - start);
        let word = &body[offset + start..offset + start + word_len];
        let after = rest[start + word_len..].trim_start();
        let after = after.strip_prefix('?').unwrap_or(after).trim_start();
        if !after.starts_with(':') {
            out.push(word);
        }
        offset += start + word_len;
        rest = &body[offset..];
    }
    out.into_iter()
}
