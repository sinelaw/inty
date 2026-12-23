//! File-based module resolution for ES6 `import` / `export` statements.
//!
//! Walks the program's AST, resolves every `import "./path.js"` relative to
//! the importing file's directory, loads the target, recursively resolves
//! its imports, runs inference on it, and merges the **exported** bindings
//! into the environment that the main program is then checked against.
//! Cycles are rejected with an error rather than silently ignored.
//!
//! Visibility is driven by an explicit per-module exports table whose
//! entries are produced by `compute_export_table`. For local declarations
//! (`export var/const/function/default/{ … }`) the entry points back at a
//! local binding by name; for re-exports (`export { … } from`,
//! `export * from`, `export * as ns from`) the target module is loaded
//! and the resulting scheme is stored *inline* in the entry, so the
//! importer never has to know whether a name came from this module or
//! transitively. Either way the resolver only ever looks at the exports
//! table — unexported top-level bindings are unreachable.
//!
//! Supported surface today:
//! - `import "./foo.js";`              (side-effect — binds nothing)
//! - `import { a, b as c } from "./foo.js";`
//! - `import name from "./foo.js";`    (default)
//! - `import * as ns from "./foo.js";` (namespace, as `Type::Module`)
//! - `import name, { a } from "./foo.js";`
//! - `import name, * as ns from "./foo.js";`
//! - `export var/let/const/function …;`
//! - `export default …;`               (expression or named function)
//! - `export { a, b as c };`           (export list, optionally renamed)
//! - `export { a, b as c } from "./foo.js";`
//! - `export * from "./foo.js";`       (excludes default, per ESM spec)
//! - `export * as ns from "./foo.js";`
//! - `/** import type { T, U as V } from "./foo.js" */` (types only)
//!
//! A module is checked in the environment of the run's libraries (its
//! entry's project's) and its own imports, never its importer's: an ES
//! module's scope is its own. So is its scope of type names (see
//! [`TypeScopes`]).
//!
//! ## Known limitations / future work
//!
//! See `modules.md` for the full design plan. The pieces this module
//! still has to grow:
//!
//! - **Bare specifiers (modules.md §6).** `import _ from "lodash";`
//!   currently fails at `resolve_path` because the resolver only knows
//!   how to treat `source` as a file path. A registry mapping bare
//!   specifier → resolved path would slot in at the top of `resolve_path`.
//! - **Dynamic `import()` (§7).** No `Expr::DynamicImport` variant; the
//!   plan is to require a string-literal argument and return
//!   `Promise<Type::Module>` so the existing module machinery is reused.
//! - **Import attributes (§8).** `import data from "./d.json" with
//!   { type: "json" };` would need an attributes field on `Stmt::Import`
//!   and a JSON branch in `load_module` that infers the file as a closed
//!   object literal under the default export.
//! - **Cross-module type-class instances (§9).** Today instances live in
//!   a process-global table. If a user module ever exports an instance,
//!   `Type::Module` is the obvious carrier — add an `instances` field to
//!   `ModuleType` and merge at import time, with conflicts at the merge
//!   point as an error.
//!
//! ## Known rough edges in the current implementation
//!
//! - **Re-export error spans are imprecise.** When `compute_export_table`
//!   loads a target via `load_module` and that load fails (e.g. the
//!   target re-exports a name that doesn't exist further down the chain),
//!   the error bubbles up with whichever span the inner failure carried,
//!   not the span of the `export … from` clause that caused the load.
//!   The diagnostic *message* still names the offending module, so users
//!   can find the bug, but the highlighted source location can be a few
//!   files away from the actual `from` clause. Wrapping inner errors in
//!   a "while resolving export … from `…`" frame would tighten this.
//! - **Module-field assignment is silently allowed.** `Type::Module`
//!   has no field-assignment rule, but a `ns.foo = bar` expression
//!   currently goes through `infer_member`/assignment without being
//!   rejected by an explicit module-immutability check. The right home
//!   for that check is `infer_assign` for `Expr::Member` whose object
//!   resolves to `Type::Module(_)`. Today the gap is benign because
//!   `Type::Module` doesn't unify with anything the assignment RHS would
//!   produce, but it should fail with a clear "cannot assign to module
//!   export" error rather than a unification mismatch.

use crate::fxhash::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use crate::ast::{ExportDecl, ExportFromKind, Expr, ImportSpecifier, Program, Stmt};
use crate::error::IntyError;
use crate::infer::{ambiguous_type, AliasDef, InferState, TypeEnv};
use crate::types::{ModuleType, Type, TypeScheme};

/// One entry of a module's export table.
#[derive(Debug, Clone)]
pub struct ExportEntry {
    /// The name an importer would write.
    pub exported: String,
    /// What the entry points at — either a local binding by name, or a
    /// scheme already extracted from another module (used for re-exports).
    pub binding: ExportBinding,
}

/// What an export entry points at.
#[derive(Debug, Clone)]
pub enum ExportBinding {
    /// Name of a local binding in the same module's `TypeEnv`.
    Local(String),
    /// Scheme already extracted from somewhere else (re-export target).
    Inline(TypeScheme),
}

/// A module's exports — order follows source order; the resolver looks
/// up by name and the first match wins.
pub type ExportTable = Vec<ExportEntry>;

/// The type names of each module (`/** type T = … */`, its classes), and
/// the scope of them a module is checked with.
///
/// What a type name in a module means depends on that module and those it
/// imports alone. It is, in order:
///
/// 1. what the module declares itself, or imports by name (`/** import
///    type { T } from "./m.js" */`);
/// 2. the class an import binds to that name (`import { T }`, `import { C
///    as T }`, `import T`), through whatever re-exports it;
/// 3. what a module it imports values of, or all of (`import "./m.js"`),
///    declares or re-exports;
/// 4. what a library declares (`--lib`, `inty.json`, the standard one).
///
/// Where one step finds several declarations, the name is ambiguous there,
/// and naming it an error: none is picked.
#[derive(Debug, Default)]
pub struct TypeScopes {
    /// The libraries' types, for the project being checked; `None` until
    /// the first module is.
    libs: Option<HashMap<String, AliasDef>>,
    /// The types known before any project's libraries.
    global: Option<HashMap<String, AliasDef>>,
    /// Every type the run's modules declare.
    declared: Vec<DeclaredType>,
    /// What each module of the run links its importers to.
    modules: HashMap<PathBuf, ModuleLinks>,
    /// What the names the module being checked imports are.
    imports: Imports,
}

/// A binding, as its module and its name there: what an export, however
/// many modules re-export it, is of (ECMAScript's `ResolveExport`).
type Origin = (PathBuf, String);

/// The name of a module's `export default` binding, and of its namespace,
/// in an [`Origin`] (neither is an identifier).
const DEFAULT_EXPORT: &str = "*default*";
const NAMESPACE: &str = "*namespace*";

/// What a module links its importers to.
#[derive(Debug, Default)]
struct ModuleLinks {
    /// The types it declares, and re-exports.
    offered: Vec<(String, TypeRef)>,
    /// Its bindings that are classes.
    classes: HashMap<String, TypeRef>,
    /// The binding each of its exports is of.
    exports: HashMap<String, Origin>,
    /// The names it doesn't export because two `export *` give them
    /// different bindings, and the modules those are from.
    conflicts: HashMap<String, Vec<String>>,
    /// A module it re-exports failed (which was reported), so it may
    /// export names that aren't known.
    incomplete: bool,
}

/// What a module's imports bind.
#[derive(Debug, Default)]
struct Imports {
    modules: Vec<PathBuf>,
    /// The binding each imported name is of; `None` when that isn't known
    /// (which was reported).
    names: HashMap<String, Option<Origin>>,
    /// The types imported by name.
    types: HashMap<String, AliasDef>,
}

/// A declared type: its place in `TypeScopes::declared`.
type TypeRef = usize;

/// A type a module declares.
#[derive(Debug)]
struct DeclaredType {
    module: String,
    def: AliasDef,
}

impl TypeScopes {
    /// What a name that several modules may give is, or `None` for none.
    fn one_of(&self, found: &[TypeRef]) -> Option<AliasDef> {
        let mut def = self.declared[*found.first()?].def.clone();
        if found.len() > 1 {
            let modules = found.iter().map(|t| self.declared[*t].module.clone());
            def.ambiguous = Some(std::sync::Arc::new(modules.collect()));
        }
        Some(def)
    }

    /// The class the binding `origin` is.
    fn class(&self, (module, name): &Origin) -> Option<&TypeRef> {
        self.modules.get(module)?.classes.get(name)
    }

    /// The types the module at `path` gives as `name`: the class it
    /// exports so, or else those it declares or re-exports (several being
    /// ambiguous).
    fn types_of(&self, path: &Path, name: &str) -> Vec<TypeRef> {
        let Some(links) = self.modules.get(path) else {
            return Vec::new();
        };
        if let Some(class) = links.exports.get(name).and_then(|o| self.class(o)) {
            return vec![*class];
        }
        let mut found = Vec::new();
        for (_, ty) in links.offered.iter().filter(|(n, _)| n == name) {
            if !found.contains(ty) {
                found.push(*ty);
            }
        }
        found
    }

    /// The scope of type names of a module with the imports `imports`.
    fn scope(&self, imports: &Imports) -> HashMap<String, AliasDef> {
        // 4.
        let mut scope = self.libs.clone().unwrap_or_default();
        // 3.
        let mut offered: HashMap<&str, Vec<TypeRef>> = HashMap::default();
        for links in imports.modules.iter().filter_map(|m| self.modules.get(m)) {
            for (name, ty) in &links.offered {
                let found = offered.entry(name).or_default();
                if !found.contains(ty) {
                    found.push(*ty);
                }
            }
        }
        for (name, found) in offered {
            if let Some(def) = self.one_of(&found) {
                scope.insert(name.to_string(), def);
            }
        }
        // 2. (One not known may be a class: not what another step has.)
        for (name, origin) in &imports.names {
            let def = match origin {
                Some(origin) => self.class(origin).and_then(|c| self.one_of(&[*c])),
                None => Some(AliasDef::unknown()),
            };
            if let Some(def) = def {
                scope.insert(name.clone(), def);
            }
        }
        // 1. (Its own declarations are added as it is checked.)
        scope.extend(imports.types.iter().map(|(n, d)| (n.clone(), d.clone())));
        scope
    }
}

/// Start a run's type scopes from the types known now, the first time.
fn note_global_types(state: &mut InferState) {
    if state.type_scopes.global.is_none() {
        state.type_scopes.global = Some(state.type_aliases.clone());
        state.type_scopes.libs = state.type_scopes.global.clone();
    }
}

/// The names of `program`'s classes declared at its top level. (One in a
/// function or a block is that scope's.)
pub(crate) fn top_level_classes(program: &Program) -> Vec<&String> {
    let class = |name, span| {
        (program.class_brands.contains(name) && program.class_decls.contains(span)).then_some(name)
    };
    program
        .statements
        .iter()
        .filter_map(|s| match s {
            Stmt::FunctionDecl { name, span, .. }
            | Stmt::Export {
                declaration: ExportDecl::Function { name, span, .. },
                ..
            } => class(name, span),
            Stmt::Export {
                declaration:
                    ExportDecl::Default {
                        value:
                            Expr::Function {
                                name: Some(name),
                                span,
                                ..
                            },
                        ..
                    },
                ..
            } => class(name, span),
            _ => None,
        })
        .collect()
}

/// Record the types `program`, the module at `module` (just checked),
/// declares.
fn declare_module_types(state: &mut InferState, module: &Path, shown: &str, program: &Program) {
    if state.type_scopes.modules.contains_key(module) {
        return;
    }
    let classes = top_level_classes(program);
    let mut names: Vec<&String> = program.type_aliases.iter().map(|a| &a.name).collect();
    for class in &classes {
        if !names.contains(class) {
            names.push(class);
        }
    }
    let mut links = ModuleLinks::default();
    for name in names {
        let Some(def) = state.type_aliases.get(name).cloned() else {
            continue;
        };
        let ty: TypeRef = state.type_scopes.declared.len();
        if def.class && classes.contains(&name) {
            links.classes.insert(name.clone(), ty);
        }
        links.offered.push((name.clone(), ty));
        state.type_scopes.declared.push(DeclaredType {
            module: shown.to_string(),
            def,
        });
    }
    state
        .type_scopes
        .modules
        .insert(module.to_path_buf(), links);
}

/// Resolve an export entry to a concrete scheme. Returns `None` only if
/// `Local(name)` doesn't exist in `module_env`, which is a programmer
/// error in the module itself (caught by inference's List validation).
fn export_scheme(entry: &ExportEntry, module_env: &TypeEnv) -> Option<TypeScheme> {
    match &entry.binding {
        ExportBinding::Local(name) => module_env.lookup(name).cloned(),
        ExportBinding::Inline(s) => Some(s.clone()),
    }
}

/// Build a `Type::Module` from a fully-resolved (env, exports) pair. Used
/// for `import * as ns` and for `export * as ns from`.
fn build_namespace_type(
    source_id: String,
    module_env: &TypeEnv,
    exports: &ExportTable,
    err_span: crate::span::Span,
    err_source: &str,
) -> Result<Type, IntyError> {
    let mut export_schemes: Vec<(String, TypeScheme)> = Vec::new();
    for entry in exports {
        let scheme = export_scheme(entry, module_env).ok_or_else(|| {
            IntyError::from(crate::error::TypeError::Module {
                message: format!(
                    "module {:?} declares export {:?} but its local binding is missing",
                    err_source, entry.exported
                ),
                span: err_span,
            })
        })?;
        export_schemes.push((entry.exported.clone(), scheme));
    }
    // One shared namespace representation across frontends.
    Ok(Type::Module(ModuleType::from_exports(
        source_id,
        export_schemes,
    )))
}

/// Open the module `source` names for an import or re-export (`what`) in
/// the module at `base_dir`: its path, environment and exports. `None` if
/// it can't be, which is reported, once for a module that fails: its
/// importers go on without it, rather than each checking it again.
fn open_module(
    state: &mut InferState,
    libs: &TypeEnv,
    base_dir: &Path,
    (what, source, span): (&str, &str, crate::span::Span),
    visiting: &mut HashSet<PathBuf>,
) -> Option<(PathBuf, TypeEnv, ExportTable)> {
    let message = match resolve_path(base_dir, source) {
        Err(msg) => format!("cannot resolve {what} {source:?}: {msg}"),
        Ok(path) if visiting.contains(&path) => {
            format!(
                "circular {what} involving {}: a module is checked after those it imports, \
                 whether values or types. Move what both use to a module of its own",
                path.display()
            )
        }
        Ok(path) => {
            let (env, exports) = load_imported(state, libs.clone(), &path, visiting)?;
            return Some((path, env, exports));
        }
    };
    state.push_error(crate::error::TypeError::Module { message, span }.into());
    None
}

/// The error for a name `source` (the module at `path`) doesn't export:
/// `None` when it may, a module it re-exports having failed.
fn no_export(
    state: &InferState,
    path: &Path,
    source: &str,
    name: &str,
    span: crate::span::Span,
) -> Option<IntyError> {
    let links = state.type_scopes.modules.get(path);
    if links.is_some_and(|l| l.incomplete) {
        return None;
    }
    let message = match links.and_then(|l| l.conflicts.get(name)) {
        Some(from) => format!(
            "module {source:?} doesn't export {name:?}: its `export *`s of {} give it \
             different ones",
            from.join(" and ")
        ),
        None if name == "default" => format!("module {source:?} has no default export"),
        None => format!("module {source:?} has no export named {name:?}"),
    };
    Some(crate::error::TypeError::Module { message, span }.into())
}

/// Build the exports table of the module at `module`, just checked
/// (`module_env`), and record what each export is of. As ECMAScript
/// resolves them: what the module exports by name, its own or another's,
/// wins over what an `export *` gives, and two `export *` that give one
/// name different bindings give neither.
fn compute_export_table(
    state: &mut InferState,
    module: &Path,
    libs: &TypeEnv,
    program: &Program,
    module_env: &TypeEnv,
    base_dir: &Path,
    visiting: &mut HashSet<PathBuf>,
) -> ExportTable {
    let imports = std::mem::take(&mut state.type_scopes.imports);
    // What a name of this module is a binding of: an import's is the
    // exporting module's.
    let origin_of = |name: &str| match imports.names.get(name) {
        Some(imported) => imported.clone(),
        None => Some((module.to_path_buf(), name.to_string())),
    };
    let mut out = ExportTable::new();
    // Each export's origin, `None` when it isn't known, and whether it is
    // re-exported.
    let mut origins: Vec<(String, Option<Origin>, bool)> = Vec::new();
    let mut default_class = None;
    let mut incomplete = false;
    let mut stars = Vec::new();
    let local = |out: &mut ExportTable, origins: &mut Vec<_>, exported: &str, name: &str| {
        out.push(ExportEntry {
            exported: exported.to_string(),
            binding: ExportBinding::Local(name.to_string()),
        });
        let from_import = imports.names.contains_key(name);
        origins.push((exported.to_string(), origin_of(name), from_import));
    };
    for stmt in &program.statements {
        let Stmt::Export { declaration, .. } = stmt else {
            continue;
        };
        match declaration {
            ExportDecl::Var { declarations, .. } => {
                for d in declarations {
                    if !d.name.starts_with("$destr$") {
                        local(&mut out, &mut origins, &d.name, &d.name);
                    }
                }
            }
            ExportDecl::Function { name, .. } => local(&mut out, &mut origins, name, name),
            ExportDecl::List { specifiers, .. } => {
                for s in specifiers {
                    local(&mut out, &mut origins, &s.exported, &s.local);
                }
            }
            ExportDecl::Default { value, .. } => {
                let name = match value {
                    Expr::Function { name: Some(n), .. } => n.as_str(),
                    _ => "default",
                };
                // (One whose expression failed, which was reported, is
                // bound to nothing.)
                let binding = match module_env.lookup(name) {
                    Some(_) => ExportBinding::Local(name.to_string()),
                    None => ExportBinding::Inline(error_scheme()),
                };
                out.push(ExportEntry {
                    exported: "default".to_string(),
                    binding,
                });
                let origin = (module.to_path_buf(), DEFAULT_EXPORT.to_string());
                origins.push(("default".to_string(), Some(origin), false));
                // A binding of its own, of the class the expression names.
                default_class = match value {
                    Expr::Function { name: Some(n), .. } | Expr::Ident { name: n, .. } => {
                        origin_of(n)
                    }
                    _ => None,
                };
            }
            ExportDecl::From { kind, source, span } => {
                let target = open_module(
                    state,
                    libs,
                    base_dir,
                    ("re-export", source, *span),
                    visiting,
                );
                match (kind, target) {
                    (ExportFromKind::Named(specs), target) => {
                        for spec in specs {
                            let found = target.as_ref().and_then(|(path, env, exports)| {
                                let entry = exports.iter().find(|e| e.exported == spec.local);
                                let scheme = entry.and_then(|e| export_scheme(e, env));
                                if scheme.is_none() {
                                    if let Some(e) =
                                        no_export(state, path, source, &spec.local, spec.span)
                                    {
                                        state.push_error(e);
                                    }
                                }
                                let links = state.type_scopes.modules.get(path);
                                let origin =
                                    links.and_then(|l| l.exports.get(&spec.local)).cloned();
                                scheme.map(|s| (s, origin))
                            });
                            let (scheme, origin) = found.unwrap_or_else(|| (error_scheme(), None));
                            out.push(ExportEntry {
                                exported: spec.exported.clone(),
                                binding: ExportBinding::Inline(scheme),
                            });
                            origins.push((spec.exported.clone(), origin, true));
                        }
                    }
                    (ExportFromKind::AllAs(name), target) => {
                        let origin = target
                            .as_ref()
                            .map(|(path, ..)| (path.clone(), NAMESPACE.to_string()));
                        out.push(ExportEntry {
                            exported: name.clone(),
                            binding: ExportBinding::Inline(namespace_scheme(
                                state, target, *span, source,
                            )),
                        });
                        origins.push((name.clone(), origin, true));
                    }
                    (ExportFromKind::All, Some(target)) => stars.push(target),
                    (ExportFromKind::All, None) => incomplete = true,
                }
            }
        }
    }

    // `export *`: the named exports (not the default) this module doesn't
    // export by name.
    let mut starred: Vec<(String, Vec<Origin>, TypeScheme)> = Vec::new();
    let mut conflicts: HashMap<String, Vec<String>> = HashMap::default();
    let by_name = |name: &str| name == "default" || origins.iter().any(|(n, ..)| n == name);
    let shown = |path: &Path| match path.file_name() {
        Some(file) => file.to_string_lossy().into_owned(),
        None => path.display().to_string(),
    };
    for (path, env, exports) in &stars {
        let links = state.type_scopes.modules.get(path);
        incomplete |= links.is_none_or(|l| l.incomplete);
        for (name, from) in links.iter().flat_map(|l| &l.conflicts) {
            if !by_name(name) {
                conflicts
                    .entry(name.clone())
                    .or_default()
                    .extend(from.clone());
            }
        }
        for entry in exports.iter().filter(|e| !by_name(&e.exported)) {
            let name = &entry.exported;
            let scheme = export_scheme(entry, env).unwrap_or_else(error_scheme);
            // (One not known is as if its own there.)
            let origin = links
                .and_then(|l| l.exports.get(name).cloned())
                .unwrap_or_else(|| (path.clone(), name.clone()));
            match starred.iter_mut().find(|(n, ..)| n == name) {
                Some((_, found, _)) if !found.contains(&origin) => found.push(origin),
                Some(_) => {}
                None => starred.push((name.clone(), vec![origin], scheme)),
            }
        }
    }
    for (name, found, scheme) in starred {
        match found.as_slice() {
            [origin] if !conflicts.contains_key(&name) => {
                out.push(ExportEntry {
                    exported: name.clone(),
                    binding: ExportBinding::Inline(scheme),
                });
                origins.push((name, Some(origin.clone()), true));
            }
            _ => conflicts
                .entry(name)
                .or_default()
                .extend(found.iter().map(|(path, _)| shown(path))),
        }
    }

    // The types it gives its importers: its own, the classes among the
    // bindings it re-exports, and, unless it has one of the name, those of
    // the modules it re-exports all of.
    let scopes = &mut state.type_scopes;
    let default_class = default_class.and_then(|o| scopes.class(&o).cloned());
    let mut types: Vec<(String, TypeRef)> = origins
        .iter()
        .filter(|(.., reexported)| *reexported)
        .filter_map(|(name, origin, _)| {
            let class = scopes.class(origin.as_ref()?)?;
            Some((name.clone(), *class))
        })
        .collect();
    let own = scopes.modules.get(module).map(|l| l.offered.clone());
    let own = own.unwrap_or_default();
    for (path, ..) in &stars {
        for (name, ty) in scopes.modules.get(path).iter().flat_map(|l| &l.offered) {
            let has = own.iter().any(|(n, _)| n == name);
            if !has && !types.contains(&(name.clone(), *ty)) {
                types.push((name.clone(), *ty));
            }
        }
    }
    let links = scopes.modules.entry(module.to_path_buf()).or_default();
    links.offered.extend(types);
    links
        .classes
        .extend(default_class.map(|c| (DEFAULT_EXPORT.to_string(), c)));
    links.exports = origins
        .into_iter()
        .filter_map(|(name, origin, _)| Some((name, origin?)))
        .collect();
    links.conflicts = conflicts;
    links.incomplete = incomplete;
    out
}

/// The type of the namespace of a module opened (`open_module`): `Error`
/// for one that failed, or whose exports aren't all known.
fn namespace_scheme(
    state: &mut InferState,
    target: Option<(PathBuf, TypeEnv, ExportTable)>,
    span: crate::span::Span,
    source: &str,
) -> TypeScheme {
    let Some((path, env, exports)) = target else {
        return error_scheme();
    };
    let links = state.type_scopes.modules.get(&path);
    if links.is_some_and(|l| l.incomplete) {
        return error_scheme();
    }
    let name = path.to_string_lossy().into_owned();
    match build_namespace_type(name, &env, &exports, span, source) {
        Ok(ty) => TypeScheme::mono(ty),
        Err(e) => {
            state.push_error(e);
            error_scheme()
        }
    }
}

/// What is left of checking the entry program at `path`, once inferred in
/// the environment `frontends::program_env` made of `base` (`module_env`
/// is what that left): the modules it re-exports are checked. (What
/// `load_module` does for a module.)
pub fn finish_entry(
    state: &mut InferState,
    base: TypeEnv,
    program: &Program,
    module_env: &TypeEnv,
    path: &Path,
) {
    let libs = with_project_libs(state, base, path);
    let module = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    let base_dir = path.parent().unwrap_or_else(|| Path::new("."));
    let mut visiting = HashSet::default();
    visiting.insert(module.clone());
    compute_export_table(
        state,
        &module,
        &libs,
        program,
        module_env,
        base_dir,
        &mut visiting,
    );
}

/// Resolve every `import` in `program` relative to `base_dir`, merge the
/// resulting bindings into `env`, and return the extended environment.
///
/// `state` is threaded through so type variable IDs remain unique across
/// every module checked by this call. `visiting` is the set of canonicalised
/// paths currently being resolved, used for cycle detection; top-level
/// callers pass an empty set.
///
/// An import that fails (a path that doesn't resolve, a cycle, a module
/// that doesn't check, a name it doesn't export) is reported in
/// `state.errors`, and what it would have bound is typed `Error`, which
/// propagates silently: the importer is still checked, as a statement
/// that fails doesn't stop the statements after it.
pub fn resolve_imports(
    state: &mut InferState,
    env: TypeEnv,
    program: &Program,
    base_dir: &Path,
    visiting: &mut HashSet<PathBuf>,
) -> TypeEnv {
    note_global_types(state);
    // What each module imported is checked in: this one's libraries, and
    // none of what this one imports.
    let libs = env;
    let mut env = libs.clone();
    let mut imports = Imports::default();
    for stmt in &program.statements {
        if let Stmt::Import {
            specifiers,
            source,
            span,
        } = stmt
        {
            let opened = open_module(state, &libs, base_dir, ("import", source, *span), visiting);
            let Some((resolved_path, module_env, exports)) = opened else {
                for spec in specifiers {
                    env = env.extend(spec_local(spec).clone(), error_scheme());
                    imports.names.insert(spec_local(spec).clone(), None);
                }
                continue;
            };
            // (`import "./m.js"` binds nothing.)
            imports.modules.push(resolved_path.clone());
            for spec in specifiers {
                let (imported, at) = match spec {
                    ImportSpecifier::Named { imported, .. } => (Some(imported.as_str()), *span),
                    ImportSpecifier::Default { span, .. } => (Some("default"), *span),
                    ImportSpecifier::Namespace { span, .. } => (None, *span),
                };
                let local = spec_local(spec).clone();
                let links = state.type_scopes.modules.get(&resolved_path);
                let origin = match imported {
                    Some(name) => links.and_then(|l| l.exports.get(name)).cloned(),
                    None => Some((resolved_path.clone(), NAMESPACE.to_string())),
                };
                imports.names.insert(local.clone(), origin);
                let entry = imported.and_then(|n| exports.iter().find(|e| e.exported == n));
                let scheme = match imported {
                    None => {
                        let module = (resolved_path.clone(), module_env.clone(), exports.clone());
                        namespace_scheme(state, Some(module), at, source)
                    }
                    Some(name) => match entry.and_then(|e| export_scheme(e, &module_env)) {
                        Some(scheme) => scheme,
                        None => {
                            if let Some(e) = no_export(state, &resolved_path, source, name, at) {
                                state.push_error(e);
                            }
                            error_scheme()
                        }
                    },
                };
                // A binding the module declares without a value (an
                // external class) is one in the importer too: a class
                // there may extend it (see `Binding::ambient`).
                let exported = entry.and_then(|e| match &e.binding {
                    ExportBinding::Local(local) => module_env.lookup_binding(local),
                    ExportBinding::Inline(_) => None,
                });
                let (ambient, extendable) =
                    exported.map_or((false, false), |b| (b.ambient, b.extendable));
                env = env.extend(local.clone(), scheme);
                if ambient {
                    env = env.mark_ambient_name(&local);
                }
                if extendable {
                    env = env.mark_extendable_name(&local);
                }
            }
        }
    }
    import_types(state, &libs, program, base_dir, visiting, &mut imports);
    state.type_aliases = state.type_scopes.scope(&imports);
    state.type_scopes.imports = imports;
    env
}

/// Resolve `program`'s `/** import type { T } from "./m.js" */`s into
/// `imports`. The modules are checked as those it imports values of are;
/// a name that can't be resolved is an error, and an unknown type.
fn import_types(
    state: &mut InferState,
    libs: &TypeEnv,
    program: &Program,
    base_dir: &Path,
    visiting: &mut HashSet<PathBuf>,
    imports: &mut Imports,
) {
    let classes = top_level_classes(program);
    let mut types = HashMap::default();
    // What each name is imported as: a class a value import binds, a type.
    let mut bound: HashMap<&str, Vec<TypeRef>> = HashMap::default();
    for (name, origin) in &imports.names {
        if let Some(class) = origin.as_ref().and_then(|o| state.type_scopes.class(o)) {
            bound.insert(name, vec![*class]);
        }
    }
    for import in &program.type_imports {
        let source = import.source.as_str();
        let request = ("type import", source, import.span);
        let opened = open_module(state, libs, base_dir, request, visiting);
        for name in &import.names {
            let (imported, local) = (name.imported.as_str(), name.local.as_str());
            let scopes = &state.type_scopes;
            let found = match &opened {
                Some((path, ..)) => scopes.types_of(path, imported),
                None => Vec::new(),
            };
            // The module, or one it re-exports, failed: reported.
            let failed = opened.as_ref().is_none_or(|(path, ..)| {
                let links = scopes.modules.get(path);
                links.is_none_or(|l| l.incomplete)
            });
            let def = scopes.one_of(&found);
            let own = program.type_aliases.iter().any(|a| a.name == local)
                || classes.iter().any(|c| *c == local);
            let problem = if own {
                Some(format!(
                    "type '{local}' is imported, and declared in this module too: import it \
                     under another name (`{imported} as …`)"
                ))
            } else if let Some(def) = &def {
                match (&def.ambiguous, bound.get(local)) {
                    (Some(modules), _) => Some(ambiguous_type(imported, modules)),
                    (None, Some(other)) if *other != found => Some(format!(
                        "two types are imported as '{local}': import one under another name \
                         (`{imported} as …`)"
                    )),
                    _ => None,
                }
            } else if failed {
                None
            } else {
                Some(format!("module {source:?} has no type named '{imported}'"))
            };
            let def = match (def, &problem) {
                (Some(def), None) => def,
                _ => AliasDef::unknown(),
            };
            if let Some(message) = problem {
                let span = name.span;
                state.push_error(crate::error::TypeError::Module { message, span }.into());
            }
            if !found.is_empty() {
                bound.insert(local, found);
            }
            types.insert(local.to_string(), def);
        }
    }
    drop(bound);
    imports.types = types;
}

/// The local name an import specifier binds.
fn spec_local(spec: &ImportSpecifier) -> &String {
    match spec {
        ImportSpecifier::Named { local, .. }
        | ImportSpecifier::Default { local, .. }
        | ImportSpecifier::Namespace { local, .. } => local,
    }
}

/// What a failed import binds: `Error`, which propagates silently.
fn error_scheme() -> TypeScheme {
    TypeScheme::mono(Type::Error)
}

/// Parse and type-check a single module file from disk, returning the
/// inferred environment and the effective export table.
///
/// This is the public entry point downstream consumers use when they
/// need both halves of a checked module (typically to render a `.d.js`
/// declarations file via [`crate::declarations::emit_declarations`]),
/// so its schemes are written out (`written_out`), not graphs through
/// the state's substitution as importers read them.
/// Equivalent to the internal `load_module` but exposed and not gated
/// on a caller-supplied cycle-detection set — top-level callers always
/// start from an empty `visiting` set.
pub fn check_module(
    state: &mut InferState,
    starting_env: TypeEnv,
    path: &Path,
) -> Result<(TypeEnv, ExportTable), IntyError> {
    let mut visiting = HashSet::default();
    let (module_env, exports) = load_module(state, starting_env, path, &mut visiting, Role::Alone)?;
    let typed_env = module_env.clone();
    let module_env = module_env.map_schemes(|s| {
        let s = state.literals_typed(&typed_env, s);
        written_out(state, &s)
    });
    // A re-export's scheme is its target module's, as importers read it.
    let exports = exports
        .into_iter()
        .map(|e| ExportEntry {
            binding: match e.binding {
                ExportBinding::Inline(s) => {
                    let s = state.literals_typed(&typed_env, &s);
                    ExportBinding::Inline(written_out(state, &s))
                }
                local => local,
            },
            ..e
        })
        .collect();
    Ok((module_env, exports))
}

/// `scheme` written out through the substitution, for a reader without
/// the state (declarations: `check_module`). One larger written out than
/// `MAX_WRITTEN_OUT` nodes (holding element trees, exponentially larger
/// as a tree than the substitution holds it) stays as it is. Checking
/// never writes a type out: this is only for what is printed.
fn written_out(state: &InferState, scheme: &TypeScheme) -> TypeScheme {
    if scheme.body.ty.free_vars().is_empty() || state.too_large_to_write_out(&scheme.body.ty) {
        scheme.clone()
    } else {
        state.flatten_scheme(scheme)
    }
}

/// Check `path` as one of several entry modules of a run (`inty a.js
/// b.js`): like [`check_module`], but a module already checked this run —
/// as another entry, or imported by one — isn't checked again (`Ok(None)`),
/// and one checked now is reused by later importers. Its schemes are as
/// importers read them: graphs, read through `state`'s substitution.
///
/// A later entry may import this one, or a module it imports, and so
/// still decide what their bindings leave open, exactly as an importer
/// checked first would: what is pending on those waits, and the order the
/// entries are given in doesn't matter. [`finish_entries`], called after
/// the last one, decides it.
pub fn check_entry(
    state: &mut InferState,
    starting_env: TypeEnv,
    path: &Path,
) -> Result<Option<(TypeEnv, ExportTable)>, IntyError> {
    let canonical = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    if state.module_cache.contains_key(&canonical) || state.failed_modules.contains(&canonical) {
        return Ok(None);
    }
    let checked = load_module(
        state,
        starting_env,
        path,
        &mut HashSet::default(),
        Role::Entry,
    )
    .inspect_err(|_| {
        state.failed_modules.insert(canonical.clone());
    })?;
    state.module_cache.insert(canonical, checked.clone());
    Ok(Some(checked))
}

/// The end of a run that checked its entries with [`check_entry`]: no
/// other module can decide what they left open any more, so what is still
/// pending is checked, as at the end of a single file. Its errors are
/// recorded in `state`, each against the file it is in.
pub fn finish_entries(state: &mut InferState) {
    state.settle_optional_params(true);
    state.report_constraints(&HashSet::default());
}

/// How a module is loaded: with whose project's libs, and whether another
/// module may still decide what its bindings leave open.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    /// Imported: checked with its importer's libs, and left to its
    /// importers.
    Import,
    /// One of a run's entries ([`check_entry`]): checked with its own
    /// project's libs, and left to the later entries.
    Entry,
    /// Checked by itself ([`check_module`]), with its own project's libs:
    /// nothing else decides anything of it.
    Alone,
}

/// Load an imported module, once per run: a module imported again (by
/// another importer, or by the same one) is the same module, with the
/// same state — its checked environment and exports are reused. `None` for
/// one that fails (it doesn't read or parse), which is reported here, the
/// first time.
fn load_imported(
    state: &mut InferState,
    starting_env: TypeEnv,
    path: &Path,
    visiting: &mut HashSet<PathBuf>,
) -> Option<(TypeEnv, ExportTable)> {
    let canonical = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    if let Some(checked) = state.module_cache.get(&canonical) {
        return Some(checked.clone());
    }
    if state.failed_modules.contains(&canonical) {
        return None;
    }
    // What is the importer's own is put back after (it may be checked
    // already: an `export … from`'s module is loaded then).
    let importer = state.current_source();
    let scope = std::mem::take(&mut state.type_aliases);
    let imports = std::mem::take(&mut state.type_scopes.imports);
    let checked = load_module(state, starting_env, path, visiting, Role::Import);
    state.type_aliases = scope;
    state.type_scopes.imports = imports;
    match checked {
        Ok(checked) => {
            state.module_cache.insert(canonical, checked.clone());
            Some(checked)
        }
        Err(e) => {
            state.push_error(e);
            state.set_current_source(importer);
            visiting.remove(&canonical);
            state.failed_modules.insert(canonical);
            None
        }
    }
}

/// Register `path`'s `source` (its spans get a range of their own, so
/// diagnostics say which file they are in) and attribute errors to it
/// from now on. Returns where its spans start and the source errors were
/// attributed to before, for the caller to restore.
fn enter_source(
    state: &mut InferState,
    path: &Path,
    source: &str,
) -> (usize, Option<crate::error::SourceFile>) {
    // Shown relative to the working directory, like the entry file.
    let display = std::env::current_dir()
        .ok()
        .and_then(|cwd| path.strip_prefix(cwd).ok())
        .unwrap_or(path)
        .display()
        .to_string();
    let base = state.sources.add(display.clone(), source.to_string());
    let prev = state.set_current_source(Some(crate::error::SourceFile {
        path: display,
        text: source.to_string(),
    }));
    (base, prev)
}

/// `env` with the declaration files the nearest `inty.json` above `path`
/// lists under `"libs"` loaded, in order, as `--lib` loads them: their
/// declarations are globals. The CLI and the language server check an
/// entry file in this environment (its imports inherit it), so a project
/// whose types live in a shared `.d.js` checks the same way in both.
///
/// A project's libs are loaded once per run, onto the run's one base
/// environment (`InferState::project_libs`): every entry under the same
/// `inty.json` sees the same declarations, the same named types. A config
/// that doesn't parse, or a lib that doesn't read, is reported against
/// the entry; a lib's type errors against the lib, keeping what of it
/// checks, as with an import.
pub fn with_project_libs(state: &mut InferState, env: TypeEnv, path: &Path) -> TypeEnv {
    note_global_types(state);
    state.type_scopes.libs = state.type_scopes.global.clone();
    let dir = path.parent().unwrap_or_else(|| Path::new("."));
    let config = match find_inty_config(dir) {
        Ok(Some(config)) if !config.libs.is_empty() => config,
        Ok(_) => return env,
        Err(message) => {
            state.push_error(config_error(message));
            return env;
        }
    };
    let file = config.config_dir.join("inty.json");
    let key = file.canonicalize().unwrap_or(file);
    if let Some((env, types)) = state.project_libs.get(&key) {
        state.type_scopes.libs = Some(types.clone());
        return env.clone();
    }
    let mut env = env;
    state.type_aliases = state.type_scopes.global.clone().unwrap_or_default();
    for lib in &config.libs {
        let path = anchor_under_config(&config, lib);
        match std::fs::read_to_string(&path) {
            Ok(source) => env = load_lib(state, env, &path, &source),
            Err(e) => state.push_error(config_error(format!(
                "cannot read lib {} listed in {}: {}",
                path.display(),
                key.display(),
                e
            ))),
        }
    }
    let types = state.type_aliases.clone();
    state.type_scopes.libs = Some(types.clone());
    state.project_libs.insert(key, (env.clone(), types));
    env
}

/// A problem with the project's configuration, reported at the start of
/// the file being checked.
fn config_error(message: String) -> IntyError {
    IntyError::from(crate::error::TypeError::Module {
        message,
        span: crate::span::Span::new(0, 0),
    })
}

/// Check the declaration file at `path` in `env`, returning `env` with
/// what it declares. Its errors are reported against it; a statement that
/// fails binds what it declares to `Error`.
fn load_lib(state: &mut InferState, env: TypeEnv, path: &Path, source: &str) -> TypeEnv {
    let (base, prev_source) = enter_source(state, path, source);
    let loaded = match crate::frontends::javascript::parse_at(source, base) {
        Ok(program) => match state.infer_program_with_env(&env, &program) {
            Ok((_ty, loaded)) => loaded,
            Err(e) => state.take_env_after_errors().unwrap_or_else(|| {
                state.push_error(e);
                env
            }),
        },
        Err(e) => {
            state.push_error(e);
            env
        }
    };
    state.set_current_source(prev_source);
    loaded
}

/// Parse and infer a single module file, returning the inferred env and
/// the module's effective export table (with re-exports resolved).
///
/// A module another one may still import (see [`Role`]) leaves what its
/// bindings reach for its importers to decide; one checked by itself has
/// everything decided at its end.
fn load_module(
    state: &mut InferState,
    starting_env: TypeEnv,
    path: &Path,
    visiting: &mut HashSet<PathBuf>,
    role: Role,
) -> Result<(TypeEnv, ExportTable), IntyError> {
    let builtin = path
        .to_str()
        .and_then(|p| p.strip_prefix(crate::stdlib::BUILTIN_MODULE_PREFIX))
        .and_then(crate::stdlib::builtin_module);
    let source = match builtin {
        Some((_, declarations)) => declarations.to_string(),
        None => std::fs::read_to_string(path).map_err(|e| {
            IntyError::from(crate::error::TypeError::Module {
                message: format!("failed to read {}: {}", path.display(), e),
                span: crate::span::Span::new(0, 0),
            })
        })?,
    };

    // The module's spans get a range of their own, so its diagnostics
    // (and a label in one that points into it from elsewhere) say which
    // file they are in. While it is checked, errors are attributed to it;
    // on failure the attribution is left in place for the caller that
    // reports the propagated error.
    let (base, prev_source) = enter_source(state, path, &source);
    let program = crate::frontends::javascript::parse_at(&source, base)?;
    let shown = state.current_source().map(|s| s.path).unwrap_or_default();

    let canonical = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    visiting.insert(canonical.clone());

    let base_dir = path
        .parent()
        .map(|p| p.to_path_buf())
        .unwrap_or_else(|| PathBuf::from("."));

    // An entry is checked with its project's libs (an imported module has
    // them from its importer). Then resolve imports, infer, and
    // resolve re-exports. The cycle set is shared with both passes.
    let shared = role != Role::Alone;
    let starting_env = if role == Role::Import {
        starting_env
    } else {
        with_project_libs(state, starting_env, path)
    };
    let env_with_imports =
        resolve_imports(state, starting_env.clone(), &program, &base_dir, visiting);
    let started = std::time::Instant::now();
    let depth = std::mem::replace(&mut state.module_depth, usize::from(shared));
    let inferred = state.infer_program_with_env(&env_with_imports, &program);
    let unassigned = std::mem::take(&mut state.unassigned_exports);
    state.module_depth = depth;
    // A module with type errors is reported against itself (they are
    // collected), and its importers go on with what its inference
    // recovered: each binding typed, the ones that failed `Error`.
    let module_env = match inferred {
        Ok((_ty, module_env)) => module_env,
        Err(e) => state.take_env_after_errors().ok_or(e)?,
    };
    declare_module_types(state, &canonical, &shown, &program);
    // The module is complete: what its checking left pending is decided
    // now, while it is the module being checked (errors point into it),
    // rather than carried into every importer (where each
    // generalisation would scan it again) — except what an importer may
    // still decide: what this module's bindings reach, and those of every
    // module imported before it (a later module may import that one, and
    // what this module made of it must not decide it first).
    // (Asked only of constraints left pending: with none, the walk is
    // skipped, the module's bindings still counted for later ones.)
    let keep = if shared && !state.pending_constraints.is_empty() {
        state.importer_reachable_vars(&module_env)
    } else {
        if shared {
            state.note_imported_roots(&module_env);
        }
        Default::default()
    };
    state.report_constraints(&keep);
    if state.timings.is_some() {
        state
            .module_timings
            .push((path.display().to_string(), started.elapsed()));
    }
    // The environment stays as the substitution holds it, a graph, as
    // any scheme is while checking: the importers, checked with this same
    // state, read it through the substitution (and copy what each export
    // quantifies at each use). Writing it out, which a type holding
    // element trees (they mention each other in many places) makes
    // exponentially larger, is left to what reads it without the state:
    // `check_module`'s callers (`written_out`).

    let mut exports = compute_export_table(
        state,
        &canonical,
        &starting_env,
        &program,
        &module_env,
        &base_dir,
        visiting,
    );
    // One that may still be unassigned is `undefined` to an importer.
    for entry in &mut exports {
        if let ExportBinding::Local(name) = &entry.binding {
            if let Some(scheme) = module_env
                .lookup(name)
                .filter(|_| unassigned.contains(name))
            {
                let mut scheme = scheme.clone();
                scheme.body.ty = Type::Maybe(
                    crate::types::Nothing::Undefined,
                    Box::new(scheme.body.ty.clone()),
                );
                entry.binding = ExportBinding::Inline(scheme);
            }
        }
    }

    visiting.remove(&canonical);
    state.set_current_source(prev_source);

    Ok((module_env, exports))
}

/// Resolve a relative-or-absolute `source` path to an existing `.js` file
/// under `base_dir`. Tries, in order: the literal path, the path with `.js`
/// appended, and `.d.js` appended. Returns a canonicalised absolute path.
/// Configuration for path-alias / stub-package resolution. Loaded
/// from the nearest `inty.json` ancestor of the importing file.
/// Modelled after tsconfig-paths: `base_url` anchors all relative
/// paths in the config; `paths` maps module-spec patterns to one or
/// more candidate file paths.
///
/// `libs` lists declaration files every module under the config is
/// checked with, as `--lib` loads them (see [`with_project_libs`]).
///
/// Example:
/// ```json
/// {
///   "baseUrl": "./app/javascript",
///   "paths": {
///     "@hotwired/stimulus": ["./inty-stubs/@hotwired/stimulus.d.js"],
///     "controllers/*": ["./controllers/*"]
///   },
///   "libs": ["./types/app.d.js"]
/// }
/// ```
#[derive(Debug, Default, serde::Deserialize)]
struct IntyConfig {
    #[serde(default, rename = "baseUrl")]
    base_url: Option<String>,
    #[serde(default)]
    paths: crate::fxhash::HashMap<String, Vec<String>>,
    /// Declaration files, relative to the config's directory, in the
    /// order they're loaded.
    #[serde(default)]
    libs: Vec<String>,
    /// Path on disk to the directory that contained `inty.json`.
    /// Filled in after parse so the path entries can be anchored
    /// correctly.
    #[serde(skip)]
    config_dir: PathBuf,
}

/// Walk up from `base_dir` looking for `inty.json`. Returns the
/// parsed config (with `config_dir` populated) if found, otherwise
/// `None`. Errors during read or parse propagate so users see a
/// real diagnostic rather than silent fallback to relative-only
/// resolution.
fn find_inty_config(base_dir: &Path) -> Result<Option<IntyConfig>, String> {
    // From the directory itself, not as written: a relative one (`js`,
    // from `inty js/a.js`) would end at the working directory.
    let base_dir = std::path::absolute(base_dir).unwrap_or_else(|_| base_dir.to_path_buf());
    let mut here: Option<&Path> = Some(&base_dir);
    while let Some(dir) = here {
        let candidate = dir.join("inty.json");
        if candidate.is_file() {
            let content = std::fs::read_to_string(&candidate)
                .map_err(|e| format!("reading {}: {}", candidate.display(), e))?;
            let mut cfg: IntyConfig = serde_json::from_str(&content)
                .map_err(|e| format!("parsing {}: {}", candidate.display(), e))?;
            cfg.config_dir = dir.to_path_buf();
            return Ok(Some(cfg));
        }
        here = dir.parent();
    }
    Ok(None)
}

/// Anchor a config-relative path under the config's directory.
fn anchor_under_config(cfg: &IntyConfig, raw: &str) -> PathBuf {
    let p = Path::new(raw);
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        cfg.config_dir.join(p)
    }
}

/// Try every (filename, suffix) shape we accept and return the
/// canonical path of the first match. A miss returns Ok(None) so
/// callers can fall through to the next resolution strategy.
fn try_extensions(candidate: &Path) -> Option<PathBuf> {
    for suffix in ["", ".js", ".d.js"] {
        let with_suffix = if suffix.is_empty() {
            candidate.to_path_buf()
        } else {
            candidate.with_extension(suffix.trim_start_matches('.'))
        };
        if with_suffix.is_file() {
            if let Ok(canon) = with_suffix.canonicalize() {
                return Some(canon);
            }
        }
    }
    None
}

/// A declaration file next to the module a relative import names, which
/// the checker reads in its place (as for a package import): for
/// `./x.mjs`, `./x.mjs.d.js`; for `./x.js`, `./x.js.d.js` or `./x.d.js`.
/// So a vendored module inty can't parse can be given a typed surface
/// without an import-map name. `None` when there is none, or the import
/// names a declaration file itself.
fn sibling_declaration(candidate: &Path) -> Option<PathBuf> {
    let name = candidate.to_str()?;
    if name.ends_with(".d.js") {
        return None;
    }
    let ext = candidate.extension()?.to_str()?;
    if !matches!(ext, "js" | "mjs" | "cjs") {
        return None;
    }
    let mut tries = vec![PathBuf::from(format!("{name}.d.js"))];
    if let Some(stem) = name.strip_suffix(".js") {
        tries.push(PathBuf::from(format!("{stem}.d.js")));
    }
    tries
        .into_iter()
        .find(|p| p.is_file())
        .and_then(|p| p.canonicalize().ok())
}

pub(crate) fn resolve_path(base_dir: &Path, source: &str) -> Result<PathBuf, String> {
    // Node built-ins (`node:fs`, `fs`, …) resolve to embedded declarations.
    if let Some((name, _)) = crate::stdlib::builtin_module(source) {
        return Ok(PathBuf::from(format!(
            "{}{}",
            crate::stdlib::BUILTIN_MODULE_PREFIX,
            name
        )));
    }
    let raw = Path::new(source);
    let direct_candidate = if raw.is_absolute() {
        raw.to_path_buf()
    } else {
        base_dir.join(raw)
    };
    // A relative or absolute path names a file.
    let is_path = source.starts_with('.') || raw.is_absolute();
    if is_path {
        if let Some(p) = sibling_declaration(&direct_candidate) {
            return Ok(p);
        }
        if let Some(p) = try_extensions(&direct_candidate) {
            return Ok(p);
        }
    }

    // A mapped specifier wins over a same-named file on disk, as with
    // Node's `package.json` "imports": first the nearest inty.json's
    // "paths" (what the checker should see — typically a `.d.js`), then
    // the nearest package.json's "imports" (what the runtime loads,
    // where a `.d.js` next to a mapped `.js` is preferred). This is what
    // makes bare specifiers like `@hotwired/stimulus` and `#platform`
    // resolvable, given a user-supplied stub or layout config. See
    // `IntyConfig` docs.
    let config = if is_path {
        None
    } else {
        find_inty_config(base_dir)?
    };
    if let Some(cfg) = &config {
        if let Some(p) = resolve_config_paths(cfg, source) {
            return Ok(p);
        }
    }
    if !is_path && source.starts_with('#') {
        if let Some(p) = resolve_package_import(base_dir, source)? {
            return Ok(p);
        }
    }
    if !is_path {
        if let Some(p) = try_extensions(&direct_candidate) {
            return Ok(p);
        }
    }
    // Last-resort baseUrl: `import "controllers/foo"` with
    // `baseUrl: "./app/javascript"` tries
    // `./app/javascript/controllers/foo.js`.
    if let Some(cfg) = &config {
        if let Some(base) = &cfg.base_url {
            let base = anchor_under_config(cfg, base);
            let candidate = base.join(source);
            if let Some(p) = try_extensions(&candidate) {
                return Ok(p);
            }
        }
    }

    Err(format!(
        "no such file (tried {}, {}.js, {}.d.js; also checked inty.json paths/baseUrl \
         and package.json imports)",
        direct_candidate.display(),
        direct_candidate.display(),
        direct_candidate.display()
    ))
}

/// Resolve `source` through an inty.json's "paths": exact entries first
/// (`"@hotwired/stimulus": ["./inty-stubs/..."]`), then single-`*`
/// patterns (`"controllers/*": ["./controllers/*"]`, the tsconfig-paths
/// convention).
fn resolve_config_paths(cfg: &IntyConfig, source: &str) -> Option<PathBuf> {
    if let Some(targets) = cfg.paths.get(source) {
        for t in targets {
            if let Some(p) = try_extensions(&anchor_under_config(cfg, t)) {
                return Some(p);
            }
        }
    }
    let mut patterns: Vec<(&String, &Vec<String>)> = cfg.paths.iter().collect();
    // Longest prefix first, so the most specific pattern wins whatever the
    // map's order.
    patterns.sort_by_key(|(k, _)| std::cmp::Reverse(k.find('*').unwrap_or(k.len())));
    for (pattern, targets) in patterns {
        if let Some(rest) = wildcard_match(pattern, source) {
            for t in targets {
                let resolved_template = t.replace('*', &rest);
                if let Some(p) = try_extensions(&anchor_under_config(cfg, &resolved_template)) {
                    return Some(p);
                }
            }
        }
    }
    None
}

/// Resolve a `#name` specifier through the nearest package.json's
/// "imports" (Node's subpath imports): an exact key or a single-`*`
/// pattern, whose target is a path or a conditions object (the first of
/// "types", "inty", "import", "node", "default" that resolves). A
/// declaration file next to the target (`platform.d.js` for
/// `platform.js`) is preferred: the checker wants the typed surface.
fn resolve_package_import(base_dir: &Path, source: &str) -> Result<Option<PathBuf>, String> {
    let mut here: Option<&Path> = Some(base_dir);
    while let Some(dir) = here {
        let candidate = dir.join("package.json");
        if candidate.is_file() {
            let content = std::fs::read_to_string(&candidate)
                .map_err(|e| format!("reading {}: {}", candidate.display(), e))?;
            let json: serde_json::Value = serde_json::from_str(&content)
                .map_err(|e| format!("parsing {}: {}", candidate.display(), e))?;
            let Some(imports) = json.get("imports").and_then(|v| v.as_object()) else {
                // Node uses the nearest package.json, "imports" or not.
                return Ok(None);
            };
            let (target, rest) = match imports.get(source) {
                Some(t) => (t, None),
                None => {
                    let mut found = None;
                    for (pattern, t) in imports {
                        if let Some(rest) =
                            wildcard_match(pattern, source).filter(|_| pattern.contains('*'))
                        {
                            found = Some((t, Some(rest)));
                            break;
                        }
                    }
                    match found {
                        Some(f) => f,
                        None => return Ok(None),
                    }
                }
            };
            let Some(target) = package_target(target) else {
                return Ok(None);
            };
            let target = match rest {
                Some(rest) => target.replace('*', &rest),
                None => target.to_string(),
            };
            let path = dir.join(target);
            let declaration = match path.to_str().and_then(|p| p.strip_suffix(".js")) {
                Some(stem) if !stem.ends_with(".d") => Some(PathBuf::from(format!("{stem}.d.js"))),
                _ => None,
            };
            if let Some(p) = declaration.as_deref().and_then(try_extensions) {
                return Ok(Some(p));
            }
            return Ok(try_extensions(&path));
        }
        here = dir.parent();
    }
    Ok(None)
}

/// The path a package.json "imports" target names: a string, or the
/// first condition inty understands.
fn package_target(target: &serde_json::Value) -> Option<&str> {
    match target {
        serde_json::Value::String(s) => Some(s),
        serde_json::Value::Object(conditions) => ["types", "inty", "import", "node", "default"]
            .iter()
            .find_map(|c| conditions.get(*c).and_then(package_target)),
        _ => None,
    }
}

/// Match `text` against a pattern containing at most one `*`. Returns
/// the wildcard's matched segment if the pattern matches, or `None`.
fn wildcard_match(pattern: &str, text: &str) -> Option<String> {
    if let Some((prefix, suffix)) = pattern.split_once('*') {
        if text.starts_with(prefix) && text.ends_with(suffix) {
            let start = prefix.len();
            let end = text.len().saturating_sub(suffix.len());
            if end >= start {
                return Some(text[start..end].to_string());
            }
        }
        None
    } else {
        // No wildcard — the exact-match branch above handles literal
        // entries already; this branch is unused but kept for safety.
        if pattern == text {
            Some(String::new())
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontends::javascript::parse;
    use std::io::Write;

    fn write_file(dir: &Path, name: &str, content: &str) -> PathBuf {
        let path = dir.join(name);
        let mut f = std::fs::File::create(&path).unwrap();
        f.write_all(content.as_bytes()).unwrap();
        path
    }

    fn resolve(dir: &Path, main: &str) -> Result<TypeEnv, IntyError> {
        let main_path = dir.join(main);
        let source = std::fs::read_to_string(&main_path).unwrap();
        let program = parse(&source).unwrap();
        let mut state = InferState::new();
        let mut visiting = HashSet::default();
        let env = resolve_imports(
            &mut state,
            crate::builtins::initial_env(),
            &program,
            main_path.parent().unwrap(),
            &mut visiting,
        );
        // A module that failed is reported, and its importer goes on.
        match state.take_errors().into_iter().next() {
            Some(e) => Err(e),
            None => Ok(env),
        }
    }

    fn check(dir: &Path, main: &str) -> Result<(), IntyError> {
        let main_path = dir.join(main);
        let source = std::fs::read_to_string(&main_path).unwrap();
        let program = parse(&source).unwrap();
        let mut state = InferState::new();
        let mut visiting = HashSet::default();
        let env = resolve_imports(
            &mut state,
            crate::builtins::initial_env(),
            &program,
            main_path.parent().unwrap(),
            &mut visiting,
        );
        state.infer_program_with_env(&env, &program)?;
        match state.take_errors().into_iter().next() {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    /// A module exporting `mk`, whose result nests `{x, y}` 24 deep over
    /// one `{v}`, each level through `pair`'s parameter: written out,
    /// 2^24 copies of `{v}` (far over `MAX_WRITTEN_OUT`); as the
    /// substitution holds it, a few cells a level. And `cell`, a
    /// monomorphic array whose element type its importers decide.
    fn write_large_exports(dir: &Path) {
        let mut lib = String::from(
            "function pair(a) { return { x: a, y: a }; }\n\
             export function mk(v) {\n  const a0 = { v: v };\n",
        );
        for i in 1..=24 {
            lib.push_str(&format!("  const a{i} = pair(a{p});\n", p = i - 1));
        }
        lib.push_str("  return a24;\n}\nexport const cell = [];\n");
        write_file(dir, "big.js", &lib);
    }

    fn deep_v() -> String {
        format!("{}v", "x.".repeat(24))
    }

    #[test]
    fn an_export_too_large_to_write_out_is_polymorphic_by_name_and_namespace() {
        let dir = tempdir();
        write_large_exports(dir.path());
        let v = deep_v();
        let accepted = [
            format!("import {{ mk }} from \"./big.js\"; mk(1).{v}.toFixed(0); mk(\"s\").{v}.length;"),
            format!("import * as ns from \"./big.js\"; ns.mk(1).{v}.toFixed(0); ns.mk(\"s\").{v}.length;"),
            // The namespace held by a generalised function: the export is
            // still polymorphic, each access a copy of its own.
            format!(
                "import * as ns from \"./big.js\"; const get = () => ns; \
                 get().mk(1).{v}.toFixed(0); get().mk(\"s\").{v}.length;"
            ),
        ];
        for src in &accepted {
            write_file(dir.path(), "main.js", src);
            check(dir.path(), "main.js").unwrap_or_else(|e| panic!("should accept {src}: {e:?}"));
        }
        let rejected = [
            format!("import {{ mk }} from \"./big.js\"; mk(\"s\").{v}.toFixed(0);"),
            format!("import * as ns from \"./big.js\"; ns.mk(\"s\").{v}.toFixed(0);"),
            format!(
                "import * as ns from \"./big.js\"; const get = () => ns; \
                 get().mk(\"s\").{v}.toFixed(0);"
            ),
        ];
        for src in &rejected {
            write_file(dir.path(), "main.js", src);
            assert!(check(dir.path(), "main.js").is_err(), "should reject {src}");
        }
    }

    #[test]
    fn a_namespaces_monomorphic_export_is_decided_once() {
        // `cell` is one array: what one use puts in, every use reads,
        // however the namespace is reached (a generalised function
        // holding it included).
        let dir = tempdir();
        write_large_exports(dir.path());
        for (src, ok) in [
            (
                "import * as ns from \"./big.js\"; ns.cell.push(1); ns.cell[0].toFixed(0);",
                true,
            ),
            (
                "import * as ns from \"./big.js\"; ns.cell.push(1); ns.cell[0].length;",
                false,
            ),
            (
                "import * as ns from \"./big.js\"; const get = () => ns; \
                 get().cell.push(1); get().cell[0].length;",
                false,
            ),
            (
                "import * as ns from \"./big.js\"; import { cell } from \"./big.js\"; \
                 ns.cell.push(1); cell[0].length;",
                false,
            ),
        ] {
            write_file(dir.path(), "main.js", src);
            assert_eq!(check(dir.path(), "main.js").is_ok(), ok, "{src}");
        }
    }

    #[test]
    fn a_sum_waits_for_an_importers_uses() {
        // `first` takes the cell's element, of a type `put`'s callers
        // decide, into a sum: the importer's `put(true)` puts no case in.
        let dir = tempdir();
        write_file(
            dir.path(),
            "cell.js",
            "const cell = []; export function put(x) { cell.push(x); } \
             export function first() { /** const v: Number | String */ const v = cell[0]; \
             return v; }",
        );
        for (arg, ok) in [("1", true), ("true", false)] {
            write_file(
                dir.path(),
                "main.js",
                &format!(
                    "import {{ put, first }} from \"./cell.js\"; put({arg}); const r = first();"
                ),
            );
            let main_path = dir.path().join("main.js");
            let mut state = InferState::new();
            let r = check_module(&mut state, crate::builtins::initial_env(), &main_path)
                .and_then(|_| state.resolve_constraints());
            assert_eq!(
                r.is_ok() && state.errors.is_empty(),
                ok,
                "put({arg}): {r:?}"
            );
        }
    }

    /// What a module leaves monomorphic (the element type of an array it
    /// exports) is its importers' to decide, together: an importer's
    /// function returning it isn't generalised over it (a module's top
    /// level and its importer's are the same level, the outermost), so
    /// it can't put a number and a string in it. Nor can two importers.
    #[test]
    fn an_importer_does_not_generalise_what_a_module_leaves_open() {
        let dir = tempdir();
        write_file(dir.path(), "cell.js", "export const items = [];");
        write_file(
            dir.path(),
            "other.js",
            "import { items } from \"./cell.js\"; export const put = (x) => { items.push(x); };",
        );
        for (main, ok) in [
            (
                "import { items } from \"./cell.js\"; const get = () => items; \
                 get().push(1); get().push(2); items[0].toFixed(0);",
                true,
            ),
            (
                "import { items } from \"./cell.js\"; const get = () => items; \
                 get().push(1); get().push(\"s\"); items[0].toFixed(0);",
                false,
            ),
            (
                "import { items } from \"./cell.js\"; import { put } from \"./other.js\"; \
                 put(\"s\"); items.push(1);",
                false,
            ),
        ] {
            write_file(dir.path(), "main.js", main);
            let r = check(dir.path(), "main.js");
            assert_eq!(r.is_ok(), ok, "{main}: {r:?}");
        }
    }

    /// An exported value's optional field the module left undecided is
    /// decided by its importers, and checked against the value: a read
    /// of `tag` off a value without one is rejected, as in one file. (A
    /// module dropped the check when it ended, before its importers read
    /// the field, and `shared.tag.length` passed, then threw.) Each value
    /// of `Opt` has its own; a read of `tag` gives `String | Undefined`.
    #[test]
    fn an_importers_read_of_an_optional_field_is_checked_against_the_value() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "opt.js",
            "/** type Opt = {name: String, tag?: String} */\n\
             /** const without: Opt */\n\
             export const without = { name: \"a\" };\n\
             /** const with: Opt */\n\
             export const with = { name: \"b\", tag: \"t\" };\n",
        );
        for (main, ok) in [
            ("without.name.length;", true),
            // A read of an optional field gives `String | Undefined`,
            // whichever value it is read from.
            ("with.tag.length;", false),
            ("without.tag.length;", false),
            ("without.tag?.length;", true),
            ("with.tag?.length;", true),
            ("const get = () => without; get().tag.length;", false),
        ] {
            write_file(
                dir.path(),
                "main.js",
                &format!("import {{ without, with }} from \"./opt.js\";\n{main}\n"),
            );
            let r = check(dir.path(), "main.js");
            assert_eq!(r.is_ok(), ok, "{main}: {r:?}");
        }
    }

    /// A class with a body may extend a base declared without one, imported
    /// from a declaration file, but not a checked class, imported from a
    /// module, even where a library declares an external class of the same
    /// name: whether a binding is declared without a value is the
    /// binding's, not its name's.
    #[test]
    fn a_class_extends_only_an_imported_external_base() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "ext.d.js",
            "/** class E { a: Number, m: () => Number } */\nexport class E;\n",
        );
        write_file(
            dir.path(),
            "checked.js",
            "export class B { constructor() { this.a = 1; } m() { return this.a; } }\n",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { E } from \"./ext.d.js\";\n\
             class C extends E { n() { return this.a + this.m(); } }\n\
             const k = new C().n();\n",
        );
        check(dir.path(), "main.js").expect("an external base may be extended");
        // `lib.js` declares an external `B` of its own, checked first.
        write_file(
            dir.path(),
            "lib.js",
            "/** class B { a: Number } */\nclass B;\nexport const z = 1;\n",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { z } from \"./lib.js\";\n\
             import { B } from \"./checked.js\";\n\
             class C extends B {}\n",
        );
        let err = check(dir.path(), "main.js").expect_err("a checked base");
        assert!(
            format!("{err:?}").contains("declared without a body"),
            "{err:?}"
        );
    }

    /// A relative import of a module with a declaration file beside it
    /// (`./vendor/x.mjs` and `./vendor/x.mjs.d.js`, or `./x.js` and
    /// `./x.d.js`) reads the declarations, as a package import does: a
    /// vendored module inty can't parse needs no import-map name.
    #[test]
    fn a_relative_import_prefers_a_sibling_declaration_file() {
        let dir = tempdir();
        std::fs::create_dir_all(dir.path().join("vendor")).unwrap();
        write_file(
            dir.path(),
            "vendor/x.mjs",
            "this is not ( JavaScript inty reads",
        );
        write_file(
            dir.path(),
            "vendor/x.mjs.d.js",
            "/** const term: (String) => Number */\nexport const term;\n",
        );
        write_file(dir.path(), "lib.js", "export const n = \"not a number\";\n");
        write_file(
            dir.path(),
            "lib.d.js",
            "/** const n: Number */\nexport const n;\n",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { term } from \"./vendor/x.mjs\";\nimport { n } from \"./lib.js\";\nconst k = term(\"a\") + n;\n",
        );
        check(dir.path(), "main.js").expect("the sibling declarations are read");
        write_file(
            dir.path(),
            "main.js",
            "import { term } from \"./vendor/x.mjs\";\nterm(1);\n",
        );
        assert!(check(dir.path(), "main.js").is_err());
    }

    /// `import("x")` is a promise of `x`'s namespace record, resolved as
    /// the static import of `"x"` is (Rosadore's `web/` check).
    #[test]
    fn a_dynamic_import_is_a_promise_of_the_modules_namespace() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "lib.js",
            "export function hello(n) { return n + 1; }\nexport const name = \"lib\";\n",
        );
        for (main, ok) in [
            ("import(\"./lib.js\").then((ns) => ns.hello(2));", true),
            ("import(\"./lib.js\").then((ns) => ns.name.length);", true),
            ("import(\"./lib.js\").then((ns) => ns.hello(\"x\"));", false),
            ("import(\"./lib.js\").then((ns) => ns.missing);", false),
            ("import(\"./nowhere.js\");", false),
        ] {
            write_file(dir.path(), "main.js", &format!("{main}\n"));
            let r = check(dir.path(), "main.js");
            assert_eq!(r.is_ok(), ok, "{main}: {r:?}");
        }
        // Printed as written, without the namespace import it reads.
        let program =
            crate::frontends::javascript::parse("const p = import(\"./lib.js\");").unwrap();
        let printed = crate::ast::pretty::print_program(&program);
        assert_eq!(
            printed.trim(),
            "const p = import(\"./lib.js\");",
            "{printed}"
        );
    }

    /// Two reads of a field of a value an importer gives are reads of the
    /// one field, whichever comes first: what the second does with it
    /// (`.toUpperCase()`) is still asked of the importer's value. Only the
    /// first read was kept, so with `r` read first the call below passed.
    #[test]
    fn each_read_of_an_imported_receivers_field_is_kept() {
        let dir = tempdir();
        for (body, arg, ok) in [
            (
                "const r = y.k; const s = y.k.toUpperCase(); return r;",
                "1",
                false,
            ),
            (
                "const s = y.k.toUpperCase(); const r = y.k; return r;",
                "1",
                false,
            ),
        ] {
            write_file(
                dir.path(),
                "lib.js",
                &format!("export const o = {{ m(y) {{ {body} }} }};"),
            );
            write_file(
                dir.path(),
                "main.js",
                &format!("import {{ o }} from \"./lib.js\"; const r = o.m({{k: {arg}}});"),
            );
            let main_path = dir.path().join("main.js");
            let mut state = InferState::new();
            let r = check_module(&mut state, crate::builtins::initial_env(), &main_path)
                .and_then(|_| state.resolve_constraints());
            assert_eq!(
                r.is_ok() && state.errors.is_empty(),
                ok,
                "{body} with k = {arg}: {r:?} {:?}",
                state.errors
            );
        }
    }

    /// What a module asks of a value an importer gives, iterated or
    /// indexed (`for (const s of v) s.toUpperCase()`), is asked of the
    /// importer's value. A receiver also read (`v.length`) left a read for
    /// the importer while its `Iterable` or `Indexable` was dropped.
    #[test]
    fn an_imported_receivers_elements_are_checked() {
        let dir = tempdir();
        for (body, arg, ok) in [
            (
                "let n = v.length; for (const s of v) { n += s.toUpperCase().length; } return n;",
                "[1, 2]",
                false,
            ),
            (
                "for (const s of v) { s.toUpperCase(); } return 1;",
                "[1, 2]",
                false,
            ),
            ("return v[0].toUpperCase() + v.length;", "[1, 2]", false),
            (
                "let n = v.length; for (const s of v) { n += s.toUpperCase().length; } return n;",
                "[\"a\"]",
                true,
            ),
        ] {
            write_file(
                dir.path(),
                "lib.js",
                &format!(
                    "let v; export function set(x) {{ v = x; }} \
                     function got() {{ const w = v; if (w == null) {{ throw \"unset\"; }} return w; }} \
                     export function use() {{ const v = got(); {body} }}"
                ),
            );
            write_file(
                dir.path(),
                "main.js",
                &format!("import {{ set, use }} from \"./lib.js\"; set({arg}); use();"),
            );
            let main_path = dir.path().join("main.js");
            let mut state = InferState::new();
            let r = check_module(&mut state, crate::builtins::initial_env(), &main_path)
                .and_then(|_| state.resolve_constraints());
            assert_eq!(
                r.is_ok() && state.errors.is_empty(),
                ok,
                "{body} given {arg}: {r:?} {:?}",
                state.errors
            );
        }
    }

    /// What a module does to a value an importer gives, beyond reading it,
    /// is checked against the importer's value as well: a store to one of
    /// its fields or elements, and a test of its truthiness, each wait for
    /// it rather than pass as on a value nothing gives.
    #[test]
    fn an_imported_values_stores_and_tests_are_checked() {
        let dir = tempdir();
        for (body, arg, ok) in [
            ("v[0] = \"a\"; return 1;", "\"abc\"", false),
            ("v[0] = \"a\"; return 1;", "[\"b\"]", true),
            ("v.k = 1; return 1;", "\"abc\"", false),
            ("v.k = 1; return 1;", "{k: 2}", true),
            ("if (v) { return 1; } return 2;", "() => 1", false),
            ("if (v) { return 1; } return 2;", "1", true),
        ] {
            write_file(
                dir.path(),
                "lib.js",
                &format!(
                    "let v; export function set(x) {{ v = x; }} \
                     function got() {{ const w = v; if (w == null) {{ throw \"unset\"; }} return w; }} \
                     export function use() {{ const v = got(); {body} }}"
                ),
            );
            write_file(
                dir.path(),
                "main.js",
                &format!("import {{ set, use }} from \"./lib.js\"; set({arg}); use();"),
            );
            let main_path = dir.path().join("main.js");
            let mut state = InferState::new();
            let r = check_module(&mut state, crate::builtins::initial_env(), &main_path)
                .and_then(|_| state.resolve_constraints());
            assert_eq!(
                r.is_ok() && state.errors.is_empty(),
                ok,
                "{body} given {arg}: {r:?} {:?}",
                state.errors
            );
        }
    }

    /// A method call on what a library's class holds for an importer (its
    /// elements, iterated) asks only to read the method: a class's
    /// method, which takes no stores, fits it.
    #[test]
    fn a_class_method_fits_a_call_on_what_a_library_holds() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "lib.js",
            "export class A {\n  constructor() { this.vs = []; }\n  add(v) { this.vs.push(v); }\n  go() { for (const v of this.vs) { v.setTop(0); } }\n}\n",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { A } from \"./lib.js\";\nclass D { setTop(n) { return n; } }\nconst a = new A();\na.add(new D());\na.go();\n",
        );
        let main_path = dir.path().join("main.js");
        let mut state = InferState::new();
        let r = check_module(&mut state, crate::builtins::initial_env(), &main_path)
            .and_then(|_| state.resolve_constraints());
        assert!(
            r.is_ok() && state.errors.is_empty(),
            "{r:?} {:?}",
            state.errors
        );
    }

    /// A module imported first by one that doesn't use what a value
    /// reaches (`b`, importing `hello` only) doesn't decide that value's
    /// reads: the importer that gives it (`main`, importing `b` first) does,
    /// whatever the order of its imports.
    #[test]
    fn an_intermediate_importer_leaves_another_modules_reads() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "a.js",
            "let y; export function set(x) { y = x; } \
             function gotY() { const w = y; if (w == null) { throw \"unset\"; } return w; } \
             export function get() { const y = gotY(); const r = y.k; y.k.toUpperCase(); return r; } \
             let ed; export function give(e) { ed = e; } \
             function gotEd() { const w = ed; if (w == null) { throw \"unset\"; } return w; } \
             export function hello() { const ed = gotEd(); return ed.say(\"hi\"); }",
        );
        write_file(
            dir.path(),
            "b.js",
            "import { hello } from \"./a.js\"; export const z = 1;",
        );
        for (imports, uses, ok) in [
            (
                "import { z } from \"./b.js\"; import { set, get } from \"./a.js\";",
                "set({k: 1}); get();",
                false,
            ),
            (
                "import { set, get } from \"./a.js\"; import { z } from \"./b.js\";",
                "set({k: 1}); get();",
                false,
            ),
            (
                "import { z } from \"./b.js\"; import { set, get } from \"./a.js\";",
                "set({k: \"s\"}); get();",
                true,
            ),
            // A function that uses no `this` fits the method call.
            (
                "import { z } from \"./b.js\"; import { give, hello } from \"./a.js\";",
                "give({ say: (t) => t.length }); hello();",
                true,
            ),
        ] {
            write_file(dir.path(), "main.js", &format!("{imports} {uses}"));
            let main_path = dir.path().join("main.js");
            let mut state = InferState::new();
            let r = check_module(&mut state, crate::builtins::initial_env(), &main_path)
                .and_then(|_| state.resolve_constraints());
            assert_eq!(
                r.is_ok() && state.errors.is_empty(),
                ok,
                "{imports} {uses}: {r:?} {:?}",
                state.errors
            );
        }
    }

    /// A method call on a value an importer decides (`editor.say(…)`)
    /// takes a function that uses no `this` as well as a method of the
    /// receiver: JavaScript passes the receiver, which an arrow function
    /// ignores. A method that reads another object's `this` still doesn't
    /// fit.
    #[test]
    fn a_method_call_on_an_imported_value_takes_a_function_without_this() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "editing.js",
            "let editor; export function attach(e) { editor = e; } \
             function got() { const w = editor; if (w == null) { throw \"unset\"; } return w; } \
             export function hello() { const editor = got(); editor.say(\"hi\"); }",
        );
        for (arg, ok) in [
            ("{ say: (t) => { t.length; } }", true),
            ("{ say: function (t) { t.length; } }", true),
            ("{ n: 1, say(t) { return this.n + t.length; } }", true),
            ("{ say: (t) => t * 2 }", false),
            ("{ say: new K().say }", false),
        ] {
            write_file(
                dir.path(),
                "main.js",
                &format!(
                    "import {{ attach }} from \"./editing.js\"; \
                     class K {{ constructor() {{ this.n = 1; }} say(t) {{ return this.n + t.length; }} }} \
                     attach({arg});"
                ),
            );
            let main_path = dir.path().join("main.js");
            let mut state = InferState::new();
            let r = check_module(&mut state, crate::builtins::initial_env(), &main_path)
                .and_then(|_| state.resolve_constraints());
            assert_eq!(
                r.is_ok() && state.errors.is_empty(),
                ok,
                "attach({arg}): {r:?} {:?}",
                state.errors
            );
        }
    }

    #[test]
    fn named_import_resolves() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "lib.js",
            "export function add(a, b) { return a + b; }",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { add } from \"./lib.js\"; var r = add(1, 2);",
        );
        let env = resolve(dir.path(), "main.js").unwrap();
        assert!(env.lookup("add").is_some(), "add should be imported");
    }

    #[test]
    fn default_import_resolves() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "lib.js",
            "export default function greet(name) { return \"hi \" + name; }",
        );
        write_file(
            dir.path(),
            "main.js",
            "import greet from \"./lib.js\"; var r = greet(\"world\");",
        );
        let env = resolve(dir.path(), "main.js").unwrap();
        assert!(env.lookup("greet").is_some(), "greet should be imported");
    }

    #[test]
    fn default_export_expression_resolves() {
        let dir = tempdir();
        write_file(dir.path(), "lib.js", "export default 42;");
        write_file(dir.path(), "main.js", "import answer from \"./lib.js\";");
        let env = resolve(dir.path(), "main.js").unwrap();
        assert!(env.lookup("answer").is_some(), "answer should be imported");
    }

    #[test]
    fn default_import_without_export_errors() {
        let dir = tempdir();
        write_file(dir.path(), "lib.js", "export const x = 1;");
        write_file(dir.path(), "main.js", "import x from \"./lib.js\";");
        let err = resolve(dir.path(), "main.js").expect_err("missing default export should error");
        assert!(format!("{}", err).contains("default export"));
    }

    #[test]
    fn private_const_is_not_importable() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "lib.js",
            "const secret = 42; export const visible = \"ok\";",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { secret } from \"./lib.js\";",
        );
        let err = resolve(dir.path(), "main.js")
            .expect_err("importing a non-exported binding should error");
        assert!(
            format!("{}", err).contains("no export named"),
            "expected 'no export named' error, got: {}",
            err
        );
    }

    /// An exported `let` that nothing has surely assigned when the module has
    /// run is `undefined` or a value to its importer.
    #[test]
    fn an_export_that_may_be_unassigned_may_be_undefined() {
        const SET: &str = "export function set() { s = \"a\"; }";
        const READ: &str = "import { s } from \"./lib.js\"; export const n = s.length;";
        const SPACE: &str = "import * as lib from \"./lib.js\"; export const n = lib.s.length;";
        const TEST: &str =
            "import { s } from \"./lib.js\"; const t = s; export const n = t === undefined ? 0 : t.length;";
        for (lib, main, ok) in [
            (format!("export let s; {SET}"), READ, false),
            (format!("let s; {SET} export {{ s }};"), READ, false),
            (format!("let s; {SET} export {{ s }};"), SPACE, false),
            (format!("export let s; {SET}"), TEST, true),
            (format!("let s; export {{ s }}; {SET} set();"), READ, true),
            (format!("export let s = \"b\"; {SET}"), READ, true),
        ] {
            let dir = tempdir();
            write_file(dir.path(), "lib.js", &lib);
            write_file(dir.path(), "main.js", main);
            let mut state = InferState::new();
            let path = dir.path().join("main.js");
            let r = check_module(&mut state, crate::builtins::initial_env(), &path)
                .and_then(|_| state.resolve_constraints());
            let errors = &state.errors;
            assert_eq!(
                r.is_ok() && errors.is_empty(),
                ok,
                "{lib}\n{main}\n{r:?} {errors:?}"
            );
        }
    }

    #[test]
    fn renamed_export_works_under_export_name_only() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "lib.js",
            "function square(n) { return n * n; } export { square as sq };",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { sq } from \"./lib.js\"; var r = sq(3);",
        );
        let env = resolve(dir.path(), "main.js").unwrap();
        assert!(env.lookup("sq").is_some(), "sq should be imported");

        let dir2 = tempdir();
        write_file(
            dir2.path(),
            "lib.js",
            "function square(n) { return n * n; } export { square as sq };",
        );
        write_file(
            dir2.path(),
            "main.js",
            "import { square } from \"./lib.js\";",
        );
        let err = resolve(dir2.path(), "main.js")
            .expect_err("importing the local name of a renamed export should fail");
        assert!(format!("{}", err).contains("no export named"));
    }

    #[test]
    fn export_list_undeclared_local_errors() {
        let dir = tempdir();
        write_file(dir.path(), "lib.js", "export { ghost };");
        write_file(dir.path(), "main.js", "import { ghost } from \"./lib.js\";");
        let err =
            resolve(dir.path(), "main.js").expect_err("exporting an undeclared local should error");
        assert!(format!("{}", err).contains("not declared"));
    }

    #[test]
    fn namespace_import_member_access_works() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "lib.js",
            "export function add(a, b) { return a + b; } export const PI = 3.14;",
        );
        write_file(
            dir.path(),
            "main.js",
            "import * as lib from \"./lib.js\"; var s = lib.add(1, 2); var p = lib.PI;",
        );
        check(dir.path(), "main.js").unwrap();
    }

    #[test]
    fn namespace_member_missing_is_module_error() {
        let dir = tempdir();
        write_file(dir.path(), "lib.js", "export const visible = 1;");
        write_file(
            dir.path(),
            "main.js",
            "import * as lib from \"./lib.js\"; var x = lib.bogus;",
        );
        let err = check(dir.path(), "main.js")
            .expect_err("accessing a non-export through a namespace must error");
        assert!(
            format!("{}", err).contains("no export named"),
            "expected 'no export named' error, got: {}",
            err
        );
    }

    #[test]
    fn namespace_preserves_polymorphism_across_uses() {
        let dir = tempdir();
        write_file(dir.path(), "lib.js", "export function id(x) { return x; }");
        write_file(
            dir.path(),
            "main.js",
            "import * as ns from \"./lib.js\"; var n = ns.id(1); var s = ns.id(\"hello\");",
        );
        check(dir.path(), "main.js").expect("namespace polymorphism should resolve");
    }

    #[test]
    fn private_const_not_in_namespace() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "lib.js",
            "const secret = 42; export const visible = \"ok\";",
        );
        write_file(
            dir.path(),
            "main.js",
            "import * as ns from \"./lib.js\"; var s = ns.secret;",
        );
        let err = check(dir.path(), "main.js")
            .expect_err("private bindings must not be reachable through a namespace");
        assert!(format!("{}", err).contains("no export named"));
    }

    #[test]
    fn default_plus_namespace_import_resolves() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "lib.js",
            "export default function greet(name) { return \"hi \" + name; } export const VERSION = \"1.0\";",
        );
        write_file(
            dir.path(),
            "main.js",
            "import greet, * as lib from \"./lib.js\"; var a = greet(\"x\"); var v = lib.VERSION;",
        );
        let env = resolve(dir.path(), "main.js").unwrap();
        assert!(env.lookup("greet").is_some(), "default should bind");
        assert!(env.lookup("lib").is_some(), "namespace should bind");
    }

    // --- §4 re-exports ---

    #[test]
    fn re_export_named_works() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "inner.js",
            "export function add(a, b) { return a + b; }",
        );
        write_file(
            dir.path(),
            "outer.js",
            "export { add } from \"./inner.js\";",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { add } from \"./outer.js\"; var r = add(1, 2);",
        );
        check(dir.path(), "main.js").unwrap();
    }

    #[test]
    fn re_export_renames() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "inner.js",
            "export function add(a, b) { return a + b; }",
        );
        write_file(
            dir.path(),
            "outer.js",
            "export { add as plus } from \"./inner.js\";",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { plus } from \"./outer.js\"; var r = plus(1, 2);",
        );
        check(dir.path(), "main.js").unwrap();

        // The original name `add` is *not* exported by `outer.js`.
        let dir2 = tempdir();
        write_file(
            dir2.path(),
            "inner.js",
            "export function add(a, b) { return a + b; }",
        );
        write_file(
            dir2.path(),
            "outer.js",
            "export { add as plus } from \"./inner.js\";",
        );
        write_file(
            dir2.path(),
            "main.js",
            "import { add } from \"./outer.js\";",
        );
        let err = check(dir2.path(), "main.js")
            .expect_err("renamed re-export should hide the original name");
        assert!(format!("{}", err).contains("no export named"));
    }

    #[test]
    fn re_export_named_missing_in_target_errors() {
        let dir = tempdir();
        write_file(dir.path(), "inner.js", "export const x = 1;");
        write_file(
            dir.path(),
            "outer.js",
            "export { ghost } from \"./inner.js\";",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { ghost } from \"./outer.js\";",
        );
        let err = check(dir.path(), "main.js")
            .expect_err("re-exporting a name the target doesn't have should error");
        assert!(format!("{}", err).contains("no export named"));
    }

    #[test]
    fn re_export_star_excludes_default() {
        // Per ESM, `export *` re-exports all named exports but not `default`.
        let dir = tempdir();
        write_file(
            dir.path(),
            "inner.js",
            "export const a = 1; export const b = 2; export default 999;",
        );
        write_file(dir.path(), "outer.js", "export * from \"./inner.js\";");
        write_file(
            dir.path(),
            "main.js",
            "import { a, b } from \"./outer.js\";",
        );
        check(dir.path(), "main.js").unwrap();

        let dir2 = tempdir();
        write_file(
            dir2.path(),
            "inner.js",
            "export const a = 1; export default 999;",
        );
        write_file(dir2.path(), "outer.js", "export * from \"./inner.js\";");
        write_file(dir2.path(), "main.js", "import x from \"./outer.js\";");
        let err = check(dir2.path(), "main.js")
            .expect_err("`export *` must not propagate the target's default");
        assert!(format!("{}", err).contains("default"));
    }

    #[test]
    fn re_export_star_as_namespace_works() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "inner.js",
            "export function id(x) { return x; }",
        );
        write_file(
            dir.path(),
            "outer.js",
            "export * as inner from \"./inner.js\";",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { inner } from \"./outer.js\"; var n = inner.id(1); var s = inner.id(\"hi\");",
        );
        check(dir.path(), "main.js").unwrap();
    }

    #[test]
    fn re_export_default_named_works() {
        // `export { default } from "./mod.js"` re-exports target's default
        // as our default; `export { default as alias } from` renames it.
        let dir = tempdir();
        write_file(
            dir.path(),
            "inner.js",
            "export default function greet(n) { return \"hi \" + n; }",
        );
        write_file(
            dir.path(),
            "outer.js",
            "export { default } from \"./inner.js\";",
        );
        write_file(
            dir.path(),
            "main.js",
            "import g from \"./outer.js\"; var s = g(\"world\");",
        );
        check(dir.path(), "main.js").unwrap();

        let dir2 = tempdir();
        write_file(dir2.path(), "inner.js", "export default 42;");
        write_file(
            dir2.path(),
            "outer.js",
            "export { default as answer } from \"./inner.js\";",
        );
        write_file(
            dir2.path(),
            "main.js",
            "import { answer } from \"./outer.js\";",
        );
        check(dir2.path(), "main.js").unwrap();
    }

    #[test]
    fn re_export_through_two_hops_works() {
        let dir = tempdir();
        write_file(dir.path(), "a.js", "export const value = 100;");
        write_file(dir.path(), "b.js", "export { value } from \"./a.js\";");
        write_file(dir.path(), "c.js", "export { value } from \"./b.js\";");
        write_file(dir.path(), "main.js", "import { value } from \"./c.js\";");
        check(dir.path(), "main.js").unwrap();
    }

    #[test]
    fn re_export_cycle_is_rejected() {
        let dir = tempdir();
        write_file(dir.path(), "a.js", "export * from \"./b.js\";");
        write_file(dir.path(), "b.js", "export * from \"./a.js\";");
        write_file(dir.path(), "main.js", "import { x } from \"./a.js\";");
        let err = check(dir.path(), "main.js").expect_err("re-export cycle should error");
        assert!(format!("{}", err).contains("circular"));
    }

    // Rosaclef (moving to 276dd1f): an importer of a module that failed
    // reported errors in its own, correct code ("Property 'bank' not found
    // in type Boolean"). The failed module's names are typed `Error`, and a
    // type variable that met one stayed free (`c ? bad : undefined` is
    // `Undefined | α`, `bad[i]` and `bad.find(…)` a fresh `α`), so the
    // first use pinned it (`x && x.f === 1` made it a `Boolean`) and every
    // later use was checked against that.
    #[test]
    fn an_importer_of_a_failed_module_reports_nothing_of_its_own() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "store.js",
            "export const state = { xs: [{ bank: 1, name: \"a\" }] };\nconst oops = 1 - \"s\";",
        );
        write_file(
            dir.path(),
            "main.js",
            r#"import { state } from "./store.js";
/** function f(i: Number, name: String) => Number */
export function f(i, name) {
  const coll = state.xs;
  const pr = coll ? coll.find((x) => x.name === name) : undefined;
  if (pr && pr.bank === 128) return 38;
  const c = state.xs[i];
  if (c && c.name !== "") return 1;
  const d = state.xs.find((x) => x.bank === 1);
  if (d && d.name !== "") return 2;
  const copy = { ...state, more: [] };
  return copy.more.length;
}
"#,
        );
        let mut state = InferState::new();
        let mut errors = Vec::new();
        for entry in ["store.js", "main.js"] {
            let checked = check_entry(
                &mut state,
                crate::builtins::initial_env(),
                &dir.path().join(entry),
            );
            errors.extend(state.take_errors());
            if let Err(e) = checked {
                if !errors.iter().any(|r| format!("{r:?}") == format!("{e:?}")) {
                    errors.push(e);
                }
            }
        }
        let shown: Vec<String> = errors.iter().map(|e| format!("{e}")).collect();
        assert_eq!(shown.len(), 1, "only store.js's own error: {shown:#?}");
        assert!(shown[0].contains("String"), "{shown:#?}");
    }

    // Rosaclef: a module that failed was checked again by each importer,
    // which failed with it (its own code unchecked), and its error was
    // reported once per importer.
    #[test]
    fn a_failed_module_is_checked_once_and_its_importers_still_are() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "lib.js",
            "export const ok = 1;\nexport const bad = 1 - \"s\";",
        );
        write_file(
            dir.path(),
            "a.js",
            "import { ok } from \"./lib.js\";\nexport const a = ok;",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { ok } from \"./lib.js\";\nimport { a } from \"./a.js\";\nconst z = true * 2;",
        );
        let mut state = InferState::new();
        let mut errors = Vec::new();
        for entry in ["main.js", "a.js", "lib.js"] {
            let checked = check_entry(
                &mut state,
                crate::builtins::initial_env(),
                &dir.path().join(entry),
            );
            errors.extend(state.take_errors());
            // As the CLI: the statement list re-raises the first error it
            // recorded.
            if let Err(e) = checked {
                if !errors.iter().any(|r| format!("{r:?}") == format!("{e:?}")) {
                    errors.push(e);
                }
            }
        }
        let shown: Vec<String> = errors.iter().map(|e| format!("{e}")).collect();
        let lib = shown.iter().filter(|e| e.contains("String")).count();
        let main = shown.iter().filter(|e| e.contains("Boolean")).count();
        assert_eq!((lib, main), (1, 1), "{shown:#?}");
    }

    #[test]
    fn cycle_is_rejected() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "a.js",
            "import { x } from \"./b.js\"; export var y = x;",
        );
        write_file(
            dir.path(),
            "b.js",
            "import { y } from \"./a.js\"; export var x = y;",
        );
        write_file(dir.path(), "main.js", "import { y } from \"./a.js\";");
        let err = resolve(dir.path(), "main.js").expect_err("cycle should error");
        assert!(format!("{}", err).contains("circular"));
    }

    // Bug 11 (Rosaclef): a mapped specifier wins over a same-named file.
    #[test]
    fn inty_json_paths_win_over_a_same_named_file() {
        let dir = tempdir();
        std::fs::create_dir_all(dir.path().join("types")).unwrap();
        // An untyped runtime file that happens to match the specifier.
        write_file(dir.path(), "#platform.js", "export const now = 1;");
        write_file(
            dir.path(),
            "types/platform.d.js",
            "/** const now: () => Number */ export const now;",
        );
        write_file(
            dir.path(),
            "inty.json",
            r##"{ "paths": { "#platform": ["./types/platform.d.js"] } }"##,
        );
        write_file(
            dir.path(),
            "main.js",
            "import { now } from \"#platform\"; const t = now() + 0.5;",
        );
        check(dir.path(), "main.js").expect("the mapped .d.js is used");
        assert_eq!(
            resolve_path(dir.path(), "#platform").unwrap(),
            dir.path()
                .join("types/platform.d.js")
                .canonicalize()
                .unwrap()
        );
    }

    #[test]
    fn package_json_imports_resolve_to_the_declaration_file() {
        let dir = tempdir();
        std::fs::create_dir_all(dir.path().join("lib")).unwrap();
        std::fs::create_dir_all(dir.path().join("src")).unwrap();
        write_file(dir.path(), "lib/platform.js", "export const now = () => 0;");
        write_file(
            dir.path(),
            "lib/platform.d.js",
            "/** const now: () => Number */ export const now;",
        );
        write_file(dir.path(), "lib/util.js", "export const two = 2;");
        write_file(
            dir.path(),
            "package.json",
            r##"{ "imports": {
                "#platform": "./lib/platform.js",
                "#util/*": { "node": "./lib/*.js", "default": "./nope/*.js" }
            } }"##,
        );
        write_file(
            dir.path(),
            "src/main.js",
            "import { now } from \"#platform\"; import { two } from \"#util/util\";\n\
             const t = now() + two;",
        );
        check(&dir.path().join("src"), "main.js").expect("package imports resolve");
        assert_eq!(
            resolve_path(&dir.path().join("src"), "#platform").unwrap(),
            dir.path().join("lib/platform.d.js").canonicalize().unwrap()
        );
        // inty.json still wins over package.json.
        write_file(
            dir.path(),
            "inty.json",
            r##"{ "paths": { "#platform": ["./lib/util.js"] } }"##,
        );
        assert_eq!(
            resolve_path(&dir.path().join("src"), "#platform").unwrap(),
            dir.path().join("lib/util.js").canonicalize().unwrap()
        );
    }

    // A module imported by two importers is one module: they share its
    // state (so their uses must agree), and it is checked once.
    #[test]
    fn a_module_is_checked_once_and_shared_by_its_importers() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "store.js",
            "export const state = { items: [] };",
        );
        write_file(
            dir.path(),
            "a.js",
            "import { state } from \"./store.js\"; export function addA() { state.items.push(\"a\"); }",
        );
        write_file(
            dir.path(),
            "b.js",
            "import { state } from \"./store.js\"; export function addB() { state.items.push(1); }",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { addA } from \"./a.js\"; import { addB } from \"./b.js\"; addA(); addB();",
        );
        let src = std::fs::read_to_string(dir.path().join("main.js")).unwrap();
        let program = parse(&src).unwrap();
        let mut state = InferState::new();
        resolve_imports(
            &mut state,
            crate::builtins::initial_env(),
            &program,
            dir.path(),
            &mut HashSet::default(),
        );
        assert!(
            !state.errors.is_empty(),
            "String and Int pushed onto the same shared array must conflict"
        );
        // Agreeing importers: each module is checked once.
        write_file(
            dir.path(),
            "b.js",
            "import { state } from \"./store.js\"; export function addB() { state.items.push(\"b\"); }",
        );
        let mut state = InferState::new();
        resolve_imports(
            &mut state,
            crate::builtins::initial_env(),
            &program,
            dir.path(),
            &mut HashSet::default(),
        );
        assert!(state.errors.is_empty());
        assert_eq!(
            state.module_cache.len(),
            3,
            "store.js, a.js, b.js once each"
        );
    }

    // An imported module's integer-literal field is decided by its
    // importers' uses, as in one file.
    #[test]
    fn an_exported_literal_field_is_decided_by_its_importers() {
        let dir = tempdir();
        write_file(
            dir.path(),
            "store.js",
            "export const view = { start: 0, count: 0 };",
        );
        write_file(
            dir.path(),
            "main.js",
            "import { view } from \"./store.js\";\n\
             view.start = 0.5;\n\
             const xs = [\"a\"];\n\
             const x = xs[view.count];",
        );
        check(dir.path(), "main.js").expect("start and count are Numbers");
    }

    /// A project with an `inty.json` listing `types/app.d.js` as a lib.
    fn project_with_lib(lib: &str) -> TempDir {
        let dir = tempdir();
        std::fs::create_dir_all(dir.path().join("types")).unwrap();
        std::fs::create_dir_all(dir.path().join("src/deep")).unwrap();
        write_file(dir.path(), "types/app.d.js", lib);
        write_file(
            dir.path(),
            "inty.json",
            r#"{ "libs": ["./types/app.d.js"] }"#,
        );
        dir
    }

    const ITEM_LIB: &str = "/** type Item = {label: String} */\n\
                            /** const none: Item[] */ const none;\n";

    /// Check the entry at `path` as `inty FILE` and the language server
    /// do: the environment from `program_env`, then the program.
    fn check_entry_file(path: &Path) -> Vec<String> {
        let source = std::fs::read_to_string(path).unwrap();
        let lang = crate::frontends::Language::JavaScript;
        let program = crate::frontends::parse(lang, &source).unwrap();
        let mut state = InferState::new();
        let base = crate::builtins::initial_env();
        let env =
            crate::frontends::program_env(&mut state, base, &program, lang, Some(path)).unwrap();
        let _ = state.infer_program_with_env(&env, &program);
        state.take_errors().iter().map(|e| e.to_string()).collect()
    }

    #[test]
    fn inty_json_libs_declare_the_project_s_types_and_globals() {
        let dir = project_with_lib(ITEM_LIB);
        // The nearest inty.json above the file, however deep.
        let main = write_file(
            dir.path(),
            "src/deep/main.js",
            "/** function first(xs: Item[]) => String */\n\
             function first(xs) { return xs[0].label; }\n\
             const s = first(none);\n",
        );
        assert_eq!(check_entry_file(&main), Vec::<String>::new());

        // Without the config the names are unknown.
        std::fs::remove_file(dir.path().join("inty.json")).unwrap();
        let errors = check_entry_file(&main);
        assert!(
            errors.iter().any(|e| e.contains("Item")),
            "an unknown Item is reported: {errors:?}"
        );
    }

    #[test]
    fn entries_of_one_project_load_its_libs_once() {
        let dir = project_with_lib(ITEM_LIB);
        let a = write_file(dir.path(), "src/a.js", "const a = none;\n");
        let b = write_file(dir.path(), "src/deep/b.js", "const b = none;\n");
        let mut state = InferState::new();
        let base = crate::builtins::initial_env();
        for entry in [&a, &b] {
            check_entry(&mut state, base.clone(), entry).unwrap();
        }
        assert!(state.take_errors().is_empty());
        assert_eq!(state.project_libs.len(), 1);
        // One load: the lib's text is registered once.
        let loads = state
            .sources
            .files()
            .filter(|(path, _)| path.ends_with("app.d.js"))
            .count();
        assert_eq!(loads, 1);
    }

    #[test]
    fn a_lib_s_errors_are_its_own_and_the_rest_of_it_is_kept() {
        let dir = project_with_lib(
            "/** type Item = {label: String} */\n\
             /** const none: Item[] */ const none;\n\
             const broken = 1 - {};\n",
        );
        let main = write_file(dir.path(), "main.js", "const n = none;\n");
        let mut state = InferState::new();
        let source = std::fs::read_to_string(&main).unwrap();
        let program = parse(&source).unwrap();
        let env = crate::frontends::program_env(
            &mut state,
            crate::builtins::initial_env(),
            &program,
            crate::frontends::Language::JavaScript,
            Some(&main),
        )
        .unwrap();
        assert!(
            env.lookup("none").is_some(),
            "what of the lib checks is kept"
        );
        let located = state.take_located_errors();
        assert_eq!(located.len(), 1, "{located:?}");
        let source = located[0]
            .source
            .as_ref()
            .expect("reported against the lib");
        assert!(source.path.ends_with("app.d.js"), "{}", source.path);
    }

    #[test]
    fn a_lib_that_does_not_read_is_reported_against_the_entry() {
        let dir = tempdir();
        write_file(dir.path(), "inty.json", r#"{ "libs": ["./missing.d.js"] }"#);
        let main = write_file(dir.path(), "main.js", "const n = 1;\n");
        let errors = check_entry_file(&main);
        assert!(
            errors.len() == 1 && errors[0].contains("cannot read lib"),
            "{errors:?}"
        );
    }

    fn tempdir() -> TempDir {
        TempDir::new()
    }

    struct TempDir {
        path: PathBuf,
    }
    impl TempDir {
        fn new() -> Self {
            let base = std::env::temp_dir();
            let pid = std::process::id();
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let path = base.join(format!("inty-test-{}-{}", pid, nanos));
            std::fs::create_dir_all(&path).unwrap();
            TempDir { path }
        }
        fn path(&self) -> &Path {
            &self.path
        }
    }
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.path);
        }
    }

    /// An import that fails (a path that doesn't resolve, a name the
    /// module doesn't export) is reported, binds its names to `Error`,
    /// and the importer is still checked: its own error is reported too.
    #[test]
    fn a_failed_import_does_not_stop_the_importer() {
        let dir = tempdir();
        write_file(dir.path(), "lib.js", "export const one = 1;");
        let src = "import { a } from \"./missing.js\";\n\
                   import { nope, one } from \"./lib.js\";\n\
                   const n = one + 1;\n\
                   const bad = n - {};\n";
        let program = parse(src).unwrap();
        let mut state = InferState::new();
        let env = resolve_imports(
            &mut state,
            crate::builtins::initial_env(),
            &program,
            dir.path(),
            &mut HashSet::default(),
        );
        assert_eq!(
            state.apply_subst(&env.lookup("one").unwrap().body.ty),
            Type::Number
        );
        let _ = state.infer_program_with_env(&env, &program);
        let shown: Vec<String> = state.take_errors().iter().map(|e| e.to_string()).collect();
        assert_eq!(shown.len(), 3, "{shown:?}");
        assert!(shown[0].contains("cannot resolve import"), "{shown:?}");
        assert!(shown[1].contains("no export named \"nope\""), "{shown:?}");
        assert!(shown[2].contains("Cannot unify"), "{shown:?}");
    }

    /// Type-check `src` as a program's main module, like the CLI does
    /// (imports, inference with recovered errors counted, constraints).
    fn check_main(src: &str) -> Result<(), String> {
        let dir = tempdir();
        write_file(dir.path(), "main.js", src);
        let program = parse(src).map_err(|e| e.to_string())?;
        let mut state = InferState::new();
        let env = resolve_imports(
            &mut state,
            crate::builtins::initial_env(),
            &program,
            dir.path(),
            &mut HashSet::default(),
        );
        state
            .infer_program_with_env(&env, &program)
            .map_err(|e| e.to_string())?;
        if let Some(e) = state.errors.first() {
            return Err(e.to_string());
        }
        state.resolve_constraints().map_err(|e| e.to_string())
    }

    #[test]
    fn node_builtin_modules_type_check() {
        let ok = [
            // Named imports, with and without the `node:` prefix.
            "import { readFileSync, writeFileSync } from \"node:fs\";\n\
             const s = readFileSync(\"in.txt\", \"utf8\");\n\
             writeFileSync(\"out.txt\", s.toUpperCase());",
            "import { existsSync, appendFileSync } from \"fs\";\n\
             if (existsSync(\"log\")) appendFileSync(\"log\", \"x\");",
            // `process` as a default import, and its parts as named ones.
            "import process from \"node:process\";\n\
             const n = process.argv.slice(2).length * 2;\n\
             process.stdout.write(\"x\");\n\
             process.exit(n);",
            "import { argv, stderr } from \"node:process\";\n\
             stderr.write(argv[0]);",
            "import * as fs from \"node:fs\";\nconst t = fs.readFileSync(\"a\", \"utf-8\").length;",
        ];
        for src in ok {
            check_main(src).unwrap_or_else(|e| panic!("{}\n{}", src, e));
        }
        let bad = [
            // `readFileSync` returns a string only with an encoding.
            "import { readFileSync } from \"node:fs\";\nreadFileSync(\"a\");",
            "import { readFileSync } from \"node:fs\";\nreadFileSync(\"a\", \"latin1\");",
            "import { readFileSync } from \"node:fs\";\nreadFileSync(\"a\", \"utf8\") * 2;",
            // Not exported.
            "import { nope } from \"node:fs\";",
            // Wrong argument types.
            "import { writeFileSync } from \"node:fs\";\nwriteFileSync(\"a\", 1);",
            "import process from \"node:process\";\nprocess.exit(\"1\");",
            "import process from \"node:process\";\nprocess.stdout.write(1);",
            // Not a module inty ships.
            "import { spawn } from \"node:child_process\";",
        ];
        for src in bad {
            assert!(check_main(src).is_err(), "should be rejected:\n{}", src);
        }
    }
}
