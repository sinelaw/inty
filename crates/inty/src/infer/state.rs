//! Inference state management.
//!
//! This module provides the `InferState` struct which tracks:
//! - Fresh variable generation
//! - Current substitution
//! - Named recursive type definitions
//! - Pending type class constraints

use crate::fxhash::HashMap;

use super::var_table::{TrailMark, VarTable};
use super::InferResult;

/// Erase flex-var ids and presence-var ids to a single canonical
/// form so two types that differ only in unification-variable
/// naming compare equal. Used by the debug-only mirror-invariant
/// probe in [`InferState::assert_mirror_consistent`]; production
/// builds don't reference it.
#[cfg(debug_assertions)]
fn structural_norm(ty: &Type) -> Type {
    match ty {
        Type::Var(TVarName::Flex(_)) => Type::Var(TVarName::Flex(0)),
        Type::Var(TVarName::Skolem(id)) => Type::Var(TVarName::Skolem(*id)),
        Type::Func {
            this_type,
            params,
            ret,
        } => Type::Func {
            this_type: this_type.as_ref().map(|t| Box::new(structural_norm(t))),
            params: params
                .iter()
                .map(|p| crate::types::FuncParam {
                    presence: p.presence.clone(),
                    ty: structural_norm(&p.ty),
                    name: p.name.clone(),
                })
                .collect(),
            ret: Box::new(structural_norm(ret)),
        },
        Type::Row(row) => Type::Row(crate::types::RowType {
            props: row
                .props
                .iter()
                .map(|(k, e)| {
                    (
                        k.clone(),
                        // Normalise each presence to either Pre/Abs or a
                        // single canonical Var so the probe doesn't fire
                        // on differently-named presence vars.
                        e.map(
                            &mut |p| match p {
                                crate::types::Presence::Var(_) => {
                                    crate::types::Presence::Var(crate::types::PVarName::Flex(0))
                                }
                                other => other.clone(),
                            },
                            structural_norm(&e.ty),
                        ),
                    )
                })
                .collect(),
            tail: match &row.tail {
                crate::types::RowTail::Open(TVarName::Flex(_)) => {
                    crate::types::RowTail::Open(TVarName::Flex(0))
                }
                other => other.clone(),
            },
        }),
        Type::Array(elem) => Type::Array(Box::new(structural_norm(elem))),
        Type::Maybe(z, elem) => Type::Maybe(*z, Box::new(structural_norm(elem))),
        Type::Promise(inner) => Type::Promise(Box::new(structural_norm(inner))),
        Type::Map(value) => Type::Map(Box::new(structural_norm(value))),
        Type::Tuple(elems) => Type::Tuple(elems.iter().map(structural_norm).collect()),
        Type::Named(id, args) => Type::Named(*id, args.iter().map(structural_norm).collect()),
        Type::Union(members) => Type::Union(members.iter().map(structural_norm).collect()),
        other => other.clone(),
    }
}
use crate::error::{IntyError, LocatedError, SourceFile, TypeOrigin};
use crate::span::Span;
use crate::types::{
    ClassName, LitValue, QualType, RowTail, Subst, Substitutable, TVarId, TVarName, TidyEnv, Type,
    TypeDef, TypeId, TypePred, TypeScheme,
};

/// Type class definition with instances.
#[derive(Debug, Clone)]
pub struct TypeClass {
    pub name: ClassName,
    pub instances: Vec<TypeScheme>,
}

/// A pending constraint that needs to be resolved.
#[derive(Debug, Clone)]
pub struct PendingConstraint {
    pub pred: TypePred,
    pub span: Span,
    /// Which constraint this is (copies share it), for remembering what
    /// its types reach ([`InferState::pending_constraint_reaches`]).
    id: u64,
    /// The free root its head was last found waiting on, with the
    /// generation of `InferState::waiting` it was found in
    /// (`simplify_has_props`).
    pub(crate) waits: std::cell::Cell<Option<(crate::types::TVarId, u64)>>,
}

impl PendingConstraint {
    pub fn new(pred: TypePred, span: Span) -> Self {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        PendingConstraint {
            pred,
            span,
            id: NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
            waits: std::cell::Cell::new(None),
        }
    }
}

/// Equal constraints are the same requirement, whichever was posed.
impl PartialEq for PendingConstraint {
    fn eq(&self, other: &Self) -> bool {
        self.pred == other.pred && self.span == other.span
    }
}

/// How long checking one top-level declaration took (`--timings`): a
/// statement, or a group of (mutually recursive) function declarations.
#[derive(Debug, Clone)]
pub struct DeclTiming {
    /// `function f`, `const a, b`, … or `statement`.
    pub name: String,
    /// Where it is (a `SourceMap` span for an imported module's).
    pub span: Span,
    pub time: std::time::Duration,
}

/// A non-fatal diagnostic raised during inference. Warnings are
/// collected on `InferState` and surfaced after inference completes;
/// they do not abort type-checking.
#[derive(Debug, Clone)]
pub struct InferWarning {
    pub span: Span,
    pub message: String,
}

/// User-facing knobs for inference behaviour.
///
/// The defaults match inty's previous hardcoded behaviour so that
/// `InferConfig::default()` is a drop-in for callers that don't care
/// about policy. Each field is documented with what's affected when
/// the flag is flipped.
#[derive(Clone, Debug)]
pub struct InferConfig {
    /// Emit a non-fatal warning when a `switch` lacks a `default` arm
    /// and doesn't cover every literal of a closed-union discriminant.
    /// Default: `true` (matches phase-6 design-doc behaviour).
    pub exhaustiveness_warnings: bool,

    /// Generalise mutable container literals (arrays / objects) bound
    /// with `var` if all their elements are syntactic values. Default:
    /// `false` (the value-restriction default), matching what inty
    /// shipped before this knob existed. Setting to `true` is unsound
    /// in the presence of indexed assignment — the option exists so
    /// the meta-tests can exercise the looser regime.
    pub generalize_mutable_var_containers: bool,
}

impl Default for InferConfig {
    fn default() -> Self {
        InferConfig {
            exhaustiveness_warnings: true,
            generalize_mutable_var_containers: false,
        }
    }
}

/// For each use of a polymorphic binding (keyed by its span), how its
/// quantified variables were instantiated.
pub type Instantiations = HashMap<(usize, usize), Vec<(TVarName, Type)>>;

/// [`InferState::pending_constraint_reaches`]'s last answer.
#[derive(Debug)]
struct ConstraintReaches {
    /// The substitution's trail, and version, it was found at.
    stamp: crate::types::subst::SubstStamp,
    version: u64,
    /// The constraints it was found for, each with its types' reaches.
    ids: Vec<u64>,
    reaches: std::sync::Arc<Vec<std::sync::Arc<Vec<crate::types::subst::Reach>>>>,
    /// What is kept to bring it up to date.
    index: ReachIndex,
}

/// The constraints' reaches kept by [`InferState::pending_constraint_reaches`]
/// (by constraint id: some may have left the pool since), with, for each
/// free variable and presence in one, the constraints whose reaches hold
/// it: when it is bound, only theirs change.
#[derive(Debug, Default)]
struct ReachIndex {
    by_id: HashMap<u64, std::sync::Arc<Vec<crate::types::subst::Reach>>>,
    watch: HashMap<TVarName, Vec<u64>>,
    pwatch: HashMap<crate::types::PVarName, Vec<u64>>,
}

impl ReachIndex {
    /// Constraint `id`'s reaches, `rs`, watched.
    fn watch_all(&mut self, id: u64, rs: &[crate::types::subst::Reach]) {
        for r in rs {
            for v in &r.vars {
                self.watch.entry(v.clone()).or_default().push(id);
            }
            for p in &r.pvars {
                self.pwatch.entry(p.clone()).or_default().push(id);
            }
        }
    }
}

/// The index of [`InferState::unroll_named`]'s memo: the named type, and
/// its first argument's variable when it is one.
type UnrollKey = (TypeId, Option<TVarId>);

fn unroll_key(id: TypeId, args: &[Type]) -> UnrollKey {
    let first = match args.first() {
        Some(Type::Var(v)) => Some(v.id()),
        _ => None,
    };
    (id, first)
}

/// What a pending optional presence (`pending_optional_params`) belongs
/// to: a function's parameter (its position, from 0) or a record's field.
#[derive(Clone, Debug)]
pub(crate) enum OptionalSlot {
    Param(usize),
    Field(String),
}

impl OptionalSlot {
    /// The expected and found sides of the mismatch when a use that
    /// `passed` (filled the parameter, wrote the field) or didn't
    /// disagrees with how the presence was decided since.
    fn mismatch(&self, passed: bool) -> (String, String) {
        match (self, passed) {
            (OptionalSlot::Param(i), true) => (
                format!("a function that takes argument {}", i + 1),
                "one that takes fewer".to_string(),
            ),
            (OptionalSlot::Param(i), false) => (
                format!("a function that may be called without argument {}", i + 1),
                "one that requires it".to_string(),
            ),
            (OptionalSlot::Field(f), true) => (
                format!("a record without the field '{f}' (decided elsewhere)"),
                format!("one that has '{f}'"),
            ),
            (OptionalSlot::Field(f), false) => (
                format!("a record with the field '{f}' (decided elsewhere)"),
                format!("one without '{f}'"),
            ),
        }
    }
}

/// Inference state tracking type variables, substitution, and constraints.
pub struct InferState {
    /// Counter for generating fresh type variables.
    name_source: TVarId,

    /// Counter for generating fresh presence variables (Remy '94).
    /// Lives in a namespace separate from `name_source`.
    pvar_source: crate::types::PVarId,

    /// Current substitution from unification.
    pub main_subst: Subst,

    /// Union-Find variable table mirroring `main_subst` (Step 2 of
    /// `docs/destructive-unification-plan.md`). Every write to
    /// `main_subst` (`extend_subst`, `rebind_var`) is mirrored here;
    /// every rollback site (`subsume`, `subsume_either`, `join`)
    /// snapshots the trail alongside cloning `main_subst` and
    /// restores both on failure. Reads still go through `main_subst`
    /// — Step 3 of the plan flips them over to
    /// `crate::infer::zonk::zonk(&mut state.var_table, ...)`,
    /// dropping `main_subst` when every reader has migrated.
    pub var_table: VarTable,

    /// Named type definitions for recursive types.
    pub named_types: HashMap<TypeId, TypeDef>,

    /// Counter for generating fresh type IDs.
    type_id_source: TypeId,

    /// Type class definitions.
    pub type_classes: HashMap<ClassName, TypeClass>,

    /// Pending type class constraints to resolve.
    pub pending_constraints: Vec<PendingConstraint>,

    /// The container of the computed member inferred last
    /// (`infer_computed_member`), so an assignment to `c[i]` can require
    /// `c` to take stores (`IndexWrite`).
    pub(crate) last_index_container: Option<Type>,
    /// The receiver of the member inferred last (`infer_member`), so an
    /// assignment to `r.p` can require `r` to take stores (`FieldWrite`).
    pub(crate) last_member_receiver: Option<Type>,
    /// The rigid variables `catch (e)` gives a caught exception, for the
    /// diagnostic when one is used at a concrete type.
    pub(crate) caught_exceptions: crate::fxhash::HashSet<crate::types::TVarId>,
    /// The span of the test of the last arm of an `if (p) … else if (t) …`
    /// chain, one with no `else` of its own, while it is checked, when `t`
    /// and `p` compare one operand with a literal and `p` wasn't always
    /// true: `t` then names the one case left (`kind === "b"`), and isn't
    /// reported as always true (see `infer_stmt_if`).
    pub(crate) last_else_if_test: Option<Span>,
    /// Whether the last test `infer_branching_test_facts` checked was
    /// reported as always true.
    pub(crate) last_test_always_true: bool,
    /// The program's reads that may be of `undefined` (a `let x;` or a
    /// `var` read before it may be assigned, `ast::tdz::TdzReport`), by
    /// span: of the binding's type or `undefined`.
    pub(crate) maybe_unassigned: crate::fxhash::HashSet<(usize, usize)>,
    /// The last program checked's exports that may still be unassigned when
    /// it has run (`ast::tdz::TdzReport`): `undefined` or a value to an
    /// importer.
    pub(crate) unassigned_exports: crate::fxhash::HashSet<String>,
    /// The spans of the property reads of a field whose presence was a
    /// variable when read (an optional field, `x?: T`), which give
    /// `T | Undefined` (`read_field_entry`): what the Lean model's lowering
    /// (`model_wire`) writes as its read of a field that may be left out.
    pub optional_reads: crate::fxhash::HashSet<(usize, usize)>,
    /// The type of every caught value (`catch (e)`, a promise's
    /// `.catch((e) => …)`): one rigid type, so that the values two
    /// handlers catch are of one type (`thrown_type`).
    pub(crate) thrown: Option<crate::types::TVarId>,
    /// Presence variables of a program's own function's optional
    /// parameters (`b = 2`, `b?: T`, a rest parameter's): never decided
    /// absent. A function value standing for one of fewer parameters may
    /// still be passed the argument (a slot whose type takes fewer
    /// arguments than it passes, as a callback's often does), and the body
    /// would then see it at the wrong type. A direct call that leaves the
    /// argument out doesn't decide the presence (`fill_optional_params`).
    /// Kept through bindings and copies (instantiation).
    pub(crate) never_absent: crate::fxhash::HashSet<crate::types::PVarId>,
    /// A polymorphic function annotation's type parameters, by name, keyed
    /// by the annotation's span (see `check_function_annotation`, which
    /// makes them aliases of their skolems inside the body).
    pub(crate) annotation_type_params:
        crate::fxhash::HashMap<crate::span::Span, Vec<(String, crate::types::TVarName)>>,
    /// Whether member reads record `last_member_receiver` and
    /// `last_index_container` (while a store's target is checked).
    pub(crate) recording_member_receiver: bool,
    /// The free variables of the bindings of every imported module
    /// checked so far (see [`Self::importer_reachable_vars`]).
    imported_roots: crate::infer::EnvFree,
    /// The pending constraints' reaches (see
    /// [`Self::pending_constraint_reaches`]), with what they were found
    /// for.
    constraint_reaches: std::cell::RefCell<Option<ConstraintReaches>>,
    /// What the pending constraints' heads were found waiting on
    /// (`PendingConstraint::waits`) is of this generation, found at this
    /// mark of the union-find table: the next one if a restore went
    /// below it since (`simplify_has_props`).
    pub(crate) waiting: (u64, usize),
    /// Each named type's unrollings (see [`Self::unroll_named`]), by
    /// arguments: a type unrolled at the same arguments is the same type,
    /// so the same copy. Indexed by the type and its first argument's
    /// variable (a class's instances each have their own), so a lookup
    /// compares the arguments of few. In order made, for a snapshot's
    /// restore to take back those made since (their bindings are undone).
    unrolled: HashMap<UnrollKey, Vec<(Vec<Type>, Type)>>,
    unrolled_log: Vec<UnrollKey>,

    /// Inferred types for declarations, keyed by span start position.
    /// Used for decorating the AST with type annotations.
    pub decl_types: HashMap<usize, Type>,

    /// Generalised schemes for declarations whose binding was
    /// generalised (`var`, `function`, etc. at top level or inside
    /// nested scopes). Keyed by span start position, parallel to
    /// `decl_types`. Lets the LSP/inlay-hint path surface type-class
    /// predicates (`where Plus a`) even after the enclosing scope's
    /// env has been discarded.
    pub decl_schemes: HashMap<usize, TypeScheme>,

    /// Synthesised type of every expression, keyed by the expression's
    /// `(span.start, span.end)`. `None` (the default) records nothing;
    /// set it to `Some(HashMap::default())` before inference to opt in.
    /// Types are stored unsubstituted — read them through
    /// [`Self::flatten_type`] after inference completes. Used by code
    /// generators that need a type for every node, not just bindings.
    pub expr_types: Option<HashMap<(usize, usize), Type>>,

    /// How each reference to a polymorphic binding was instantiated,
    /// keyed by the identifier's `(span.start, span.end)`: the scheme's
    /// quantified variables paired with the fresh types that replaced
    /// them at that use. `None` (the default) records nothing. Together
    /// with [`Self::expr_types`] this lets a code generator monomorphise
    /// — emit one copy of a polymorphic function per concrete
    /// instantiation — without re-running inference.
    pub instantiations: Option<Instantiations>,

    /// Type origins for error reporting.
    pub type_origins: HashMap<TVarName, TypeOrigin>,
    /// The variables of `type_origins` with an origin that makes a
    /// function a method ([`TypeOrigin::makes_method`]: a call that
    /// passes its object as `this`, a body that reads `this`) whose
    /// class may still be bound to a recursive type: see
    /// [`Self::method_origins`].
    pub(crate) method_origin_vars: Vec<crate::types::TVarId>,
    /// For a recursive type made when a function's `this` was bound to
    /// its object (`create_recursive_type`): what made the function a
    /// method. A generalised type keeps the recursive type, not the
    /// variables the origins are recorded on.
    pub(crate) rec_origins: HashMap<crate::types::TypeId, Vec<TypeOrigin>>,
    /// The fields a property read added to an open record (`o.name`, with
    /// `o` of a type not known yet): the tail the record had then, the
    /// field, and the read. A generalised record keeps its tail, not the
    /// variable the field's origin is on: see [`Self::row_member_origin`].
    pub(crate) row_field_origins: Vec<(crate::types::TVarId, String, TypeOrigin)>,
    /// The fields of the object literals `const`s are bound to: each
    /// field's path (`a.b` for a field of a nested literal), its span,
    /// and, for a function, whether it reads `this`. A mismatch in a
    /// member of a value passed by name points at the field.
    pub(crate) literal_fields:
        HashMap<crate::ast::resolve::BindingId, std::sync::Arc<Vec<LiteralField>>>,

    /// Non-fatal warnings collected during inference.
    /// Currently used by switch-exhaustiveness; consumers can iterate
    /// over them after inference completes.
    pub warnings: Vec<InferWarning>,

    /// Errors accumulated during inference. The `Type::Error` recovery
    /// path lets `infer_stmt_list` keep going after a failed
    /// statement, so multiple errors can surface from a single
    /// inference run. The public `infer_program*` API still returns
    /// the first error via `Result::Err` for backwards compatibility;
    /// consumers wanting the full set (e.g. the CLI) drain this vec
    /// after the call completes.
    pub errors: Vec<IntyError>,

    /// The environment a program left behind when its inference
    /// collected errors: `infer_program*` then returns the first error
    /// and drops the env, though recovery (failed bindings bound to
    /// `Type::Error`) built one for every statement. Set by
    /// `infer_program_with_env` on that path; read it with
    /// [`InferState::take_env_after_errors`].
    pub(in crate::infer) env_after_errors: Option<crate::infer::TypeEnv>,

    /// Parallel to `errors`: the source file each error's span indexes
    /// into, or `None` for the entry source. Kept in lockstep with
    /// `errors` through `push_error` / `take_errors`, so a diagnostic
    /// raised while checking an imported module renders against that
    /// module rather than the entry file.
    error_sources: Vec<Option<SourceFile>>,

    /// The source file errors are currently attributed to. Set by the
    /// module loader while inferring an imported module and restored
    /// afterwards; `None` means the entry source.
    current_source: Option<SourceFile>,
    /// The span ranges of imported modules (see `SourceMap`).
    pub sources: crate::error::SourceMap,
    /// Nesting of [`Self::quietly`]: while positive, a failed unification
    /// is being speculated and its error will be discarded.
    pub(crate) quiet: u32,
    /// How many imported modules are being checked (nested).
    pub module_depth: usize,
    /// `--timings`: when `Some`, the time each top-level declaration of
    /// every program took (see [`DeclTiming`]).
    pub timings: Option<Vec<DeclTiming>>,
    /// `--timings`: each module's own checking time (its imports
    /// excluded), in the order they finished.
    pub module_timings: Vec<(String, std::time::Duration)>,
    /// Nesting of `infer_stmt_list` within the current program: 1 is its
    /// top level.
    pub(in crate::infer) stmt_list_depth: usize,
    /// Time top-level function groups took while a top-level statement
    /// was being checked (so the statement's own time excludes them).
    pub(in crate::infer) timing_nested: std::time::Duration,
    /// Modules checked so far this run, by canonical path: their
    /// environments and export tables (see `modules::load_imported`).
    pub module_cache:
        HashMap<std::path::PathBuf, (crate::infer::TypeEnv, crate::modules::ExportTable)>,
    /// Modules that failed this run, by canonical path: reported once,
    /// and not checked again by a later importer (see
    /// `modules::resolve_imports`).
    pub failed_modules: crate::fxhash::HashSet<std::path::PathBuf>,
    /// The environment each project's libs were loaded into this run, by
    /// its canonical `inty.json` path (see `modules::with_project_libs`).
    pub project_libs:
        HashMap<std::path::PathBuf, (crate::infer::TypeEnv, HashMap<String, AliasDef>)>,
    /// The type names each module checked this run declares, and what a
    /// module's scope starts from (see `modules::TypeScopes`).
    pub(crate) type_scopes: crate::modules::TypeScopes,

    /// Policy knobs. See `InferConfig`.
    pub config: InferConfig,

    /// User-defined generic type aliases, keyed by the alias name.
    /// Each entry stores its type-parameter list (as fresh skolemised
    /// variable IDs introduced when the alias body was first parsed)
    /// and the parsed body type. Application is by capture-avoiding
    /// substitution: instantiate fresh copies of the parameters, walk
    /// the body cloning structure, and substitute argument types in
    /// for the parameters.
    pub type_aliases: HashMap<String, AliasDef>,
    /// The aliases the standard library declares (`ArrayBuffer`,
    /// `Iterator`, …), as loaded: the rules that make one of its types
    /// (a generator's iterator, a typed array's buffer) take it from here,
    /// so a program's own alias of the same name doesn't stand in for it.
    pub stdlib_aliases: HashMap<String, AliasDef>,

    /// Names of factory functions a frontend lowered a `class` to and
    /// which should be branded nominally (from `Program::class_brands`).
    /// When a function decl in this set is generalised, its inferred
    /// return row is wrapped in a fresh brand. Empty unless a frontend
    /// emits nominal classes.
    pub class_brand_names: crate::fxhash::HashSet<String>,

    /// Brand ids minted for each nominal class, keyed by class name.
    /// Populated as factories are branded; lets `isinstance`-style
    /// checks map a class name back to its brand. See
    /// `docs/pyi-import-mapping.md` §8.
    pub class_brand_ids: HashMap<String, TypeId>,
    /// The `switch` statements that always take some case: those with a
    /// `default`, and those whose cases cover every value of a finite
    /// discriminant. `definitely_returns` reads it once a body is inferred.
    pub exhaustive_switches: crate::fxhash::HashSet<crate::span::Span>,
    /// Set just before a member of an object literal or class (a method,
    /// a getter, a field holding a function literal) is inferred, and taken
    /// by that function's body: what never completes there returns `never`,
    /// not a type variable, as the object's type holds the member
    /// monomorphically (each use would otherwise fix it).
    pub(crate) member_function: bool,
    /// The function literal checked next has a declared type: it is a
    /// field of an object literal checked against a record type, or the
    /// initialiser of a binding with an annotation (`const f: (n: Number,
    /// m?: Number) => R = …`). A parameter that type declares optional is
    /// optional to its callers, and `T | Undefined` in the body. (A
    /// callback's optional parameter, the index of `xs.map`'s, says only
    /// that the callback may take fewer, so this is set for these only.)
    pub(crate) declared_function: bool,
    /// The array type a call being checked is expected to give (`E[]`),
    /// for `infer_call` to take before it checks the arguments (see
    /// `InferState::expect_array_result`).
    pub(crate) call_expected: Option<Type>,
    /// Set just before a method with an annotation is inferred, and taken
    /// by it: the annotation's type is called with the method's own
    /// `this` unless it says (`this: T`), as a TypeScript method
    /// signature is, where a function's annotation without `this:` says
    /// the function uses none.
    pub(crate) annotated_method: bool,
    /// The spans of the factory functions `class` declarations lowered to
    /// (`Program::class_decls`): typed where they stand, not hoisted.
    pub class_decls: crate::fxhash::HashSet<crate::span::Span>,
    /// Brand ids allocated for a program's classes before its aliases
    /// are parsed (see `infer_program_with_env`), taken by the class's
    /// factory when it is branded.
    pub reserved_class_ids: HashMap<String, TypeId>,
    /// The object literal each top-level class lowers to (its instance),
    /// by its span, with the class's name: while its members are
    /// inferred, the class's reserved type is that instance (see
    /// `infer_object_members`).
    pub(in crate::infer) class_instances: HashMap<(usize, usize), String>,
    /// The `this` of each method call being inferred whose callee isn't
    /// known yet, innermost last: left waiting, as the call will leave it
    /// (`pending_receivers`), by a call of the same callee in its
    /// arguments.
    pub(in crate::infer) calls_waiting_this: Vec<Type>,
    /// The classes whose type is still their instance being inferred (not
    /// branded yet; see `provisional_class_type`).
    pub(in crate::infer) provisional_classes: crate::fxhash::HashSet<TypeId>,
    /// Each generic class's parameters: what its type without arguments
    /// is, as its group made it before it was branded (the group's one
    /// instance of it; see `complete_class_args`).
    pub(in crate::infer) class_params: HashMap<TypeId, Vec<TVarName>>,
    /// Each provisional class's instance record, as its literal made it,
    /// for branding the class (`brand_class_factory`).
    pub(in crate::infer) class_records: HashMap<TypeId, Type>,
    /// `then` / `catch` callback results waiting for their call to
    /// settle them: `(callback result, promised value, which argument
    /// the callback is)`. See `builtins::promise_method_type`.
    pub(crate) promise_results: Vec<(Type, Type, usize)>,
    /// The `this` of a callee called detached (`f()`) that wasn't known
    /// at the call, with the call's span and the callee's name: settled
    /// when it is (`settle_detached`), at the latest as `Undefined`.
    pub(crate) pending_detached: Vec<(Type, Span, String)>,
    /// The `this` of a callee called as a method (`o.f()`) that wasn't
    /// known at the call, with the receiver and the call's span: settled
    /// when it is (`settle_receivers`), at the latest as a function that
    /// uses no `this`, or a method of the receiver (`PendingReceiver`).
    pub(crate) pending_receivers: Vec<PendingReceiver>,
    /// Whether the expression about to be inferred is only tested for truth
    /// (the test of an `if`, an operand of one's `&&`): then the type of an
    /// `a && b` doesn't matter, only that its operands may be tested.
    /// Taken by `infer_binary`.
    pub(crate) only_tested: bool,
    /// The environment the right operand of the `&&` or `||` inferred
    /// last was inferred in (see `infer_binary`).
    pub(crate) right_operand_env: Option<crate::infer::TypeEnv>,
    /// The parts of the literal being checked by a `ClassName::Literal`,
    /// which kind of function literal each is, and their types
    /// (`HeldLiteral`).
    pub(crate) literal_parts: Vec<(Option<crate::types::LiteralFn>, Type)>,
    /// The `this` variables of functions whose bodies mention `this`
    /// (methods, by the rule that a body says whether a function is
    /// one): see `settle_receivers`.
    pub(crate) method_this_vars: Vec<crate::types::TVarId>,
    /// Parameters with an undecided presence (declared optional) that a
    /// call filled (`true`) or skipped (`false`) without deciding them
    /// (`fill_optional_params`): settled by `settle_optional_params`.
    pub(crate) pending_optional_params: Vec<(crate::types::PVarName, bool, Span, OptionalSlot)>,
    /// Which declaration each identifier refers to, and which bindings
    /// are never written after their initialiser: the only ones
    /// narrowing refines (see `ast::resolve`).
    pub resolution: crate::ast::resolve::Resolution,
    /// Every program-declared binding's scheme as last declared, by
    /// declaration: where a read finds a binding the environment it's
    /// checked in doesn't hold (a `var` declared in a block, a use
    /// before the declaration).
    pub(in crate::infer) local_types: HashMap<crate::ast::resolve::BindingId, TypeScheme>,
    /// Bindings read before any declaration of them was checked: the
    /// fresh type the read got, which the declaration unifies with, and
    /// where the first read was.
    /// The bindings that are declarations without a value (`const X;`
    /// under an annotation, an external `class X;`): the only bases an
    /// external class may extend.
    pub(in crate::infer) ambient: crate::fxhash::HashSet<crate::infer::env::Key>,
    /// For each function declaration being inferred, innermost last: the
    /// record of its static members, if it is a class's factory with some
    /// (see [`crate::types::STATICS`]).
    pub(in crate::infer) class_statics: Vec<Option<Type>>,
    /// Where the `yield*`s are whose value nothing reads.
    pub(in crate::infer) dropped_yields: crate::fxhash::HashSet<(usize, usize)>,
    /// The program's generator functions, by the binding each declares, and
    /// whether each returns a value.
    pub(in crate::infer) generator_functions: HashMap<crate::ast::resolve::BindingId, bool>,
    /// The element type of each generator whose body is being inferred,
    /// innermost last: what a `yield` in it gives (see
    /// [`crate::types::GENERATOR`]).
    /// For each object literal (or class) whose members are being
    /// inferred, innermost last: the literals (a function, an object, an
    /// array) passed to a member of its `this` from one of its methods,
    /// while `this` doesn't have its members yet, each with where it is
    /// and the parameter it is passed for. Each is checked against its
    /// parameter once `this` has them, as at a call of a known method (a
    /// callback may take fewer parameters, `{}` fits a `Dict<String>`
    /// field); synthesised and bound to the parameter right away, it fixed
    /// the member's type to the literal's own.
    pub(in crate::infer) this_member_args:
        Vec<Vec<(crate::infer::TypeEnv, crate::ast::Expr, Type)>>,
    /// (And whether its body has yielded yet.)
    pub(in crate::infer) generator_elements: Vec<(Type, bool)>,
    pub(in crate::infer) forward_locals:
        HashMap<crate::ast::resolve::BindingId, (Type, String, Span)>,
    /// Bindings some read found only in `local_types`. The environment
    /// doesn't show them to generalisation, so their variables are held
    /// fixed there explicitly.
    pub(in crate::infer) escaped_locals: crate::fxhash::HashSet<crate::ast::resolve::BindingId>,
    /// Where each binding was first declared. Another declaration of the
    /// same binding (`var x` twice, `for (var x of …)`, a Lua `function
    /// f` assigning a local) must agree with it: one binding, one type.
    pub(in crate::infer) local_decl_spans: HashMap<crate::ast::resolve::BindingId, Span>,

    /// The lexical environment in scope while a type annotation is being
    /// lowered, used to resolve a class-name `TypeAst::Ref` to the class's
    /// actual type *by scope* — a bare name binds in this env, a qualified
    /// `mod.Class` resolves through the `mod` module namespace. Set by
    /// [`InferState::lower_type_ast_in_env`] for the duration of one
    /// annotation; `None` elsewhere (refs then fall back to opaque).
    pub(in crate::infer) annotation_env: Option<crate::infer::TypeEnv>,

    /// Span of the annotation currently being lowered, used to attach a
    /// `TypeError::UnknownTypeRef` to the right source range when a
    /// `TypeAst::Ref` doesn't resolve. Set by the span-aware lowering
    /// entry points (e.g. `lower_type_ast_in_env_with_span`); `None`
    /// elsewhere, in which case an unresolved ref is silently degraded
    /// to opaque (the stub-reading contract: typeshed and other stubs
    /// have unmodelled types we don't want to nag about).
    pub(in crate::infer) current_annotation_span: Option<crate::span::Span>,

    /// Stack of `return`-value accumulators, one frame per function body
    /// currently being inferred (innermost on top). Each `return <e>`
    /// pushes `e`'s type onto the top frame; the function's return type is
    /// then the join of its collected returns plus `Undefined` when control
    /// can fall off the end (a Python procedure / JS function with no
    /// trailing `return` yields `None`/`undefined`). See
    /// `infer_function_with_this`.
    pub(in crate::infer) return_value_stack: Vec<Vec<Type>>,
    /// Per return frame, the annotated return type `return`s are
    /// checked against (instead of being joined), if there is one.
    pub(in crate::infer) return_expected_stack: Vec<Option<Type>>,
    /// Bumped wherever pending constraints are removed (solving,
    /// generalising), to check that no speculative branch does.
    pub(crate) constraint_removals: u64,

    /// The type a function returns when it falls off the end (no explicit
    /// `return`): JS `undefined` (`Type::Undefined`) by default, or
    /// `Type::Null` for languages whose unit value is null (Python `None`,
    /// Lua `nil`). Derived from `Program::language` at the start of
    /// `infer_program_with_env`.
    pub(in crate::infer) unit_type: Type,

    /// The source language of the program being inferred. Drives the few
    /// frontend-specific rules — currently the unit type and which
    /// primitive-method surface (`str`/`list` vs `String`/`Array`) a value
    /// carries. Defaults to JavaScript.
    pub(crate) language: crate::ast::SourceLanguage,

    /// Coinductive unification assumptions for recursive `Named` types.
    /// When `unify` is about to unfold a `Named(id, ...)` against another
    /// type during structural recursion, the (id, kind) pair is pushed
    /// here. If the same pair recurs deeper in the same `unify` call —
    /// e.g. two distinct equirecursive types of the same shape, or a
    /// nominal type whose instance row transitively mentions itself —
    /// the recursive arm succeeds by coinduction (Brandt-Henglein 1998;
    /// Pierce, TAPL ch. 21). Without this, equirecursive types of
    /// distinct ids unroll forever. The stack is logically scoped to a
    /// single `unify` invocation but lives on the state so it threads
    /// through `&mut self` without rewriting the call signature.
    pub(in crate::infer) unfold_assumptions: Vec<UnfoldAssumption>,
    /// Current nesting of [`Self::unify`] (0: no unification under way).
    pub(in crate::infer) unify_depth: usize,
    /// The deepest `unify_depth` reached (for tests of how deep a
    /// unification goes).
    pub(in crate::infer) max_unify_depth: usize,
    /// The properties [`Self::unify`] is inside, outermost first: the
    /// field of a record it is comparing, and the field of that, … A
    /// mismatch deep in two large types (a class's instance against what
    /// its uses expect of it) is reported at the span of the whole
    /// comparison; the path says which member it is.
    pub(in crate::infer) unify_path: Vec<String>,
    /// Pairs of variables, each bound to a type, that the outermost
    /// [`Self::unify`] under way has unified (or is unifying): a pair met
    /// again is taken as unified (coinductively, as for recursive types).
    /// Two bound variables' types are compared, not linked, so without
    /// this a type that mentions them in many places (an element's row:
    /// each of its handlers' events mentions the element) is compared
    /// again at each, which is exponential in how deeply such types nest.
    pub(in crate::infer) unify_bound_pairs: crate::fxhash::HashSet<(TVarId, TVarId)>,
    /// The unfoldings of a named type (against another, or a row) that
    /// the outermost [`Self::unify`] under way has unified, by the (first)
    /// named type's id: met again, in another branch of the same types,
    /// one is taken as unified, as [`Self::unify_bound_pairs`] are. (The
    /// assumptions of [`Self::unfold_assumptions`] are only those in
    /// progress; without this, a pair a large type reaches along many
    /// paths is unrolled and compared again along each: fresh's `App`
    /// config against its `Orchestrator`, 200,000 times.)
    pub(in crate::infer) unify_unfolded: HashMap<TypeId, Vec<UnfoldAssumption>>,
    /// The pairs of [`Self::unify_bound_pairs`] the outermost
    /// unification under way has unified: linked when it succeeds
    /// (`link_bound`).
    pub(in crate::infer) unified_bound_pairs: Vec<(TVarId, TVarId)>,
    /// Whether the outermost unification under way went through an arm
    /// that accepts two types that aren't equal (see `link_bound`).
    pub(in crate::infer) unify_inexact: bool,
    /// How many times an arm accepting two types that aren't equal has
    /// fired (`note_inexact`), ever: a pair whose comparison saw it move
    /// isn't exact. (Never reset: a pair under way reads it at its end.)
    pub(in crate::infer) inexact_events: u64,
    /// The pairs of bound variables being unified, outermost first, each
    /// with what deciding whether it is exact waits on (see
    /// [`PairFrame`]).
    pub(in crate::infer) pair_frames: Vec<PairFrame>,
    /// Where each pair of [`Self::pair_frames`] is on it.
    pub(in crate::infer) pair_frame_index: HashMap<(TVarId, TVarId), usize>,
    /// What the outermost unification under way found of each pair it
    /// finished (see [`PairStatus`]): what a pair met again is.
    pub(in crate::infer) pair_status: HashMap<(TVarId, TVarId), PairStatus>,
    /// Pairs exact as far as the outermost unification is: linked when
    /// it ends exact (as every pair was before pairs were told apart).
    pub(in crate::infer) links_if_all_exact: Vec<(TVarId, TVarId)>,
    /// Each named type's version: moved when its body or its class's
    /// parameters change (`named_changed`), so a walk that went through
    /// it knows (`importer_reach`).
    pub(in crate::infer) named_versions: HashMap<TypeId, u64>,
    /// What [`Self::importer_reachable_vars`] found last, kept to be
    /// extended at the next module's end rather than found afresh from
    /// every module imported so far (see [`ImporterReach`]).
    pub(in crate::infer) importer_reach: Option<ImporterReach>,
    /// A row's fields less some labels (`row_remainder`), by the row's
    /// field map (its identity: the map is kept alive alongside) and the
    /// labels: what an open row's tail takes when it meets a large row
    /// (a class's instance) it lists a few fields of. The same remainder
    /// is wanted at every such meeting (each `x.m()` of the class), and
    /// copying hundreds of fields each time was most of their cost.
    /// Only the two maps' contents decide it, and they don't change (a
    /// field map is shared, copied on write): nothing invalidates it.
    pub(in crate::infer) row_remainders:
        HashMap<(usize, Vec<crate::types::PropName>), (crate::types::Props, crate::types::Props)>,
    /// The type of the value each plain `x = e` assigned, by where its
    /// `x` is: what narrowing knows about a binding written once
    /// (`resolve::Resolution::sole_write_at`) after that write.
    pub(in crate::infer) assigned_values: HashMap<(usize, usize), Type>,
}

/// One in-progress unfold the unifier is mid-recursion on. Two
/// equirecursive types with distinct ids alternate-unrolling forever
/// without this; with it, re-entering an assumption signals the cycle
/// has closed and the unification is sound by coinduction.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(in crate::infer) enum UnfoldAssumption {
    /// `Named(id_a, args_a) ↔ Named(id_b, args_b)` unfold in progress
    /// (smaller id first), arguments included.
    NamedPair(TypeId, Vec<Type>, TypeId, Vec<Type>),
    /// `Named(id, args) ↔ other` unfold in progress, with both sides as
    /// they were (zonked) when the unfold began. Only the *same* goal
    /// recurring closes the cycle: keying by the id alone let
    /// `μt. Number → t` meet `Number → Number → Number`, succeed on the
    /// first unfold's assumption one level down, and accept a function
    /// whose second call returns a function as one returning a number.
    NamedRow(TypeId, Vec<Type>, Type),
    /// A recursive type `Named(id, args)` and the variable (its root)
    /// bound to the type it is being unified with. The variable is the
    /// node: met again, by whatever type it has been bound to since (a
    /// row extended with fresh tails), it is the same goal.
    VarNamed(TVarId, TypeId, Vec<Type>),
}

/// The walks of [`InferState::importer_reachable_vars`], kept between
/// module ends: the roots' (each module's bindings, and escaped locals),
/// the bodies' without parameters, and each body's with parameters (less
/// them). The substitution only adds bindings between two module ends
/// (`writes_since`: none replaced or undone below `stamp`), so what was
/// reached still is, and a variable reached free since bound is walked
/// through then (`InferState::advance_reach`).
#[derive(Default)]
pub(in crate::infer) struct ImporterReach {
    stamp: Option<crate::types::subst::SubstStamp>,
    roots: crate::types::subst::Reach,
    roots_walk: crate::types::subst::ReachWalk,
    bodies: crate::types::subst::Reach,
    bodies_walk: crate::types::subst::ReachWalk,
    with_params: HashMap<TypeId, (crate::types::subst::Reach, crate::types::subst::ReachWalk)>,
    root_vars: crate::fxhash::HashSet<TVarName>,
    escaped: crate::fxhash::HashSet<crate::ast::resolve::BindingId>,
    /// The named types gone through (bodies) or asked of (class
    /// parameters), at the version they were then.
    named: HashMap<TypeId, u64>,
}

/// A pair of bound variables being unified (`InferState::pair_frames`).
#[derive(Clone, Debug)]
pub(in crate::infer) struct PairFrame {
    pub(in crate::infer) pair: (TVarId, TVarId),
    /// `inexact_events` when it began: moved by its end, it isn't exact.
    pub(in crate::infer) mark: u64,
    /// What its being exact assumes besides its own comparison.
    pub(in crate::infer) waits: PairWait,
    /// Pairs it encloses, exact if the assumptions they made about it
    /// hold: decided with it.
    pub(in crate::infer) deferred: Vec<(TVarId, TVarId)>,
}

/// What a pair's being exact assumes (`PairFrame::waits`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::infer) enum PairWait {
    /// Nothing: its comparison alone decides.
    Nothing,
    /// The pair at this place of `pair_frames`, under way, which it was
    /// taken to equal when met again (a cycle through it).
    Frame(usize),
    /// The whole outermost unification (an assumption about a named
    /// type's unfolding, which isn't a pair of variables).
    Everything,
}

impl PairWait {
    /// Both assumptions: the outermost pair waited on, or everything.
    pub(in crate::infer) fn and(self, other: PairWait) -> PairWait {
        match (self, other) {
            (PairWait::Everything, _) | (_, PairWait::Everything) => PairWait::Everything,
            (PairWait::Frame(a), PairWait::Frame(b)) => PairWait::Frame(a.min(b)),
            (PairWait::Frame(a), PairWait::Nothing) | (PairWait::Nothing, PairWait::Frame(a)) => {
                PairWait::Frame(a)
            }
            (PairWait::Nothing, PairWait::Nothing) => PairWait::Nothing,
        }
    }
}

/// A finished pair, as the outermost unification found it
/// (`InferState::pair_status`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::infer) enum PairStatus {
    Exact,
    Inexact,
    /// Exact if the pair under way at this place is.
    Waiting(usize),
    /// Exact if the whole outermost unification is.
    IfAllExact,
}

impl UnfoldAssumption {
    /// The (first) named type's id: what [`InferState::unify_unfolded`]
    /// files it under.
    pub(in crate::infer) fn first_id(&self) -> TypeId {
        match self {
            UnfoldAssumption::NamedPair(id, ..)
            | UnfoldAssumption::NamedRow(id, ..)
            | UnfoldAssumption::VarNamed(_, id, _) => *id,
        }
    }
}

/// State captured by [`InferState::snapshot_inference`] and consumed
/// by [`InferState::restore_snapshot`]. Crate-private so the
/// snapshot/restore pair is the only way to use it.
#[derive(Debug, Clone)]
pub(crate) struct InferSnapshot {
    pub(crate) subst: crate::types::subst::SubstMark,
    /// How many constraints were pending: a speculative branch only
    /// adds to them, so rolling back truncates.
    pub(crate) constraints: usize,
    /// `constraint_removals` at the snapshot, to check that claim.
    pub(crate) constraint_removals: u64,
    pub(crate) trail: TrailMark,
    /// How many unrollings `unrolled_log` held.
    pub(crate) unrolled: usize,
}

/// A parsed generic type alias. Treated as not-nominal: applying
/// `Foo<X>` produces the same type as inlining `Foo`'s body with
/// `X` substituted for the parameter, so unification is unaware of
/// alias identity.
#[derive(Debug, Clone)]
pub struct AliasDef {
    /// Type-parameter variable IDs (used in `body`).
    pub params: Vec<u32>,
    /// Parsed body type with `params` appearing as `Type::flex(id)`.
    pub body: Type,
    /// When `Some(id)`, this alias is a declared *nominal* type:
    /// references resolve to `Type::Named(id, args)` (brand identity)
    /// instead of inlining `body`. `body` is then the representation
    /// the brand wraps. `None` for ordinary structural aliases.
    pub nominal_id: Option<crate::types::TypeId>,
    /// When `Some(id)`, a structural alias that refers to itself
    /// (directly or through other aliases): references resolve to the
    /// equi-recursive `Type::Named(id, args)`, whose definition (the
    /// body) is registered in the named-type table — transparent, unlike
    /// a nominal brand.
    pub rec_id: Option<crate::types::TypeId>,
    /// A class name reserved before its class is inferred (so aliases
    /// declared in the same file can name it): the brand's type
    /// parameters aren't known yet, so any number of arguments is
    /// accepted.
    pub open_arity: bool,
    /// A JavaScript class's instance type (the brand of its factory):
    /// its parameters are the types its constructor and methods leave
    /// generic.
    pub class: bool,
    /// A class's: for each parameter, the member whose type it is in (its
    /// name, and whether it is a method), found where the class's type is
    /// written out whole, for a message naming it. Empty otherwise.
    pub param_places: Vec<Option<(String, bool)>>,
    /// Several modules declare it (these), and nothing here says which
    /// one's is meant: naming it is an error (see `modules::TypeScopes`).
    pub ambiguous: Option<std::sync::Arc<Vec<String>>>,
}

impl AliasDef {
    /// A type that isn't known, for a reason reported elsewhere: `Error`,
    /// whatever its arguments.
    pub(crate) fn unknown() -> Self {
        Self {
            params: Vec::new(),
            body: Type::Error,
            nominal_id: None,
            rec_id: None,
            open_arity: true,
            class: false,
            param_places: Vec::new(),
            ambiguous: None,
        }
    }
}

/// The error for naming type `name`, which each of `modules` declares.
pub(crate) fn ambiguous_type(name: &str, modules: &[String]) -> String {
    format!(
        "type '{name}' is ambiguous: {} each declare one. Say which is meant: `/** import type \
         {{ {name} }} from \"…\" */`, of the module that declares it",
        modules.join(" and ")
    )
}

impl Default for InferState {
    fn default() -> Self {
        Self::new()
    }
}

/// The largest type (in nodes, written out) a checked module's binding
/// is written out at for a reader without the state (`check_module`, for
/// declarations): a type that nests types mentioning each other many
/// times (an element whose fields mention the element it was appended
/// to, and so on) is exponentially larger written out than the
/// substitution it is in. A larger one is left as the substitution holds
/// it. (Checking writes nothing out: a scheme's type, a class's body and
/// a module's exports are graphs.)
pub(crate) const MAX_WRITTEN_OUT: usize = 200_000;

impl InferState {
    /// Create a new inference state with default policy.
    pub fn new() -> Self {
        Self::with_config(InferConfig::default())
    }

    /// Create a new inference state with the given policy.
    pub fn with_config(config: InferConfig) -> Self {
        InferState {
            name_source: 0,
            pvar_source: 0,
            main_subst: Subst::with_trail(),
            var_table: VarTable::new(),
            named_types: HashMap::default(),
            type_id_source: 0,
            type_classes: HashMap::default(),
            pending_constraints: Vec::new(),
            last_index_container: None,
            last_member_receiver: None,
            caught_exceptions: crate::fxhash::HashSet::default(),
            last_else_if_test: None,
            last_test_always_true: false,
            maybe_unassigned: crate::fxhash::HashSet::default(),
            unassigned_exports: crate::fxhash::HashSet::default(),
            optional_reads: crate::fxhash::HashSet::default(),
            thrown: None,
            never_absent: crate::fxhash::HashSet::default(),
            annotation_type_params: crate::fxhash::HashMap::default(),
            recording_member_receiver: false,
            imported_roots: Default::default(),
            constraint_reaches: Default::default(),
            waiting: (0, 0),
            unrolled: HashMap::default(),
            unrolled_log: Vec::new(),
            decl_types: HashMap::default(),
            decl_schemes: HashMap::default(),
            expr_types: None,
            instantiations: None,
            type_origins: HashMap::default(),
            method_origin_vars: Vec::new(),
            rec_origins: HashMap::default(),
            row_field_origins: Vec::new(),
            literal_fields: HashMap::default(),
            warnings: Vec::new(),
            errors: Vec::new(),
            env_after_errors: None,
            error_sources: Vec::new(),
            current_source: None,
            sources: Default::default(),
            module_depth: 0,
            quiet: 0,
            module_cache: HashMap::default(),
            failed_modules: crate::fxhash::HashSet::default(),
            project_libs: HashMap::default(),
            type_scopes: Default::default(),
            timings: None,
            module_timings: Vec::new(),
            stmt_list_depth: 0,
            timing_nested: std::time::Duration::ZERO,
            config,
            type_aliases: HashMap::default(),
            stdlib_aliases: HashMap::default(),
            class_brand_names: crate::fxhash::HashSet::default(),
            class_brand_ids: HashMap::default(),
            exhaustive_switches: crate::fxhash::HashSet::default(),
            member_function: false,
            declared_function: false,
            call_expected: None,
            annotated_method: false,
            class_decls: crate::fxhash::HashSet::default(),
            reserved_class_ids: HashMap::default(),
            class_instances: HashMap::default(),
            calls_waiting_this: Vec::new(),
            provisional_classes: crate::fxhash::HashSet::default(),
            class_params: HashMap::default(),
            class_records: HashMap::default(),
            promise_results: Vec::new(),
            pending_detached: Vec::new(),
            pending_receivers: Vec::new(),
            only_tested: false,
            right_operand_env: None,
            literal_parts: Vec::new(),
            method_this_vars: Vec::new(),
            pending_optional_params: Vec::new(),
            resolution: Default::default(),
            local_types: HashMap::default(),
            forward_locals: HashMap::default(),
            ambient: crate::fxhash::HashSet::default(),
            class_statics: Vec::new(),
            generator_functions: HashMap::default(),
            dropped_yields: Default::default(),
            generator_elements: Vec::new(),
            this_member_args: Vec::new(),
            escaped_locals: Default::default(),
            local_decl_spans: HashMap::default(),
            annotation_env: None,
            current_annotation_span: None,
            return_value_stack: Vec::new(),
            return_expected_stack: Vec::new(),
            constraint_removals: 0,
            unit_type: Type::Undefined,
            language: crate::ast::SourceLanguage::JavaScript,
            unfold_assumptions: Vec::new(),
            unify_depth: 0,
            max_unify_depth: 0,
            unify_path: Vec::new(),
            unify_bound_pairs: crate::fxhash::HashSet::default(),
            unify_unfolded: HashMap::default(),
            unified_bound_pairs: Vec::new(),
            unify_inexact: false,
            inexact_events: 0,
            pair_frames: Vec::new(),
            pair_frame_index: HashMap::default(),
            pair_status: HashMap::default(),
            links_if_all_exact: Vec::new(),
            named_versions: HashMap::default(),
            importer_reach: None,
            row_remainders: HashMap::default(),
            assigned_values: HashMap::default(),
        }
    }

    /// Set the source language and derive the unit / "no value" type.
    /// `infer_program_with_env` does this from `Program::language`; callers
    /// that infer statements directly (without a `Program`) use this.
    pub fn set_language(&mut self, language: crate::ast::SourceLanguage) {
        self.language = language;
        self.unit_type = if language.unit_is_null() {
            Type::Null
        } else {
            Type::Undefined
        };
    }

    /// Record an inference error and continue. Used by `infer_stmt_list`
    /// when `Type::Error` recovery lets us keep type-checking past a
    /// failing statement. The first call's error is what the public
    /// `infer_program*` API returns via `Err`; later errors are only
    /// visible to callers that drain `errors` after the run.
    /// An annotation as parsed, or, when it doesn't parse, `None` with
    /// the error reported: what it annotates is then checked as if it
    /// had no annotation, rather than given up on (its body, and what
    /// uses it, still typed).
    pub(in crate::infer) fn annotation_or_report<T>(
        &mut self,
        parsed: crate::infer::type_parser::ParseResult<T>,
    ) -> Option<T> {
        match parsed {
            Ok(t) => Some(t),
            Err(e) => {
                self.push_error(e.into());
                None
            }
        }
    }

    pub fn push_error(&mut self, err: IntyError) {
        // Reported: render the types it holds.
        let err = self.render_error(err);
        // A statement list re-raises the first error it recorded (see
        // `infer_stmt_list`), and the recovery around it (a function
        // group, an enclosing statement) records what it catches: keep
        // one. Spans are distinct across modules, so an equal error is
        // the same diagnostic.
        let shown = format!("{err:?}");
        if self.errors.iter().any(|e| format!("{e:?}") == shown) {
            return;
        }
        self.errors.push(err);
        self.error_sources.push(self.current_source.clone());
    }

    /// [`Self::push_error`], attributed to the file `span` is in (the
    /// current one, for a span no registered file has).
    pub(crate) fn push_error_at(&mut self, err: IntyError, span: Span) {
        let source = self.sources.locate(span).map(|(file, _)| file.clone());
        match source {
            Some(file) => {
                let current = self.set_current_source(Some(file));
                self.push_error(err);
                self.set_current_source(current);
            }
            None => self.push_error(err),
        }
    }

    /// After an `infer_program*` call returned an error, the environment
    /// the program would otherwise have returned: every top-level
    /// binding with its inferred type, the ones whose statements failed
    /// bound to `Type::Error`. Lets an editor keep answering hover and
    /// completion queries in a file that has a type error somewhere.
    /// `None` when the last program inferred cleanly.
    pub fn take_env_after_errors(&mut self) -> Option<crate::infer::TypeEnv> {
        self.env_after_errors.take()
    }

    /// Drain accumulated errors, leaving the state empty. The CLI calls
    /// this after `infer_program_with_env` to report every error,
    /// not just the first.
    pub fn take_errors(&mut self) -> Vec<IntyError> {
        self.error_sources.clear();
        std::mem::take(&mut self.errors)
    }

    /// Like `take_errors`, but pairs each error with the source file its
    /// span indexes into (`None` = the entry source). Lets the CLI render
    /// an imported module's diagnostics against that module's file rather
    /// than the entry source.
    pub fn take_located_errors(&mut self) -> Vec<LocatedError> {
        let sources = std::mem::take(&mut self.error_sources);
        let errors = std::mem::take(&mut self.errors);
        errors
            .into_iter()
            .zip(sources.into_iter().chain(std::iter::repeat(None)))
            .map(|(error, source)| LocatedError { error, source })
            .collect()
    }

    /// Set the source file new errors are attributed to, returning the
    /// previous value so the caller can restore it. The module loader
    /// brackets an imported module's inference with this so the module's
    /// diagnostics carry its own source.
    pub fn set_current_source(&mut self, source: Option<SourceFile>) -> Option<SourceFile> {
        std::mem::replace(&mut self.current_source, source)
    }

    /// The source file currently attributed to new errors (`None` = entry
    /// source). Used to locate an error propagated out of import
    /// resolution (e.g. a parse failure in an imported module).
    pub fn current_source(&self) -> Option<SourceFile> {
        self.current_source.clone()
    }

    /// Push a non-fatal warning. Called from inference paths that detect
    /// suspicious-but-not-broken patterns (e.g. non-exhaustive switch).
    pub fn warn(&mut self, span: Span, message: impl Into<String>) {
        self.warnings.push(InferWarning {
            span,
            message: message.into(),
        });
    }

    /// Record the origin of a type variable (only if higher priority than existing)
    pub fn record_origin(&mut self, var: TVarName, origin: TypeOrigin) {
        // The one type of every caught value: where one handler's value
        // was first used says nothing of another's.
        if matches!(var, TVarName::Skolem(id) if self.thrown == Some(id)) {
            return;
        }
        if let (TVarName::Flex(id), true) = (&var, origin.makes_method()) {
            self.method_origin_vars.push(*id);
            let n = self.method_origin_vars.len();
            if n >= 4096 && n.is_power_of_two() {
                self.prune_method_origin_vars();
            }
        }
        self.type_origins
            .entry(var)
            .and_modify(|existing| {
                if origin.priority() > existing.priority() {
                    *existing = origin.clone();
                }
            })
            .or_insert(origin);
    }

    /// Get the origin of a type
    pub fn get_origin(&self, ty: &Type) -> Option<&TypeOrigin> {
        if let Type::Var(var) = ty {
            self.type_origins.get(var)
        } else {
            // For non-variable types, look for origins in contained type variables
            self.find_origin_in_type(ty)
        }
    }

    /// Find an origin by looking through the type structure
    fn find_origin_in_type(&self, ty: &Type) -> Option<&TypeOrigin> {
        match ty {
            Type::Var(var) => self.type_origins.get(var),
            Type::Func {
                this_type,
                params,
                ret,
            } => this_type
                .as_ref()
                .and_then(|t| self.find_origin_in_type(t))
                .or_else(|| params.iter().find_map(|p| self.find_origin_in_type(&p.ty)))
                .or_else(|| self.find_origin_in_type(ret)),
            Type::Row(row) => row
                .props
                .values()
                .find_map(|e| self.find_origin_in_type(&e.ty))
                .or_else(|| {
                    if let RowTail::Open(var) = &row.tail {
                        self.type_origins.get(var)
                    } else {
                        None
                    }
                }),
            Type::Array(elem) | Type::Maybe(_, elem) => self.find_origin_in_type(elem),
            Type::Promise(inner) => self.find_origin_in_type(inner),
            Type::Map(value) => self.find_origin_in_type(value),
            Type::Tuple(elems) => elems.iter().find_map(|e| self.find_origin_in_type(e)),
            Type::Named(_, args) => args.iter().find_map(|a| self.find_origin_in_type(a)),
            Type::Union(members) => members.iter().find_map(|m| self.find_origin_in_type(m)),
            _ => None,
        }
    }

    /// The root of `id`'s class, read without compressing paths (for
    /// `&self` readers); `None` for a variable the table doesn't hold.
    fn class_root(&self, id: crate::types::TVarId) -> Option<crate::types::TVarId> {
        use super::var_table::Resolution;
        let mut cur = id;
        for _ in 0..=self.var_table.len() {
            match self.var_table.peek(cur)? {
                Resolution::Link(next) => cur = *next,
                _ => return Some(cur),
            }
        }
        None
    }

    /// The recursive type `root` is bound to, if it is bound to one.
    fn bound_rec_type(&self, root: crate::types::TVarId) -> Option<crate::types::TypeId> {
        match self.var_table.bound(root)? {
            Type::Named(id, _) => Some(*id),
            _ => None,
        }
    }

    /// What made a function whose `this` is `this` a method (see
    /// [`TypeOrigin::makes_method`]): the origins recorded on the
    /// variables unified with it, and on the recursive type it is (a
    /// method's `this` is its object, whose type holds the method).
    /// Sorted by where they are, at most [`MAX_ORIGINS`].
    pub(crate) fn method_origins(&self, this: &Type) -> Vec<TypeOrigin> {
        let (root, rec) = match this {
            Type::Var(TVarName::Flex(v)) => match self.class_root(*v) {
                Some(r) => (Some(r), self.bound_rec_type(r)),
                None => return Vec::new(),
            },
            Type::Named(id, _) => (None, Some(*id)),
            _ => return Vec::new(),
        };
        let mut out: Vec<TypeOrigin> = rec
            .and_then(|id| self.rec_origins.get(&id))
            .cloned()
            .unwrap_or_default();
        for id in &self.method_origin_vars {
            let Some(r) = self.class_root(*id) else {
                continue;
            };
            if Some(r) == root || (rec.is_some() && self.bound_rec_type(r) == rec) {
                if let Some(o) = self.type_origins.get(&TVarName::Flex(*id)) {
                    out.push(o.clone());
                }
            }
        }
        tidy_origins(&mut out);
        out
    }

    /// A recursive type `type_id` was made for the variable a function's
    /// `this` was bound to (`create_recursive_type`): it keeps what made
    /// the function a method, which a generalised type, holding the
    /// recursive type rather than the variable, would otherwise lose.
    /// `method_origin_vars` is pruned then, so it stays short.
    pub(crate) fn note_rec_origins(&mut self, type_id: crate::types::TypeId) {
        if self.method_origin_vars.is_empty() {
            return;
        }
        let origins = self.method_origins(&Type::Named(type_id, Vec::new()));
        if !origins.is_empty() {
            self.rec_origins.insert(type_id, origins);
        }
        self.prune_method_origin_vars();
    }

    /// Outside a speculative attempt (whose bindings may be undone), drop
    /// the variables no longer free from `method_origin_vars`, giving
    /// the origins of those bound to a recursive type to it.
    fn prune_method_origin_vars(&mut self) {
        if self.quiet > 0 {
            return;
        }
        let mut keep = Vec::new();
        for id in std::mem::take(&mut self.method_origin_vars) {
            let Some(root) = self.class_root(id) else {
                continue;
            };
            if self.var_table.bound(root).is_none() {
                keep.push(id);
            } else if let Some(rec) = self.bound_rec_type(root) {
                if let Some(o) = self.type_origins.get(&TVarName::Flex(id)).cloned() {
                    let list = self.rec_origins.entry(rec).or_default();
                    list.push(o);
                    tidy_origins(list);
                }
            }
        }
        self.method_origin_vars = keep;
    }

    /// A property read of `field` added it to an open record with the
    /// tail `tail` (see `row_field_origins`): record where, if the field's
    /// type `ty` has an origin.
    pub(crate) fn note_field_read(&mut self, tail: &TVarName, field: &str, ty: &Type) {
        if let (TVarName::Flex(tail), Type::Var(v)) = (tail, ty) {
            if let Some(origin) = self.type_origins.get(v).cloned() {
                self.row_field_origins
                    .push((*tail, field.to_string(), origin));
            }
        }
    }

    /// The tail a record ends in: its open tail, through the records it
    /// was extended with (`ρ := {f: T | ρ'}`); `None` for a closed one.
    fn row_end(&self, mut tail: crate::types::TVarId) -> Option<crate::types::TVarId> {
        for _ in 0..10_000 {
            let root = self.class_root(tail)?;
            match self.var_table.bound(root) {
                None => return Some(root),
                Some(Type::Row(row)) => match &row.tail {
                    RowTail::Open(TVarName::Flex(next)) => tail = *next,
                    _ => return None,
                },
                Some(_) => return None,
            }
        }
        None
    }

    /// Where the member `path` (`a.b`) of the type `whole` got its type,
    /// when a property read added it to an open record (see
    /// `row_field_origins`): the record's tail leads to `whole`'s.
    pub(crate) fn row_member_origin(&self, whole: &Type, path: &str) -> Option<TypeOrigin> {
        if self.row_field_origins.is_empty() {
            return None;
        }
        let head = |t: &Type| -> Option<Type> {
            let mut t = t.clone();
            for _ in 0..64 {
                match t {
                    Type::Var(TVarName::Flex(v)) => {
                        t = self.var_table.bound(self.class_root(v)?)?.clone()
                    }
                    Type::Named(id, ref args) if !self.is_nominal_type(id) => {
                        t = self.unroll_named_literal(id, args)?
                    }
                    _ => return Some(t),
                }
            }
            None
        };
        let mut segments: Vec<&str> = path.split('.').collect();
        let last = segments.pop()?;
        let mut ty = head(whole)?;
        for seg in segments {
            let Type::Row(row) = &ty else { return None };
            ty = head(&row.props.get(&crate::types::PropName(seg.to_string()))?.ty)?;
        }
        let Type::Row(row) = &ty else { return None };
        let RowTail::Open(TVarName::Flex(tail)) = &row.tail else {
            return None;
        };
        let end = self.row_end(*tail)?;
        self.row_field_origins
            .iter()
            .find(|(start, field, _)| field == last && self.row_end(*start) == Some(end))
            .map(|(_, _, origin)| origin.clone())
    }

    /// The field of the value `arg` (an object literal, or a `const`
    /// bound to one) at the member path `path`, or the innermost one
    /// enclosing it.
    pub(crate) fn literal_field(&self, arg: &crate::ast::Expr, path: &str) -> Option<LiteralField> {
        let found;
        let fields: &[LiteralField] = match arg {
            crate::ast::Expr::Object { properties, .. } => {
                let mut out = Vec::new();
                collect_literal_fields(properties, "", &mut out);
                found = out;
                &found
            }
            crate::ast::Expr::Ident { name, span } => match self.key_of(*span, name) {
                crate::infer::env::Key::Local(id) => self.literal_fields.get(&id)?,
                crate::infer::env::Key::Name(_) => return None,
            },
            _ => return None,
        };
        let encloses = |f: &&LiteralField| {
            path == f.path
                || path
                    .strip_prefix(f.path.as_str())
                    .is_some_and(|rest| rest.starts_with('.'))
        };
        let field = fields
            .iter()
            .filter(encloses)
            .max_by_key(|f| f.path.len())?;
        let mut field = field.clone();
        if field.path != path {
            // A function's `this` is about the field itself only.
            field.reads_this = None;
        }
        Some(field)
    }

    /// Record the fields of the object literal `init` the binding
    /// declared at `span` as `name` is bound to (see `literal_fields`).
    pub(crate) fn record_literal_fields(
        &mut self,
        span: Span,
        name: &str,
        init: &crate::ast::Expr,
    ) {
        let crate::ast::Expr::Object { properties, .. } = init else {
            return;
        };
        if let crate::infer::env::Key::Local(id) = self.key_of(span, name) {
            let mut fields = Vec::new();
            collect_literal_fields(properties, "", &mut fields);
            self.literal_fields.insert(id, std::sync::Arc::new(fields));
        }
    }

    /// Get a human-readable name for a type based on its origin
    pub fn type_name_from_origin(&self, ty: &Type) -> Option<String> {
        self.get_origin(ty).map(|origin| match origin {
            TypeOrigin::Variable { name, .. } => format!("typeof({})", name),
            TypeOrigin::Parameter { param_name, .. } => format!("typeof({})", param_name),
            TypeOrigin::PropertyAccess { property, .. } => format!("typeof(.{})", property),
            TypeOrigin::Literal { value, .. } => format!("typeof({})", value),
            _ => origin.description(),
        })
    }

    /// Record an inferred type for a declaration at the given span.
    pub fn record_decl_type(&mut self, span: Span, ty: Type) {
        self.decl_types.insert(span.start, ty);
    }

    /// Look up the inferred type for a declaration by span.
    pub fn get_decl_type(&self, span: Span) -> Option<&Type> {
        self.decl_types.get(&span.start)
    }

    /// Record the generalised scheme for a declaration at the given
    /// span. Companion to [`record_decl_type`] — the type goes into
    /// `decl_types`, the scheme (with quantifiers and predicates) goes
    /// here. Monomorphic bindings don't need to call this.
    pub fn record_decl_scheme(&mut self, span: Span, scheme: TypeScheme) {
        self.decl_schemes.insert(span.start, scheme);
    }

    /// Look up the generalised scheme for a declaration by span.
    /// Returns `None` for bindings that weren't generalised.
    pub fn get_decl_scheme(&self, span: Span) -> Option<&TypeScheme> {
        self.decl_schemes.get(&span.start)
    }

    /// Generate a fresh flexible type variable.
    ///
    /// Also reserves an `Unbound` cell in [`Self::var_table`] keyed
    /// at the same `TVarId` so the Union-Find mirror of `main_subst`
    /// stays dense. `name_source` is incremented alongside
    /// `var_table.fresh()`; the two counters are invariant-equal.
    pub fn fresh_flex(&mut self) -> TVarName {
        let id = self.var_table.fresh();
        debug_assert_eq!(id, self.name_source, "var_table id must match name_source");
        self.name_source = id + 1;
        TVarName::Flex(id)
    }

    /// Generate a fresh skolem (rigid) type variable.
    ///
    /// Skolems are never looked up via the table — they're rigid by
    /// construction — but they share the `TVarId` namespace with
    /// flex variables, so we reserve a cell to keep the namespace
    /// dense. The cell stays `Unbound` for the life of the
    /// inference run and is never read.
    /// The type of a caught value: anything can be thrown, from here or
    /// from any function called, so it is rigid (a skolem): it can be
    /// passed on, tested (`e instanceof Error` narrows it to the standard
    /// library's `Error`) and rethrown, but not used at a concrete type.
    /// One type for every handler of the program, at the outermost level,
    /// so the values two `catch` clauses catch can go to one `reject`.
    pub(crate) fn thrown_type(&mut self) -> Type {
        if let Some(id) = self.thrown {
            return Type::Var(TVarName::Skolem(id));
        }
        let TVarName::Skolem(id) = self.fresh_skolem() else {
            unreachable!("fresh_skolem gives a skolem")
        };
        self.lower_levels(&Type::Var(TVarName::Skolem(id)), 0);
        self.caught_exceptions.insert(id);
        self.thrown = Some(id);
        Type::Var(TVarName::Skolem(id))
    }

    pub fn fresh_skolem(&mut self) -> TVarName {
        let id = self.var_table.fresh();
        debug_assert_eq!(id, self.name_source, "var_table id must match name_source");
        self.name_source = id + 1;
        TVarName::Skolem(id)
    }

    /// Generate a fresh type variable (as a Type).
    pub fn fresh_type_var(&mut self) -> Type {
        Type::Var(self.fresh_flex())
    }

    /// Generate a fresh flexible presence variable (Remy '94).
    pub fn fresh_pvar(&mut self) -> crate::types::PVarName {
        let id = self.pvar_source;
        self.pvar_source += 1;
        self.var_table.note_presence(id);
        crate::types::PVarName::Flex(id)
    }

    /// Generate a fresh rigid (skolem) presence variable for subsumption.
    pub fn fresh_pvar_skolem(&mut self) -> crate::types::PVarName {
        let id = self.pvar_source;
        self.pvar_source += 1;
        self.var_table.note_presence(id);
        crate::types::PVarName::Skolem(id)
    }

    /// Build an *open* callable row representing an "expected callable
    /// shape" with a fresh tail variable.
    ///
    /// Under the unified callable-row design, function VALUES (from JS
    /// function literals, annotations, builtin signatures) are CLOSED
    /// callable rows — `Row{<CALL>: Func, Closed}` — with no extras.
    /// Function SHAPES (the "what fits here" type at a call site or as
    /// a higher-order parameter) are OPEN callable rows so they accept
    /// callable values that carry additional fields, like
    /// `arr.map(String)` where `String` is a constructor with statics.
    ///
    /// This is the standard row-polymorphism pattern applied to the
    /// `<CALL>` field. The fresh tail variable is later quantified by
    /// the caller's scheme generalisation, so each instantiation
    /// produces an independent tail.
    pub fn callable_row_open(
        &mut self,
        this_type: Option<Type>,
        params: Vec<Type>,
        ret: Type,
    ) -> Type {
        use crate::types::{PropName, RowType, CALLABLE_KEY};
        let func = match this_type {
            Some(t) => Type::raw_func(t, params, ret),
            None => Type::raw_static_func(params, ret),
        };
        let mut props = std::collections::BTreeMap::new();
        props.insert(PropName(CALLABLE_KEY.to_string()), func);
        let tail = self.fresh_flex();
        Type::Row(RowType::open(props, tail))
    }

    /// [`Self::callable_row_open`] for a static function with explicit
    /// parameters (some optional).
    pub fn callable_row_open_with_params(
        &mut self,
        params: Vec<crate::types::FuncParam>,
        ret: Type,
    ) -> Type {
        use crate::types::{PropName, RowType, CALLABLE_KEY};
        let func = Type::raw_func_with_params(None, params, ret);
        let mut props = std::collections::BTreeMap::new();
        props.insert(PropName(CALLABLE_KEY.to_string()), func);
        let tail = self.fresh_flex();
        Type::Row(RowType::open(props, tail))
    }

    /// Get the next type variable ID (for type annotation parsing).
    pub fn next_var_id(&self) -> u32 {
        self.name_source
    }

    /// Advance the name source past the given id so subsequent
    /// `fresh_flex` calls don't collide. Used after a type-parser
    /// invocation that may have allocated its own ids beyond the
    /// state's view.
    ///
    /// Pads `var_table` with `Unbound` cells to match. The cells
    /// for the gap are never explicitly bound; they exist solely so
    /// `var_table.cells.len()` stays equal to `name_source`.
    pub fn bump_var_id_to(&mut self, id: u32) {
        while self.var_table.len() < id as usize {
            self.var_table.fresh();
        }
        if id > self.name_source {
            self.name_source = id;
        }
    }

    /// Get the next presence variable ID (for type annotation parsing).
    pub fn next_pvar_id(&self) -> u32 {
        self.pvar_source
    }

    /// Advance the pvar source past the given id, mirroring
    /// `bump_var_id_to` for type variables.
    pub fn bump_pvar_id_to(&mut self, id: u32) {
        if id > self.pvar_source {
            // (The type parser's, made at the current level.)
            self.var_table.note_presence(id - 1);
            self.pvar_source = id;
        }
    }

    /// `ty` with its head resolved through the substitution (what a
    /// bound variable stands for), and nothing below it: cheap on a large
    /// type, where [`Self::zonk`] copies the whole of it.
    pub fn zonk_head(&mut self, ty: &Type) -> Type {
        super::zonk::zonk_head_cow(&mut self.var_table, ty).into_owned()
    }

    /// [`Self::zonk_head`] of a type the caller gives up: one that is
    /// already a head is returned as is, not copied.
    pub fn zonk_head_into(&mut self, ty: Type) -> Type {
        match ty {
            Type::Var(_) => self.zonk_head(&ty),
            head => head,
        }
    }

    /// Generate a fresh type ID for recursive types.
    pub fn fresh_type_id(&mut self) -> TypeId {
        let id = self.type_id_source;
        self.type_id_source += 1;
        id
    }

    /// Apply the current substitution to a type.
    ///
    /// `Type` callers (the common case) are routed through
    /// [`crate::infer::zonk::zonk`], which reads from the Union-Find
    /// `var_table` with Tarjan path compression. Non-Type callers
    /// (`Vec<Type>`, `Option<Type>`, `TypeScheme`, …) still go
    /// through the HashMap `main_subst`; flipping those is the
    /// remainder of Step 3 in
    /// `docs/destructive-unification-plan.md`.
    pub fn apply_subst<T: Substitutable>(&self, t: &T) -> T {
        self.main_subst.apply(t)
    }

    /// Type-only zonk through the Union-Find variable table. This
    /// is the destructive-unification replacement for
    /// `apply_subst(&Type)`. Prefer this over `apply_subst` at
    /// hot-path sites; the asymptotic cost is α(n) per variable
    /// lookup instead of HashMap-chain-length, and the win
    /// compounds in tight loops like `unify`.
    pub fn zonk(&mut self, t: &Type) -> Type {
        super::zonk::zonk(&mut self.var_table, &self.main_subst, t)
    }

    /// Whether `t`'s resolved head satisfies `f`, without resolving (or
    /// copying) anything below the head.
    pub fn head_is(&mut self, t: &Type, f: impl FnOnce(&Type) -> bool) -> bool {
        super::zonk::with_head(&mut self.var_table, t, f)
    }

    /// Snapshot the inference state for speculative work.
    ///
    /// Captures everything a rollback needs to restore:
    ///   - `main_subst` is cloned (Step 2 lives with the clone cost
    ///     — Step 3+ moves reads to `var_table` and drops the
    ///     clone),
    ///   - `pending_constraints` is cloned (the type-class solver
    ///     adds predicates that must not survive a failed branch),
    ///   - `var_table` records a trail mark; on restore the trail
    ///     pops back to it.
    ///
    /// Pair with [`Self::restore_snapshot`]. This is the canonical
    /// rollback discipline used by `subsume`, `subsume_either`,
    /// `join`, and the row-subsume / array-subsume sub-rules; every
    /// speculative path goes through it so the trail and the
    /// HashMap mirror stay in lockstep.
    ///
    /// Nothing is copied: the substitution and the var table keep undo
    /// trails, pending constraints and number-kinded variables are only
    /// added to while speculating, so a restore undoes or truncates.
    /// (Cloning them made every `subsume` cost time in proportion to
    /// everything inferred so far — quadratic checking.)
    pub(crate) fn snapshot_inference(&self) -> InferSnapshot {
        InferSnapshot {
            subst: self.main_subst.mark(),
            constraints: self.pending_constraints.len(),
            constraint_removals: self.constraint_removals,
            trail: self.var_table.snapshot(),
            unrolled: self.unrolled_log.len(),
        }
    }

    /// Run a speculative attempt whose error is discarded (the caller
    /// restores a snapshot on failure): errors raised meanwhile skip
    /// rendering their types (see `unification_error`).
    pub(crate) fn quietly<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.quiet += 1;
        let result = f(self);
        self.quiet -= 1;
        result
    }

    /// Restore a snapshot taken by [`Self::snapshot_inference`].
    pub(crate) fn restore_snapshot(&mut self, snap: InferSnapshot) {
        self.main_subst.undo_to(snap.subst);
        debug_assert_eq!(
            self.constraint_removals, snap.constraint_removals,
            "a speculative branch removed pending constraints"
        );
        self.pending_constraints.truncate(snap.constraints);
        self.var_table.restore(snap.trail);
        // An unrolling made since holds bindings now undone.
        while self.unrolled_log.len() > snap.unrolled {
            let key = self.unrolled_log.pop().expect("an unrolling");
            if let Some(made) = self.unrolled.get_mut(&key) {
                made.pop();
            }
        }
        // A pair unified in what was undone isn't unified any more.
        self.unify_bound_pairs.clear();
        self.unify_unfolded.clear();
        self.unified_bound_pairs.clear();
        self.pair_status.clear();
        self.links_if_all_exact.clear();
        for frame in &mut self.pair_frames {
            frame.deferred.clear();
        }
        // (An inexact arm before the attempt still made what encloses it
        // inexact: `unify_inexact` and `inexact_events` stay.)
        // Post-restore probe (debug only): the var_table and
        // main_subst should still agree on every key that survives
        // the rollback. Spot-check a handful — full-table sweep
        // would be quadratic in the var count.
        #[cfg(debug_assertions)]
        self.assert_mirror_consistent_sample();
    }

    /// Debug-only spot-check on the mirror invariant. Samples a
    /// handful of variables from `main_subst`'s domain and verifies
    /// `zonk(Var(α))` and `apply_subst(Var(α))` agree structurally.
    /// Used at restore-snapshot boundaries to catch drift introduced
    /// by a faulty rollback.
    #[cfg(debug_assertions)]
    fn assert_mirror_consistent_sample(&mut self) {
        let domain: Vec<TVarName> = self.main_subst.domain().into_iter().take(8).collect();
        for var in domain {
            self.assert_mirror_consistent(&var);
        }
    }

    /// Boundary-view of a type: like `apply_subst`, but also merges
    /// row tails that resolve to a row through the substitution.
    /// `apply_subst` is shallow on tails for performance during
    /// inference; callers that need the printable shape of a type
    /// (LSP hover/inlay hints, decorate.rs) want this instead. See
    /// `Subst::flatten` for the full rationale.
    pub fn flatten_type(&self, ty: &Type) -> Type {
        self.main_subst.flatten(ty)
    }

    /// `ty` with its head resolved and, through a union or a sum, each
    /// arm's head: what joining and `&&`/`||` look at, without resolving
    /// (copying) the arms whole.
    pub(crate) fn zonk_arms(&mut self, ty: &Type) -> Type {
        match self.zonk_head(ty) {
            Type::Union(members) => Type::union(
                members
                    .iter()
                    .map(|m| self.zonk_arms(m))
                    .collect::<Vec<_>>(),
            ),
            Type::Maybe(_, _) => {
                let Type::Maybe(z, inner) = self.zonk_head(ty) else {
                    unreachable!("just matched")
                };
                Type::union(vec![z.ty(), self.zonk_arms(&inner)])
            }
            other => other,
        }
    }

    /// Whether `ty` written out would exceed [`MAX_WRITTEN_OUT`] nodes.
    pub(crate) fn too_large_to_write_out(&self, ty: &Type) -> bool {
        self.main_subst.flattened_size(ty, MAX_WRITTEN_OUT + 1) > MAX_WRITTEN_OUT
    }

    /// How large `ty` is written out (see [`Subst::flattened_size`]),
    /// counted up to a cap well past what a printer shows.
    pub fn flattened_size(&self, ty: &Type) -> usize {
        self.main_subst.flattened_size(ty, 1 << 20)
    }

    /// Boundary-view of a scheme: flattens the body type and every
    /// type inside each predicate. Companion to
    /// [`Self::flatten_type`].
    pub fn flatten_scheme(&self, scheme: &TypeScheme) -> TypeScheme {
        let ty = self.main_subst.flatten(&scheme.body.ty);
        let preds: Vec<TypePred> = scheme
            .body
            .preds
            .iter()
            .map(|p| TypePred {
                class: p.class,
                types: p.types.iter().map(|t| self.main_subst.flatten(t)).collect(),
                origin: p.origin,
                literal_args: p.literal_args.clone(),
                literal: p.literal.clone(),
                stored: p.stored,
            })
            .collect();
        TypeScheme {
            vars: scheme.vars.clone(),
            pvars: scheme.pvars.clone(),
            body: QualType::with_preds(preds, ty),
        }
    }

    /// Canonical display form of a type: flatten through the
    /// substitution, then tidy with a fresh [`TidyEnv`] so the
    /// resulting `Type` carries small, traversal-ordered IDs. Any
    /// printer (CLI decorator, LSP hover, error message) handed
    /// this value produces the same string with no shared state.
    pub fn display_type(&self, ty: &Type) -> Type {
        let mut env = TidyEnv::new();
        env.tidy_type(&self.flatten_type(ty))
    }

    /// Canonical display form of a scheme. See [`Self::display_type`].
    pub fn display_scheme(&self, scheme: &TypeScheme) -> TypeScheme {
        let mut env = TidyEnv::new();
        env.tidy_scheme(&self.flatten_scheme(scheme))
    }

    /// Flatten + tidy `ty` into the supplied [`TidyEnv`]. Use this
    /// when you need *within-scope* consistency across several
    /// types — e.g. a function's scheme together with every
    /// binding inside it. Each call shares IDs the env has already
    /// assigned, so the same underlying tvar always tidies to the
    /// same canonical ID across calls.
    pub fn display_type_in(&self, env: &mut TidyEnv, ty: &Type) -> Type {
        env.tidy_type(&self.flatten_type(ty))
    }

    /// Flatten + tidy a scheme into the supplied env. Companion to
    /// [`Self::display_type_in`].
    pub fn display_scheme_in(&self, env: &mut TidyEnv, scheme: &TypeScheme) -> TypeScheme {
        env.tidy_scheme(&self.flatten_scheme(scheme))
    }

    /// Join the types of two branches: of a conditional, the `return`s of
    /// a function, the elements of an array literal, the sides of `??`.
    ///
    /// As in Hindley–Milner, the branches must have one type — inty
    /// doesn't guess that they form a union (a guess that could depend on
    /// what is known yet about each side). The exceptions, which don't
    /// guess either:
    ///
    /// * literals of one base type widen to it (`1` and `2` join to
    ///   `Number`);
    /// * a value of an (annotated) union or sum joined with one of its
    ///   arms is that union or sum;
    /// * a branch that doesn't complete (`never`) contributes nothing.
    ///
    /// Otherwise it's a `BranchMismatch` error. Where an annotation gives
    /// the expected type, branches are checked against it instead of
    /// joined (`check_expr`, annotated returns), so a union is made by
    /// saying so.
    pub fn join(&mut self, span: Span, t1: &Type, t2: &Type) -> InferResult<Type> {
        // Heads first: the branches may be large (DOM elements), which
        // resolving whole copies.
        let (h1, h2) = (self.zonk_head(t1), self.zonk_head(t2));
        let is_never = |t: &Type| matches!(t, Type::Union(m) if m.is_empty());
        if is_never(&h1) {
            return Ok(h2);
        }
        if is_never(&h2) {
            return Ok(h1);
        }
        // A sum joined with its own nothing is the sum: `null` and `Null |
        // b` (`c ? x : null` with `x` not yet known, a second `return`)
        // join to `Null | b`. Unifying them, as below, would make `b`
        // `Null` (see `unify`), which `x` then can't be.
        for (sum, other) in [(&h1, &h2), (&h2, &h1)] {
            if let Type::Maybe(z, _) = sum {
                if *other == z.ty() {
                    return Ok(sum.clone());
                }
            }
        }
        // Where widening leaves both alike (it only reaches into a
        // literal, a sum, a tuple or a union of literals, not a record,
        // array or function), the widened attempt below is this one.
        let widens = |t: &Type| {
            matches!(
                t,
                Type::Literal(_) | Type::Maybe(..) | Type::Tuple(_) | Type::Union(_)
            )
        };
        if !widens(&h1) && !widens(&h2) {
            let snap = self.snapshot_inference();
            if self.quietly(|s| s.unify(span, &h1, &h2)).is_ok() {
                return Ok(self.zonk_head(&h1));
            }
            self.restore_snapshot(snap);
        }
        let t1 = self.zonk_arms(t1);
        let t2 = self.zonk_arms(t2);
        if t1 == t2 {
            return Ok(t1);
        }
        // Equal after widening literals (also inside tuples, rows, …) —
        // one attempt: a join's result is widened anyway.
        {
            let (a, b) = (self.widen(span, &t1), self.widen(span, &t2));
            let snap = self.snapshot_inference();
            if self.quietly(|s| s.unify(span, &a, &b)).is_ok() {
                return Ok(self.zonk_head_into(a));
            }
            self.restore_snapshot(snap);
        }
        // A union or sum value joined with one of its arms.
        let is_sum = |t: &Type| matches!(t, Type::Union(_) | Type::Maybe(..));
        if is_sum(&t1) || is_sum(&t2) {
            for (small, big) in [(&t2, &t1), (&t1, &t2)] {
                if !is_sum(big) {
                    continue;
                }
                let snap = self.snapshot_inference();
                if self.quietly(|s| s.subsume(span, small, big)).is_ok() {
                    return Ok(self.zonk_head(big));
                }
                self.restore_snapshot(snap);
            }
        }
        // Rendered (classes by name, variables renamed `a`, `b`, …) if
        // reported: see `render_error`.
        Err(crate::error::TypeError::BranchMismatch {
            left: self.error_type(&t1, &None),
            right: self.error_type(&t2, &None),
            span,
        }
        .into())
    }

    /// The union of two types (normalised), or their unification when
    /// they unify. For *eliminations* of a union that already exists —
    /// reading a property or an index from each arm — where the results
    /// are legitimately "one of these"; not for branches (see
    /// [`Self::join`]).
    ///
    /// Unlike [`Self::unify`], this never fails: if the two types disagree
    /// in a way unification can't reconcile, it returns the (normalised)
    /// union of the two. Used at branch-joining sites — ternary
    /// alternatives, if/else branches, array literal elements — where
    /// JavaScript naturally produces values of differing types and the
    /// type system needs to express "either".
    ///
    /// Side-effects: if unification succeeds, the substitution is updated
    /// as if the user had called `unify` directly. If it fails, the
    /// substitution is rolled back and a union is returned. This means
    /// it is safe to call speculatively.
    pub fn union_of(&mut self, span: Span, t1: &Type, t2: &Type) -> Type {
        let t1 = self.zonk_arms(t1);
        let t2 = self.zonk_arms(t2);

        if t1 == t2 {
            return t1;
        }

        // Literal-with-base subsumption is decided at the join level
        // (not via unify): "a" | String → String, even though unify
        // accepts "a" ~ String for assignment-from-narrowed paths.
        if let Type::Literal(lit) = &t1 {
            if lit.base_type() == t2 {
                return t2;
            }
        }
        if let Type::Literal(lit) = &t2 {
            if lit.base_type() == t1 {
                return t1;
            }
        }

        // If either side is already a union, we don't try to unify (which
        // would just fail) — we fold members together instead. This also
        // makes `join` associative when chained over a list of types.
        if matches!(t1, Type::Union(_)) || matches!(t2, Type::Union(_)) {
            let mut all: Vec<Type> = Vec::new();
            match t1 {
                Type::Union(m) => all.extend(m),
                other => all.push(other),
            }
            match t2 {
                Type::Union(m) => all.extend(m),
                other => all.push(other),
            }
            return Self::normalise_union_members(all);
        }

        // Try to unify with rollback. We restore the substitution and the
        // pending-constraints list on failure so a join attempt has no
        // observable side-effect when it falls back to the union path.
        let snap = self.snapshot_inference();

        if self.quietly(|s| s.unify(span, &t1, &t2)).is_ok() {
            return self.zonk_head(&t1);
        }

        self.restore_snapshot(snap);

        Self::normalise_union_members(vec![t1, t2])
    }

    /// Subsumption: succeed iff `sub` may be supplied where `sup` is
    /// expected. This is *not* unification — it's the directed
    /// "fits where" judgement used at call sites and other contexts
    /// that have an expected shape.
    ///
    /// The rule set, in priority order:
    /// 1. Try `unify`; on success commit. This covers HM equality,
    ///    flex binding, and the existing literal-vs-base + union-
    ///    membership shortcuts already baked into `unify`.
    /// 2. **S-UnionR** (Pierce TAPL 15.7 / Dunfield 2014 §3): if
    ///    `sup` is `⋃ τᵢ`, attempt `subsume(sub, τᵢ)` against each
    ///    arm with substitution rollback. Commit only when *exactly
    ///    one* arm subsumes — multiple-match silently picking the
    ///    first is order-dependent and a known footgun. Zero or two-
    ///    plus matches reports a unification error at `span`.
    ///
    /// Subsumption is shallow: it applies to the value flowing, never
    /// inside an array, record, map or set. Those are mutable, so their
    /// contents are invariant and compared by `unify` — a `String[]`
    /// read as a `(String | Number)[]` could be pushed a number through
    /// that alias, and the `String[]` would then hold it (TAPL §15.5:
    /// `Ref T` is invariant). A fresh literal still fits a wider type:
    /// `check_expr` pushes the expected element/field types into it.
    /// Covariance belongs only to an immutable type constructor.
    pub fn subsume(&mut self, span: Span, sub: &Type, sup: &Type) -> InferResult<()> {
        // The rules up to unification look at heads only, and most
        // subsumptions end there: the types are resolved whole only if
        // it fails (unification resolves what it reaches itself).
        let sub_head = super::zonk::zonk_head_cow(&mut self.var_table, sub);
        let sup_head = super::zonk::zonk_head_cow(&mut self.var_table, sup);
        let (sub, sup) = (&*sub_head, &*sup_head);

        // Rule 0 (S-LitBase): `Lit(l) ≤ Base` is sound — every
        // singleton is a value of its base. This rule used to live
        // (symmetrically, hence unsoundly) in `unify`. It's a pure
        // subsumption rule and lives here. The reverse direction
        // `Base ≤ Lit` is intentionally absent.
        if let Type::Literal(lit) = &sub {
            if lit.base_type() == *sup {
                return Ok(());
            }
        }

        // S-InjectNothing: a sum's nothing is one of its values, whatever
        // its value's type: `null` fits `T | Null` and leaves `T` as it is.
        // (Unified, `Null` and `Null | a` would make `a` `Null`, see
        // `unify`: then `listOf(c ? null : s)` couldn't take `s`.)
        if let Type::Maybe(z, _) = &sup {
            if *sub == z.ty() {
                return Ok(());
            }
        }

        // S-Inject, waiting: a variable flowing into a sum may turn out
        // to be the sum, its nothing or a value — which one isn't known
        // yet, so `Inject sub sup` waits for it (binding it to the sum
        // would guess).
        if let (Type::Var(TVarName::Flex(_)), Type::Maybe(..)) = (&sub, &sup) {
            self.add_constraint(TypePred::inject(sub.clone(), sup.clone()), span);
            return Ok(());
        }

        // The same for a sum told apart by `typeof` (`Number | String`):
        // the variable may be the sum or one of its cases.
        if matches!(sub, Type::Var(TVarName::Flex(_))) && matches!(sup, Type::Union(_)) {
            let sup = self.zonk(sup);
            if sup.is_typeof_sum() {
                self.add_constraint(TypePred::inject(sub.clone(), sup), span);
                return Ok(());
            }
        }

        // Rule 1: try unify with rollback so a failed attempt has
        // no observable side-effect on the substitution.
        // Its error is the precise one: in two records, the member that
        // doesn't fit (see `unify_path`). Kept, it is resolved before the
        // restore undoes the bindings it was raised under (speculating,
        // it is dropped anyway).
        let snap = self.snapshot_inference();
        let mut first_err = match self.quietly(|s| s.unify(span, sub, sup)) {
            Ok(()) => return Ok(()),
            Err(e) => e,
        };
        // Reported (not speculating), the error is resolved under the
        // attempt's bindings, and so are the two whole types it is in.
        if self.quiet == 0 && names_member(&first_err) {
            // The attempt was `unify(sub, sup)`: its expected side is
            // `sub`'s, the value supplied; the whole types are `sup`
            // and `sub`.
            if let Some(crate::error::TypeError::UnificationError {
                expected,
                found,
                whole,
                expected_origin,
                found_origin,
                ..
            }) = first_err.as_type_mut()
            {
                std::mem::swap(expected, found);
                std::mem::swap(expected_origin, found_origin);
                *whole = Some(Box::new((
                    crate::error::ShownType::ty(sup),
                    crate::error::ShownType::ty(sub),
                )));
            }
            self.settle_error(&mut first_err);
        }
        self.restore_snapshot(snap);
        let sub = self.zonk_head(sub);
        let sup = self.zonk_head(sup);

        // S-NoThis: a function that uses no `this` (`ArrowThis`) can be
        // called with any, so it flows into a slot for a function with
        // any `this` (a method, or one called detached), but a
        // constructor's (it isn't one). Not the other way: a slot for one
        // that uses none may be called either way.
        if let (Some(sub_this), Some(sup_this)) = (callable_this(&sub), callable_this(&sup)) {
            if matches!(self.zonk_head(&sub_this), Type::ArrowThis)
                && !matches!(self.zonk_head(&sup_this), Type::ArrowThis | Type::NewTarget)
            {
                let sub_as = with_callable_this(&sub, sup_this.clone());
                let snap = self.snapshot_inference();
                if self.quietly(|s| s.unify(span, &sub_as, &sup)).is_ok() {
                    return Ok(());
                }
                self.restore_snapshot(snap);
            }
            // A function that reads `this` where one that uses none is
            // expected: say so, as the types print alike.
            if matches!(self.zonk_head(&sup_this), Type::ArrowThis)
                && !matches!(
                    self.zonk_head(&sub_this),
                    Type::ArrowThis | Type::Var(_) | Type::Error
                )
            {
                let sub_as = with_callable_this(&sub, Type::ArrowThis);
                let snap = self.snapshot_inference();
                let only_this = self.quietly(|s| s.unify(span, &sub_as, &sup)).is_ok();
                self.restore_snapshot(snap);
                if only_this {
                    return Err(crate::error::TypeError::TypeMismatch {
                        expected: format!("{sup}, a function that uses no `this`"),
                        found:
                            "a function that reads `this` (a method says its `this` in its type: \
                                `m: (this: T, …) => R`)"
                                .to_string(),
                        span,
                    }
                    .into());
                }
            }
        }

        // S-FewerParams: a function taking fewer parameters than its slot
        // passes fits it, as a function literal checked against the slot
        // does: JavaScript drops the extra arguments. It fits the slot cut
        // down to its parameters (each still taking what the slot passes
        // there, its result still the slot's). Not the other way: a
        // function needing more arguments than the slot passes would get
        // `undefined` for them.
        if let (Some(n), Some(m)) = (callable_arity(&sub), callable_arity(&sup)) {
            if n < m {
                let cut = with_callable_arity(&sup, n);
                let snap = self.snapshot_inference();
                if self.quietly(|s| s.subsume(span, &sub, &cut)).is_ok() {
                    return Ok(());
                }
                self.restore_snapshot(snap);
            }
        }

        // S-Unroll: an equi-recursive type (a recursive alias) is its
        // unrolling, so subsume against that — one side at a time, so
        // two recursive types never unroll each other forever (those
        // are left to `unify`).
        match (&sub, &sup) {
            (Type::Named(id, args), other) | (other, Type::Named(id, args))
                if !self.is_nominal_type(*id) && !matches!(other, Type::Named(..)) =>
            {
                if let Some(unrolled) = self.unroll_named(*id, args) {
                    return if matches!(sub, Type::Named(..)) {
                        self.subsume(span, &unrolled, &sup)
                    } else {
                        self.subsume(span, &sub, &unrolled)
                    };
                }
            }
            _ => {}
        }

        // S-Inject: a sum takes its nothing, and any value its value
        // takes (a sum of the other nothing too: `T | Undefined` fits
        // `T | Undefined | Null`'s value). The sum itself was taken by
        // unification.
        if let Type::Maybe(z, inner) = &sup {
            if sub == z.ty() {
                return Ok(());
            }
            if let Type::Maybe(z2, sub_inner) = &sub {
                if z2 == z {
                    return self.subsume(span, sub_inner, inner);
                }
            }
            let snap = self.snapshot_inference();
            if self.quietly(|s| s.subsume(span, &sub, inner)).is_ok() {
                return Ok(());
            }
            self.restore_snapshot(snap);
        }

        // Rule 2a (S-UnionL): a union value subsumes into `sup` iff
        // every arm does. Sound by definition — a value of type
        // ⋃τᵢ may be any τᵢ at runtime, so each must fit.
        if let Type::Union(members) = &sub {
            for m in members {
                let m_resolved = self.zonk_head(m);
                self.subsume(span, &m_resolved, &sup)?;
            }
            return Ok(());
        }

        // Rule 2b (S-UnionR): pick a union arm.
        if let Type::Union(members) = &sup {
            let mut matching: Vec<usize> = Vec::new();
            for (i, m) in members.iter().enumerate() {
                let snap = self.snapshot_inference();
                let m_resolved = self.zonk_head(m);
                let ok = self.quietly(|s| s.subsume(span, &sub, &m_resolved)).is_ok();
                // Roll back on every probe; we re-run on the chosen
                // arm below so the committed substitution comes from
                // a single, deliberate call.
                self.restore_snapshot(snap);
                if ok {
                    matching.push(i);
                    if matching.len() > 1 {
                        break;
                    }
                }
            }
            if matching.len() == 1 {
                let chosen = self.zonk_head(&members[matching[0]]);
                return self.subsume(span, &sub, &chosen);
            }
            // A function fits no arm: if one arm is a function type, its
            // mismatch says why (a `this`, a parameter).
            if matching.is_empty() && callable_this(&sub).is_some() {
                let fns: Vec<Type> = members
                    .iter()
                    .map(|m| self.zonk_head(m))
                    .filter(|m| callable_this(m).is_some() || matches!(m, Type::Func { .. }))
                    .collect();
                if let [only] = fns.as_slice() {
                    return self.subsume(span, &sub, only);
                }
            }
            // 0 → no arm fits; >1 → ambiguous. Both fall through to
            // the same error; the diagnostic is best-effort and uses
            // the original sub/sup pair so the user sees the union.
        }

        // Inside two records (an object passed where a class's uses
        // expect one): the member that doesn't fit, and its types, rather
        // than the two whole records (prepared above). Speculating, the
        // error is dropped: the plain one below will do.
        //
        // Otherwise, `expected = sup` (what the slot wants) and `found =
        // sub` (what was supplied).
        let member_err = self.quiet == 0 && names_member(&first_err);
        let mut err = if member_err || self.quiet > 0 {
            first_err
        } else {
            self.unification_error(span, &sup, &sub)
        };
        if self.quiet == 0 {
            let note = match self.row_difference(&sup, &sub) {
                Some(note) => Some(note),
                None => self.invariance_note(span, &sub, &sup),
            };
            if let (Some(note), Some(crate::error::TypeError::UnificationError { context, .. })) =
                (note, err.as_type_mut())
            {
                context.get_or_insert(note);
            }
        }
        Err(err)
    }

    /// When `sub` would fit `sup` if arrays and records were covariant,
    /// the mismatch is only their invariance: say why, and what to do.
    fn invariance_note(&mut self, span: Span, sub: &Type, sup: &Type) -> Option<String> {
        let snap = self.snapshot_inference();
        let fits = self.quietly(|s| s.fits_covariantly(span, sub, sup));
        self.restore_snapshot(snap);
        match (fits, self.main_subst.flatten_bounded(sub, 4_000)) {
            (true, Type::Array(_)) => Some(
                "an array can be written to, so its element type must match exactly \
                 (a push through the expected type could add an element this array \
                 doesn't allow). If it's a function parameter that's only read, make it \
                 generic: `function f<a>(xs: a[]) => …`. Otherwise pass a copy, `[...xs]`, \
                 or declare the array with the wider type"
                    .to_string(),
            ),
            (true, Type::Map(_)) => Some(
                "a `Dict` can be written to, so its value type must match exactly (a \
                 store through the expected type could add a value this `Dict` doesn't \
                 allow). If it's a function parameter that's only read, make it generic: \
                 `function f<a>(d: Dict<a>) => …`. Otherwise declare the `Dict` with the \
                 wider type"
                    .to_string(),
            ),
            (true, _) => Some(
                "a record's fields can be assigned, so each field's type must match \
                 exactly (an assignment through the expected type could store a value \
                 this record doesn't allow). If it's a function parameter whose fields \
                 are only read, make it generic: `function f<a>(r: {x: a}) => …`. \
                 Otherwise declare the record with the wider type"
                    .to_string(),
            ),
            _ => None,
        }
    }

    /// Would `sub ≤ sup` hold if array elements and record fields were
    /// covariant? Only for a diagnostic — it is unsound as a rule.
    fn fits_covariantly(&mut self, span: Span, sub: &Type, sup: &Type) -> bool {
        let inner = |s: &mut Self, a: &Type, b: &Type| {
            s.subsume(span, a, b).is_ok() || s.fits_covariantly(span, a, b)
        };
        match (
            self.main_subst.flatten_bounded(sub, 4_000),
            self.main_subst.flatten_bounded(sup, 4_000),
        ) {
            (Type::Array(a), Type::Array(b)) | (Type::Map(a), Type::Map(b)) => inner(self, &a, &b),
            // A union's (a sum's) arm of the same kind: `String[]` where a
            // `Json` is expected would fit its `Json[]`.
            (sub @ (Type::Array(_) | Type::Map(_) | Type::Row(_)), Type::Maybe(_, value)) => {
                self.fits_covariantly(span, &sub, &value)
            }
            (sub @ (Type::Array(_) | Type::Map(_) | Type::Row(_)), Type::Union(arms)) => {
                arms.iter().any(|arm| {
                    let arm = match self.zonk_head(arm) {
                        Type::Named(id, args) if !self.is_nominal_type(id) => self
                            .unroll_named(id, &args)
                            .unwrap_or(Type::Named(id, args)),
                        arm => arm,
                    };
                    std::mem::discriminant(&arm) == std::mem::discriminant(&sub)
                        && self.fits_covariantly(span, &sub, &arm)
                })
            }
            (Type::Row(r1), Type::Row(r2))
                if r1.is_closed() && r2.is_closed() && r1.props.keys().eq(r2.props.keys()) =>
            {
                r1.props
                    .iter()
                    .zip(r2.props.values())
                    .all(|((_, f1), f2)| inner(self, &f1.ty, &f2.ty))
            }
            _ => false,
        }
    }

    /// For two record types, which fields one has and the other lacks:
    /// what a mismatch between them is usually about.
    fn row_difference(&self, expected: &Type, found: &Type) -> Option<String> {
        let (Type::Row(e), Type::Row(f)) = (
            self.main_subst.flatten_bounded(expected, 4_000),
            self.main_subst.flatten_bounded(found, 4_000),
        ) else {
            return None;
        };
        let visible = |r: &crate::types::RowType| -> Vec<String> {
            r.props
                .iter()
                .filter(|(k, v)| {
                    k.0 != crate::types::CALLABLE_KEY
                        && matches!(
                            self.main_subst.resolve_presence(&v.presence),
                            crate::types::Presence::Pre
                        )
                })
                .map(|(k, _)| k.0.clone())
                .collect()
        };
        let (ek, fk) = (visible(&e), visible(&f));
        let missing: Vec<&String> = ek
            .iter()
            .filter(|k| !f.props.contains_key(&crate::types::PropName((*k).clone())))
            .collect();
        let extra: Vec<&String> = if e.is_closed() {
            fk.iter()
                .filter(|k| !e.props.contains_key(&crate::types::PropName((*k).clone())))
                .collect()
        } else {
            Vec::new()
        };
        let list = |ks: &[&String]| {
            let mut shown: Vec<String> = ks.iter().take(5).map(|k| format!("'{k}'")).collect();
            if ks.len() > 5 {
                shown.push(format!("… and {} more", ks.len() - 5));
            }
            shown.join(", ")
        };
        match (missing.is_empty(), extra.is_empty()) {
            (true, true) => None,
            (false, true) => Some(format!(
                "missing field{} {}",
                plural(missing.len()),
                list(&missing)
            )),
            (true, false) => Some(format!(
                "unexpected field{} {} (the expected record type is closed)",
                plural(extra.len()),
                list(&extra)
            )),
            (false, false) => Some(format!(
                "missing field{} {}; unexpected field{} {}",
                plural(missing.len()),
                list(&missing),
                plural(extra.len()),
                list(&extra)
            )),
        }
    }

    /// "Either-direction" subsumption used by symmetric operators
    /// like `===`, `!==`, and ordering comparisons, where the two
    /// operands just need to have a common possible value — neither
    /// flow-direction is privileged. Try `subsume(t1, t2)` then
    /// `subsume(t2, t1)`; commit on the first one that succeeds, fail
    /// with the original error if neither does.
    pub fn subsume_either(&mut self, span: Span, t1: &Type, t2: &Type) -> InferResult<()> {
        let snap = self.snapshot_inference();
        if self.quietly(|s| s.subsume(span, t1, t2)).is_ok() {
            return Ok(());
        }
        self.restore_snapshot(snap);
        self.subsume(span, t2, t1)
    }

    /// Normalise a list of would-be union members applying the
    /// literal-subsumption rule: a literal type is dropped from the union
    /// when its base type (`Number`/`String`/`Boolean`) is also present
    /// (e.g. `"a" | String` collapses to `String`, but `"a" | "b"` stays
    /// a closed literal union).
    pub(crate) fn normalise_union_members(members: Vec<Type>) -> Type {
        let mut has_number = false;
        let mut has_string = false;
        let mut has_boolean = false;
        for m in &members {
            match m {
                Type::Number => has_number = true,
                Type::String => has_string = true,
                Type::Boolean => has_boolean = true,
                _ => {}
            }
        }

        let filtered: Vec<Type> = members
            .into_iter()
            .filter(|m| match m {
                Type::Literal(LitValue::String(_)) => !has_string,
                Type::Literal(LitValue::Number(_)) => !has_number,
                Type::Literal(LitValue::Bool(_)) => !has_boolean,
                _ => true,
            })
            .collect();

        Type::union(filtered)
    }

    /// Extend the substitution with a new binding.
    ///
    /// `Subst::compose` keeps the existing binding on key
    /// collision, which silently drops constraints when a row tail
    /// variable acquires a *second* row constraint after `unify_rows`
    /// already bound it from a *first* one. The fix can't live in
    /// `compose` itself (`compose` runs on every existing binding on
    /// every extend, so a deep merge there blows up combinatorially —
    /// infernu's equivalent gets away with the same shape only
    /// because Haskell laziness defers the work). Instead, the
    /// caller of `extend_subst` is the right place to handle a
    /// collision: unify the new value with the existing one, so the
    /// substitution faithfully carries every constraint that was
    /// posed. Errors from that unification are propagated to the
    /// caller — silently dropping them lets a closed-row tail
    /// re-bind to an arbitrary row constraint, masking
    /// property-not-found errors at chained-method call sites.
    pub fn extend_subst(
        &mut self,
        span: crate::span::Span,
        var: TVarName,
        ty: Type,
    ) -> super::unify::UnifyResult<()> {
        // Path-compressing lookup. `resolve` chases Var → Var → …
        // chains and rewrites every visited entry to point at the
        // chain endpoint (Tarjan 1975). Subsequent collision checks
        // on any variable along that chain resolve in O(1).
        if let Some(existing) = self.main_subst.resolve(&var) {
            // Already bound — unify so we don't lose either side.
            return self.unify(span, &existing, &ty);
        }
        // Direct insert — no `Subst::compose` walk over the existing
        // substitution. The textbook Damas-Milner formulation
        // composes to keep the substitution idempotent (every RHS
        // already substituted-through), at O(N·S) per extend. We
        // skip that eager propagation: `Subst::resolve`'s path
        // compression collapses Var-chains on lookup, and
        // `apply_subst`'s recursive Var arm follows them
        // structurally — together they give the same observable
        // behaviour as compose, lazily, at O(α(N)) amortised per
        // lookup. This is the substitution-side half of destructive
        // unification (cf. OCaml `Btype`, GHC `TcMType`, rustc
        // `rustc_infer::infer::InferCtxt`); the type-variable
        // identity is still HashMap-keyed rather than a true
        // union-find table with rank, but the asymptotic cost
        // savings are the same. See
        // docs/destructive-unification-plan.md.
        // Mirror the binding into the Union-Find table so reads
        // through `crate::infer::zonk` see the same view as reads
        // through `apply_subst`. Step 3 will flip the reads over.
        let ty = std::sync::Arc::new(ty);
        self.mirror_extend(&var, &ty);
        self.main_subst.insert_shared(var.clone(), ty.clone());
        // Invariant probe (debug only): after every binding, the
        // Union-Find table and the HashMap must agree on the
        // chain endpoint for `var`. apply_subst follows the chain
        // through main_subst; zonk-on-Type chases through the
        // table. The two must land at the same flex root (modulo
        // shallow row-tail semantics, which we don't probe here
        // — see `zonk_row_with_visited` for why row tails can
        // legitimately diverge in representation).
        #[cfg(debug_assertions)]
        self.assert_mirror_consistent(&var);
        Ok(())
    }

    /// Debug-only: verify that `zonk(Var(var))` and
    /// `apply_subst(Var(var))` agree on the chain endpoint
    /// (modulo intermediate variable id). The check is intentionally
    /// non-strict on row tails because `RowType::apply_subst` is
    /// shallow-on-one-hop while `zonk` chases through `find` to the
    /// root; the two representations are observationally equivalent
    /// for downstream unification but not bit-for-bit equal.
    #[cfg(debug_assertions)]
    fn assert_mirror_consistent(&mut self, var: &TVarName) {
        let TVarName::Flex(_) = var else { return };
        let ty_var = Type::Var(var.clone());
        // Both sides write the binding out as a tree: one that mentions
        // large types in many places (elements chained through
        // `appendChild`) is exponentially larger, and the check alone
        // would run out of memory. Such a binding isn't probed.
        const PROBE_CAP: usize = 20_000;
        if self.main_subst.flattened_size(&ty_var, PROBE_CAP) >= PROBE_CAP {
            return;
        }
        // Nor one holding a module namespace: `flatten` (which the size
        // counts) leaves it as it is, but both sides write its exports'
        // schemes out, graphs as any scheme's.
        fn holds_module(ty: &Type) -> bool {
            match ty {
                Type::Module(_) => true,
                Type::Row(row) => {
                    row.props.values().any(|e| holds_module(&e.ty))
                        || matches!(&row.tail, RowTail::Recursive(_, args) if args.iter().any(holds_module))
                }
                Type::Func {
                    this_type,
                    params,
                    ret,
                } => {
                    this_type.as_deref().is_some_and(holds_module)
                        || params.iter().any(|p| holds_module(&p.ty))
                        || holds_module(ret)
                }
                Type::Array(t) | Type::Maybe(_, t) | Type::Promise(t) | Type::Map(t) => {
                    holds_module(t)
                }
                Type::Tuple(ts) | Type::Union(ts) | Type::Named(_, ts) => {
                    ts.iter().any(holds_module)
                }
                _ => false,
            }
        }
        if holds_module(&self.main_subst.flatten(&ty_var)) {
            return;
        }
        let via_subst = self.main_subst.apply(&ty_var);
        let via_zonk = super::zonk::zonk(&mut self.var_table, &self.main_subst, &ty_var);
        // If either side reached a non-Var (a structured type), the
        // structures must match exactly. If both sides remain a Var,
        // they should at minimum be in the same equivalence class
        // — but we can't check that without a costly walk. For now,
        // assert structural equality except on row tails (which the
        // shallow/find divergence makes flaky).
        if matches!(&via_subst, Type::Var(_)) && matches!(&via_zonk, Type::Var(_)) {
            return; // both still free; can't probe further cheaply
        }
        debug_assert_eq!(
            structural_norm(&via_subst),
            structural_norm(&via_zonk),
            "mirror invariant: zonk/apply_subst disagree on bound chain for {:?}",
            var
        );
    }

    /// Mirror an `extend_subst` write into the Union-Find table.
    /// Always called *before* the corresponding `main_subst.insert`,
    /// so the contracts of `bind` / `union` apply: the root must be
    /// `Unbound`. The collision case is handled by `extend_subst`'s
    /// caller running `resolve(var)` first.
    fn mirror_extend(&mut self, var: &TVarName, ty: &std::sync::Arc<Type>) {
        use super::var_table::Resolution;
        // Only flex variables ever appear as the LHS of a binding in
        // this codebase — `unify`'s `var_bind` rule only fires on
        // `Flex(_)`. Skolems on the LHS would be a caller bug.
        let id = match var {
            TVarName::Flex(id) => *id,
            TVarName::Skolem(_) => return,
        };
        // Some test paths synthesise variable ids directly without
        // going through `fresh_flex`. Pad the table so the index is
        // in range; padding cells are `Unbound { level: 0 }` which is
        // the right starting point for a never-allocated variable.
        self.var_table.ensure_id(id);
        if let Type::Var(TVarName::Flex(other)) = &**ty {
            self.var_table.ensure_id(*other);
            let root_a = self.var_table.find(id);
            let root_b = self.var_table.find(*other);
            if root_a == root_b {
                return; // already in the same class
            }
            let res_a = self.var_table.root_resolution(root_a);
            let res_b = self.var_table.root_resolution(root_b);
            // Invariant we enforce on the mirror: at most one cell
            // in any equivalence class carries the structured
            // `Bound(_)` value; every other class member is a
            // `Link` to it. This is what keeps `zonk` cycle-free
            // for non-pathological inputs — if we instead *copied*
            // the bound value into both roots, two cells could end
            // up bound to types that mutually reference each other
            // and zonk would loop. The four cases below preserve
            // the invariant by linking rather than duplicating.
            // Linking keeps the class's shallower level; a bound root
            // lowered by it has what its type reaches lowered too.
            let lowered = match (&res_a, &res_b) {
                (Resolution::Unbound { .. }, Resolution::Unbound { .. }) => {
                    // Bias: point LHS → RHS. `extend_subst(α,
                    // Var(β))` is a directed binding in
                    // `main_subst` (`α → Var(β)`), so its chain
                    // endpoint via `apply_subst` is β. To keep
                    // `zonk` equivalent we make β the surviving
                    // root, not whichever rank picks. The union-
                    // by-rank optimisation costs us a constant
                    // factor here; the equivalence with
                    // `apply_subst` is worth more than the α(n)
                    // tightness on the chain length.
                    self.var_table.link_to_root(root_a, root_b)
                }
                (Resolution::Unbound { .. }, Resolution::Bound { .. }) => {
                    // root_a is free, root_b owns the value. Link
                    // root_a → root_b so the value stays in exactly
                    // one cell.
                    self.var_table.link_to_root(root_a, root_b)
                }
                (Resolution::Bound { .. }, Resolution::Unbound { .. }) => {
                    self.var_table.link_to_root(root_b, root_a)
                }
                (Resolution::Bound { .. }, Resolution::Bound { .. }) => {
                    // Both roots already bound. extend_subst's
                    // `resolve(&var)` at the call site is supposed
                    // to have caught this and recursed via `unify`
                    // — every code path that reaches mirror_extend
                    // should have a fresh, never-bound key on at
                    // least one side. If we ever observe this in
                    // practice, the mirror has drifted.
                    debug_assert!(
                        false,
                        "mirror_extend both-Bound: var_table has both roots bound \
                         but extend_subst's `resolve` didn't intercept. This \
                         indicates the var_table has aliased variables that \
                         main_subst does not — a real drift bug."
                    );
                    None
                }
                _ => None,
            };
            if let Some((ty, level)) = lowered {
                self.lower_levels(&ty, level);
            }
            return;
        }
        // Variable-to-structured: bind the root iff still free. What the
        // type reaches is lowered to the variable's level.
        let root = self.var_table.find(id);
        if self.var_table.is_free(root) {
            let level = self.var_table.bind_shared(root, ty.clone());
            self.lower_levels(ty, level);
        } else {
            // Reachable only if some prior `mirror_extend` (via
            // another alias of `id`) bound this root, but
            // `main_subst.resolve(&var)` at the call site
            // didn't see the alias in main_subst — a drift.
            debug_assert!(
                false,
                "mirror_extend Var-to-struct: root already Bound \
                 but extend_subst's `resolve` didn't intercept. \
                 Drift between var_table and main_subst."
            );
        }
    }

    /// Bind a presence variable to a presence. Same collision-as-unify
    /// discipline as `extend_subst` for type variables.
    pub fn extend_subst_presence(
        &mut self,
        span: crate::span::Span,
        pvar: crate::types::PVarName,
        pres: crate::types::Presence,
    ) -> super::unify::UnifyResult<()> {
        // Resolve through any existing chain first to avoid trivially
        // creating cycles.
        let resolved = self
            .main_subst
            .resolve_presence(&crate::types::Presence::Var(pvar.clone()));
        if !matches!(&resolved, crate::types::Presence::Var(v) if v == &pvar) {
            // Already bound — unify with the new presence instead.
            return self.unify_presence(span, &resolved, &pres);
        }
        // Occurs check: don't bind θ → Var(θ).
        if let crate::types::Presence::Var(other) = &pres {
            if other == &pvar {
                return Ok(());
            }
        }
        // An optional parameter of the program's own function can't be
        // absent (see `never_absent`); one bound to another passes that on.
        if self.never_absent.contains(&pvar.id()) {
            match &pres {
                crate::types::Presence::Abs => {
                    return Err(crate::error::TypeError::TypeMismatch {
                        expected: "a function that takes no more arguments than this slot \
                                   passes"
                            .to_string(),
                        found: "one with an optional (or default, or rest) parameter, which \
                                the slot may pass an argument of another type"
                            .to_string(),
                        span,
                    }
                    .into());
                }
                crate::types::Presence::Var(other) => {
                    self.never_absent.insert(other.id());
                }
                crate::types::Presence::Pre => {}
            }
        }
        // Direct insert — same destructive-unification discipline as
        // `extend_subst` above; presence chains are followed lazily
        // by `resolve_presence`.
        let level = self.var_table.presence_level(pvar.id());
        self.main_subst.insert_presence(pvar, pres.clone());
        // A variable it is bound to is at its level or shallower.
        if let crate::types::Presence::Var(other) = &pres {
            self.lower_presence_level(other, level);
        }
        Ok(())
    }

    /// Unify two presences. Implements the Remy '94 presence-level
    /// judgment: Pre~Pre and Abs~Abs are reflexive; Pre~Abs is an
    /// error; Var(theta) unifies with the other side by binding theta.
    pub fn unify_presence(
        &mut self,
        span: crate::span::Span,
        p1: &crate::types::Presence,
        p2: &crate::types::Presence,
    ) -> super::unify::UnifyResult<()> {
        use crate::types::Presence;
        let p1 = self.main_subst.resolve_presence(p1);
        let p2 = self.main_subst.resolve_presence(p2);
        // In words: a rigid presence is an annotation's optional field
        // (or parameter) as its own body sees it, which a caller may
        // leave out.
        let word = |p: &Presence| match p {
            Presence::Pre => "present",
            Presence::Abs => "absent",
            Presence::Var(v) if v.is_flex() => "not yet known",
            Presence::Var(_) => "optional (a caller of the annotated function may leave it out)",
        };
        match (&p1, &p2) {
            (Presence::Pre, Presence::Pre) | (Presence::Abs, Presence::Abs) => Ok(()),
            (Presence::Var(v1), Presence::Var(v2)) if v1 == v2 => Ok(()),
            (Presence::Var(v), other) | (other, Presence::Var(v)) if v.is_flex() => {
                self.extend_subst_presence(span, v.clone(), other.clone())
            }
            // Present against absent; or two distinct skolem pvars, or a
            // skolem ~ concrete: the skolem was supposed to remain
            // abstract.
            _ => Err(crate::error::TypeError::PresenceMismatch {
                expected: word(&p1).to_string(),
                found: word(&p2).to_string(),
                span,
            }
            .into()),
        }
    }

    /// Override a type variable binding in the substitution.
    /// Unlike extend_subst, this replaces any existing binding for the variable.
    /// Used when we discover a more specific type for a variable that was
    /// previously bound to a less specific type (e.g., Row -> Array).
    pub fn rebind_var(&mut self, var: TVarName, ty: Type) {
        // Mirror into the var_table by direct cell-rewrite. We can't
        // use `bind` here because the root may already be `Bound`
        // (that's exactly why `rebind_var` exists). Rewrite the
        // root's cell, trail-logging the previous state so a future
        // rollback restores it.
        // The variable keeps its level, to which the new type's
        // variables are lowered.
        let level = if let TVarName::Flex(id) = &var {
            self.var_table.ensure_id(*id);
            let root = self.var_table.find(*id);
            // A scheme's own binding is never replaced: its instances are
            // copies of it, which a later rebinding would leave apart from
            // it.
            debug_assert!(
                self.var_table.root_level(root) != super::var_table::GENERIC_LEVEL,
                "rebinding {var:?}, which a scheme quantifies or reaches its quantified \
                 variables through"
            );
            Some(self.var_table.force_bind_root(root, ty.clone()))
        } else {
            None
        };
        self.main_subst.insert(var, ty.clone());
        if let Some(level) = level {
            self.lower_levels(&ty, level);
        }
    }

    /// Register a named type definition.
    pub fn register_named_type(&mut self, def: TypeDef) {
        let id = def.id;
        if self.named_types.insert(id, def).is_some() {
            self.named_changed(id);
        }
        // Its body's variables are at its level (a redefined type keeps
        // its own; one defined afresh gets the current level).
        self.lower_named_body(id, None);
    }

    /// The class whose instance is the object literal at `span` (its
    /// factory's, which the class shares), its type registered as
    /// provisional if it isn't yet: a nominal type whose body is the
    /// instance being inferred (an open row its literal's members fill),
    /// which meets any row through that body until the class is branded.
    /// `None` for any other literal, or a class branded already.
    pub(in crate::infer) fn provisional_class_type(
        &mut self,
        span: (usize, usize),
    ) -> Option<TypeId> {
        let name = self.class_instances.get(&span)?.clone();
        let id = *self.reserved_class_ids.get(&name)?;
        if !self.named_types.contains_key(&id) {
            let instance = Type::Row(crate::types::RowType::empty_open(self.fresh_flex()));
            self.provisional_classes.insert(id);
            self.register_named_type(TypeDef::nominal(id, name, Vec::new(), instance));
        }
        self.provisional_classes.contains(&id).then_some(id)
    }

    /// `ty` with each generic class's type written without arguments (as
    /// its group made it before the class was branded, `new View(…)` in a
    /// peer) given its parameters: in the group, the class's one instance
    /// is the one being inferred, so its arguments are its parameters
    /// themselves, which generalising the group then quantifies.
    pub(crate) fn complete_class_args(&self, ty: &Type) -> Type {
        if self.class_params.is_empty() {
            return ty.clone();
        }
        ty.map_named(&mut |id, args| self.class_args(id, args))
    }

    /// `args` of named type `id`, a generic class's written without them
    /// given its parameters (see [`Self::complete_class_args`]).
    pub(crate) fn class_args(&self, id: TypeId, mut args: Vec<Type>) -> Vec<Type> {
        if let Some(params) = self.class_params.get(&id) {
            if args.len() < params.len() {
                args.extend(params[args.len()..].iter().cloned().map(Type::Var));
            }
        }
        args
    }

    /// Look up a named type definition.
    pub fn get_named_type(&self, id: TypeId) -> Option<&TypeDef> {
        self.named_types.get(&id)
    }

    /// Map from `TypeId` to declared name for every *named* type
    /// definition (brands and any other named def). Feeds
    /// `PrettyContext::with_nominal_names` so diagnostics and the
    /// printed program type render a brand as `UserId` / `Box<Number>`
    /// rather than the internal `μ<id>`. Anonymous equi-recursive types
    /// carry no name and are absent from the map.
    pub fn nominal_names(&self) -> HashMap<TypeId, String> {
        self.named_types
            .iter()
            .filter_map(|(id, def)| def.name.clone().map(|n| (*id, n)))
            .collect()
    }

    /// The printer for the types a user is shown (diagnostics, and the
    /// language server's hover and hints): brands and recursive aliases
    /// by their names, and a type that is another alias's body, its
    /// parameters instantiated, by that alias's name (`PaletteItem`,
    /// `DomEvent<a>`, rather than their records). An alias is structural,
    /// so a type equal to its body is that alias, wherever it came from.
    pub fn printer(&self) -> crate::types::PrettyContext {
        let mut aliases: Vec<(String, Vec<u32>, Type)> = self
            .type_aliases
            .iter()
            .filter(|(_, d)| d.ambiguous.is_none())
            .filter(|(_, d)| d.nominal_id.is_none() && d.rec_id.is_none() && !d.open_arity)
            .filter(|(_, d)| matches!(d.body, Type::Row(_) | Type::Union(_) | Type::Maybe(..)))
            .map(|(n, d)| (n.clone(), d.params.clone(), d.body.clone()))
            .collect();
        // Deterministic: of aliases with equal bodies, the first by name
        // (`DomEvent` first, over its synonyms `PointerEvent`, …).
        aliases.sort_by(|a, b| {
            let rank = |n: &str| if n == "DomEvent" { 0 } else { 1 };
            (rank(&a.0), &a.0).cmp(&(rank(&b.0), &b.0))
        });
        crate::types::PrettyContext::with_nominal_names(self.nominal_names())
            .naming_aliases(aliases)
    }

    /// Whether `id` refers to a declared nominal (branded) type rather
    /// than an auto-generated equi-recursive type. Drives unification:
    /// nominal types never unroll for identity.
    pub fn is_nominal_type(&self, id: TypeId) -> bool {
        self.named_types.get(&id).is_some_and(|d| d.nominal)
    }

    /// The key an identifier `name` at `span` (a use, a declaration or an
    /// assignment target) is bound under: the declaration binding
    /// resolution found, or the name for a global.
    pub(in crate::infer) fn key_of(&self, span: Span, name: &str) -> crate::infer::env::Key {
        match self.resolution.local_at(span, name) {
            Some(id) => crate::infer::env::Key::Local(id),
            None => crate::infer::env::Key::Name(name.to_string()),
        }
    }

    /// Declare the identifier `name` at `span` with `scheme`.
    pub(in crate::infer) fn bind(
        &mut self,
        env: &crate::infer::TypeEnv,
        span: Span,
        name: &str,
        scheme: TypeScheme,
        mutability: crate::infer::env::Mutability,
    ) -> Result<crate::infer::TypeEnv, crate::error::IntyError> {
        let key = self.key_of(span, name);
        self.rebind(env, key, span, name, scheme, mutability)
    }

    /// Bind `key` (the identifier `name` declared at `span`) to `scheme`,
    /// replacing any binding it had here: a hoisted placeholder takes its
    /// final scheme. A binding read before its declaration (hoisting)
    /// takes this type, and a second declaration of the same binding
    /// elsewhere must agree with the first.
    pub(in crate::infer) fn rebind(
        &mut self,
        env: &crate::infer::TypeEnv,
        key: crate::infer::env::Key,
        span: Span,
        name: &str,
        scheme: TypeScheme,
        mutability: crate::infer::env::Mutability,
    ) -> Result<crate::infer::TypeEnv, crate::error::IntyError> {
        if let crate::infer::env::Key::Local(id) = &key {
            if let Some((forward, _, _)) = self.forward_locals.remove(id) {
                let ty = self.instantiate(&scheme);
                self.unify(span, &forward, &ty)?;
            }
            match self.local_decl_spans.get(id) {
                Some(first) if *first != span => {
                    if let Some(earlier) = self.local_types.get(id).cloned() {
                        let earlier = self.instantiate(&earlier);
                        let now = self.instantiate(&scheme);
                        self.unify(span, &earlier, &now)?;
                    }
                }
                Some(_) => {}
                None => {
                    self.local_decl_spans.insert(*id, span);
                }
            }
            // A binding read outside the environment holding it is never
            // generalised over (see `read_binding`), declared again or not.
            if self.escaped_locals.contains(id) {
                self.lower_scheme_levels(&scheme, 0);
            }
            self.local_types.insert(*id, scheme.clone());
        }
        // What the environment holds is at the current level or shallower
        // (its quantified variables aside).
        self.lower_scheme_levels(&scheme, self.level());
        Ok(env.extend_key(
            key,
            name,
            crate::infer::env::Binding {
                scheme,
                mutability,
                declared: None,
                ambient: false,
                extendable: false,
            },
        ))
    }

    /// The binding the identifier `name` at `span` refers to. A binding
    /// of the program that `env` doesn't hold comes from `local_types`
    /// (and is held fixed in generalisation from then on); one not
    /// declared yet gets a fresh type its declaration will unify with.
    /// `None` only for an unknown global.
    pub(in crate::infer) fn read_binding(
        &mut self,
        env: &crate::infer::TypeEnv,
        span: Span,
        name: &str,
    ) -> Option<crate::infer::env::Binding> {
        let key = self.key_of(span, name);
        if let Some(b) = env.lookup_key(&key) {
            return Some(b.clone());
        }
        let crate::infer::env::Key::Local(id) = key else {
            return None;
        };
        self.escaped_locals.insert(id);
        let scheme = match self.local_types.get(&id) {
            Some(s) => {
                // Read where its environment isn't, it is held fixed from
                // now on: at the outermost level, as an environment that
                // never goes away would hold it.
                let s = s.clone();
                self.lower_scheme_levels(&s, 0);
                s
            }
            None => {
                let var = self.fresh_type_var();
                self.lower_levels(&var, 0);
                self.forward_locals
                    .insert(id, (var.clone(), name.to_string(), span));
                let s = TypeScheme::mono(var);
                self.local_types.insert(id, s.clone());
                s
            }
        };
        Some(crate::infer::env::Binding::mutable(scheme))
    }

    /// Unroll a named type at `args`: its body with its parameters
    /// replaced by them. A class's body is a graph whose part reaching its
    /// parameters is generic (`brand_class_factory`), and is copied, as an
    /// instance of a scheme is (`copy_named_body`); the rest is shared.
    /// The same arguments give the same copy: a type unrolled again (a
    /// unification going through a class's own instance in its body) is
    /// the type met before.
    pub fn unroll_named(&mut self, id: TypeId, args: &[Type]) -> Option<Type> {
        let def = self.named_types.get(&id)?;
        if def.params.is_empty() {
            return Some(def.body.clone());
        }
        let key = unroll_key(id, args);
        if let Some((_, made)) = self
            .unrolled
            .get(&key)
            .and_then(|made| made.iter().find(|(at, _)| at.as_slice() == args))
        {
            return Some(made.clone());
        }
        let (body, params) = (def.body.clone(), def.params.clone());
        let made = self.copy_named_body(&body, &params, args);
        self.unrolled
            .entry(key)
            .or_default()
            .push((args.to_vec(), made.clone()));
        self.unrolled_log.push(key);
        Some(made)
    }

    /// [`Self::unroll_named`] for readers that can't make variables: the
    /// parameters replaced where the body holds them itself, not through
    /// its bindings. Exact for a body with no generic part (an
    /// equi-recursive type's, `create_recursive_type`; a declared one's,
    /// written out), and for a class's at its own parameters.
    pub fn unroll_named_literal(&self, id: TypeId, args: &[Type]) -> Option<Type> {
        let def = self.named_types.get(&id)?;

        // Parameters to arguments, at once: an argument may mention a
        // parameter (the body unrolled at its own parameter), which a
        // transitive substitution would replace again, without end.
        let mut subst = Subst::simultaneous();
        for (param, arg) in def.params.iter().zip(args.iter()) {
            subst.insert(param.clone(), arg.clone());
        }

        Some(subst.apply(&def.body))
    }

    /// Add a pending constraint.
    pub fn add_constraint(&mut self, pred: TypePred, span: Span) {
        self.pending_constraints
            .push(PendingConstraint::new(pred, span));
    }

    /// Register a type class.
    pub fn register_type_class(&mut self, class: TypeClass) {
        self.type_classes.insert(class.name, class);
    }

    /// Instantiate a type scheme with fresh flexible variables (both
    /// type and presence). Each use site sees independent presence
    /// variables, so a scheme like `<θ>{x:Number, y:θ(String)} -> R`
    /// can be called once supplying `y` and once omitting it.
    pub fn instantiate(&mut self, scheme: &TypeScheme) -> Type {
        self.instantiate_recording(scheme).0
    }

    /// [`Self::instantiate`], also returning which fresh type replaced
    /// each quantified variable (empty for a monomorphic scheme).
    pub fn instantiate_recording(&mut self, scheme: &TypeScheme) -> (Type, Vec<(TVarName, Type)>) {
        self.instantiate_recording_at(scheme, Span::new(0, 0))
    }

    /// [`Self::instantiate_recording`] for a use at `span`, where the
    /// scheme's predicates are then checked (and reported).
    pub fn instantiate_recording_at(
        &mut self,
        scheme: &TypeScheme,
        span: Span,
    ) -> (Type, Vec<(TVarName, Type)>) {
        if scheme.is_mono() {
            return (scheme.body.ty.clone(), Vec::new());
        }
        // A copy of the scheme's generic part (`generic.rs`); its
        // predicates are pending constraints of the instance.
        let (ty, instantiation, preds) = self.copy_scheme(scheme, false);
        for pred in preds {
            self.pending_constraints
                .push(PendingConstraint::new(pred, span));
        }
        // What a promise holds is never a promise (nor a thenable): a
        // variable of the scheme that a `Promise<R>` holds is instantiated
        // to what awaiting gives back (`Await R R`). Else a `Promise<R>`
        // with `R` a promise would hold, at run time, that one's value
        // where the scheme's body takes it to be an `R`.
        if !instantiation.is_empty() {
            let mut promised = Vec::new();
            scheme.body.ty.for_each_promised_var(&mut |v| {
                if !promised.contains(v) {
                    promised.push(v.clone());
                }
            });
            for v in promised {
                if let Some((_, fresh)) = instantiation.iter().find(|(q, _)| *q == v) {
                    self.pending_constraints.push(PendingConstraint::new(
                        TypePred::await_value(fresh.clone(), fresh.clone()),
                        span,
                    ));
                }
            }
        }
        (ty, instantiation)
    }

    /// Skolemize a type scheme (for subsumption checking).
    /// Returns the skolem variables and the body type. Presence
    /// variables are also skolemized; if a caller needs the skolem
    /// pvars they can re-derive them from the substitution.
    pub fn skolemize(&mut self, scheme: &TypeScheme) -> (Vec<TVarName>, Type) {
        if scheme.is_mono() {
            return (vec![], scheme.body.ty.clone());
        }
        let (ty, instantiation, _) = self.copy_scheme(scheme, true);
        let skolems = instantiation
            .into_iter()
            .map(|(_, skolem)| match skolem {
                Type::Var(v) => v,
                other => unreachable!("a skolem copied to {other:?}"),
            })
            .collect();
        (skolems, ty)
    }

    /// Settle the `this` of callees called detached that weren't known
    /// at the call (`pending_detached`): one that uses no `this`, or is
    /// `Undefined`, was right to be; a method (which reads its object)
    /// is an error; one still unknown is pinned to `Undefined` unless the
    /// environment fixes it (`fixed`, at a generalisation: it would be
    /// generalised, in the type or in a constraint), and always when
    /// `fixed` is `None` (the program is done). Whether anything was
    /// pinned.
    pub(crate) fn settle_detached(&mut self, fixed: Option<&super::levels::GenFixed>) -> bool {
        let mut pinned = false;
        let mut keep = Vec::new();
        let methods: crate::fxhash::HashSet<crate::types::TVarId> = self
            .method_this_vars
            .clone()
            .into_iter()
            .filter_map(|id| self.var_table.find_if_present(id))
            .collect();
        for (this, span, callee) in std::mem::take(&mut self.pending_detached) {
            match self.zonk_head(&this) {
                Type::ArrowThis | Type::Undefined | Type::Error | Type::NewTarget => {}
                Type::Var(v) => {
                    if fixed.is_none_or(|fixed| !fixed.var(self, &v)) {
                        // A function whose body mentions `this` reads it, as
                        // `undefined` here; any other uses none (a function
                        // type whose body isn't seen says so), which a
                        // detached call accepts and an arrow function has.
                        let reads = matches!(&v, TVarName::Flex(id)
                            if self.var_table.find_if_present(*id).is_some_and(|r| methods.contains(&r)));
                        let pin = if reads {
                            Type::Undefined
                        } else {
                            Type::ArrowThis
                        };
                        if let Err(e) = self.unify(span, &Type::Var(v), &pin) {
                            self.push_error(e);
                        }
                        pinned = true;
                    } else {
                        keep.push((this, span, callee));
                    }
                }
                _ => self.push_error(crate::error::TypeError::DetachedThis { callee, span }.into()),
            }
        }
        self.pending_detached.extend(keep);
        pinned
    }

    /// Settle the `this` of callees called as methods that weren't known
    /// at the call (`pending_receivers`). One now known is checked against
    /// the receiver as at the call (`unify_this`): no `this`, or the
    /// receiver. One that is the `this` of a function whose body mentions
    /// `this` (`method_this_vars`) is that function's: it is called on the
    /// receiver. One still unknown stays unknown until the type being
    /// generalised reaches it (`reached`), and is then (and always when
    /// `reached` is `None`, the program done) a function that uses no
    /// `this`: a function type whose body isn't seen says it uses none,
    /// as an annotation does, and a call never makes a function a
    /// method. Whether anything was decided.
    pub(crate) fn settle_receivers(
        &mut self,
        reached: Option<&crate::fxhash::HashSet<TVarName>>,
    ) -> bool {
        let mut decided = false;
        let mut keep = Vec::new();
        let methods: crate::fxhash::HashSet<crate::types::TVarId> = self
            .method_this_vars
            .clone()
            .into_iter()
            .filter_map(|id| self.var_table.find_if_present(id))
            .collect();
        for pending in std::mem::take(&mut self.pending_receivers) {
            let PendingReceiver {
                this,
                receiver,
                span,
            } = pending.clone();
            let result = match self.zonk_head(&this) {
                Type::Var(TVarName::Flex(id))
                    if self
                        .var_table
                        .find_if_present(id)
                        .is_some_and(|r| methods.contains(&r)) =>
                {
                    self.record_origin(
                        TVarName::Flex(id),
                        TypeOrigin::MethodCall {
                            method: String::new(),
                            span,
                        },
                    );
                    self.unify_this(span, &this, &receiver)
                }
                Type::Var(v) if v.is_flex() => {
                    if reached.is_some_and(|r| !r.contains(&v)) {
                        keep.push(pending);
                        continue;
                    }
                    self.unify(span, &Type::Var(v), &Type::ArrowThis)
                }
                _ => self.unify_this(span, &this, &receiver),
            };
            decided = true;
            if let Err(e) = result {
                self.push_error(e);
            }
        }
        self.pending_receivers.extend(keep);
        decided
    }

    /// Check the object literals passed for parameters not known at the
    /// call ([`ClassName::Literal`]) that `reached` reaches (the type being
    /// generalised), or all when `reached` is `None` (the program done):
    /// one whose parameter is still unknown gives it its own type. But not
    /// one passed on to a method not known yet, which may still decide
    /// it: a generalised function carries that one to its uses, which
    /// know the method. Checking one may decide another's parameter: until
    /// none is decided.
    pub(crate) fn settle_literal_args(
        &mut self,
        reached: Option<&crate::fxhash::HashSet<TVarName>>,
    ) {
        loop {
            // The property reads whose receiver is known since (the
            // callee, `app.t`, of a `const app` bound since the call).
            if let Err(e) = self.simplify_has_props() {
                self.push_error(e);
            }
            let passed_on = self.all_passed_on();
            let mut found = None;
            for i in 0..self.pending_constraints.len() {
                let pred = &self.pending_constraints[i].pred;
                if pred.class != ClassName::Literal {
                    continue;
                }
                let slot = pred.types[0].clone();
                let settled = match (self.zonk_head(&slot), reached) {
                    (Type::Var(v), Some(reached)) => {
                        reached.contains(&v) && !passed_on.contains(&v)
                    }
                    _ => true,
                };
                if settled {
                    found = Some(i);
                    break;
                }
            }
            let Some(i) = found else { break };
            self.constraint_removals += 1;
            let c = self.pending_constraints.remove(i);
            if let Err(e) = self.resolve_constraint(&c.pred, c.span) {
                self.push_error_at(e, c.span);
            }
        }
    }

    /// Check the parameters (and fields) calls filled or skipped without
    /// deciding them (`pending_optional_params`). One decided since must
    /// agree with the call: a call can't skip one the function requires,
    /// nor pass one it doesn't take. One still undecided stays pending
    /// (and, at a generalisation, isn't quantified: see
    /// `generalize_seeded`), so a later decision is still checked; at the
    /// end (`done`) it is dropped: the call was fine either way. Returns
    /// the presence variables still pending.
    pub(crate) fn settle_optional_params(
        &mut self,
        done: bool,
    ) -> crate::fxhash::HashSet<crate::types::PVarName> {
        use crate::types::Presence;
        let mut keep = Vec::new();
        let mut open = crate::fxhash::HashSet::default();
        for (v, passed, span, slot) in std::mem::take(&mut self.pending_optional_params) {
            let wanted = if passed { Presence::Pre } else { Presence::Abs };
            match self.main_subst.resolve_presence(&Presence::Var(v.clone())) {
                Presence::Var(now) => {
                    if !done {
                        open.insert(now.clone());
                        keep.push((now, passed, span, slot));
                    }
                }
                decided if decided == wanted => {}
                _ => {
                    let (expected, found) = slot.mismatch(passed);
                    self.push_error(
                        crate::error::TypeError::TypeMismatch {
                            expected,
                            found,
                            span,
                        }
                        .into(),
                    )
                }
            }
        }
        self.pending_optional_params.extend(keep);
        open
    }

    /// What generalising `ty` at `fixed`'s level settles before choosing
    /// what to quantify: the pending method receivers, detached calls'
    /// `this` and `async` returns that would otherwise be generalised.
    /// (Branding a class runs it too: its parameters are what generalising
    /// it quantifies.)
    pub(crate) fn settle_before_generalising(
        &mut self,
        ty: &Type,
        fixed: &super::levels::GenFixed,
    ) {
        let level = fixed.level();
        // A method call's `this` first: a callee called both on a receiver
        // and detached that doesn't read `this` uses none, which both
        // calls accept; settling the detached call first would pin it to
        // `Undefined`, which the method call's receiver then contradicts.
        // (An object literal passed to a callee not known at the call
        // before that: checking it decides what it fits, which a receiver
        // may be.)
        // The variables generalising would quantify: the type's, and
        // those of the constraints it may carry.
        let reached = |s: &mut Self| {
            let mut reached: crate::fxhash::HashSet<TVarName> =
                s.deep_reach(&[ty], level).vars.into_iter().collect();
            for r in s
                .pending_constraint_reaches()
                .iter()
                .flat_map(|rs| rs.iter())
            {
                for v in r.vars.iter() {
                    reached.insert(s.root_name(v));
                }
            }
            reached.retain(|v| !fixed.var(s, v));
            reached
        };
        let literals = self
            .pending_constraints
            .iter()
            .any(|c| c.pred.class == ClassName::Literal);
        if literals {
            let reached = reached(self);
            self.settle_literal_args(Some(&reached));
        }
        if !self.pending_receivers.is_empty() {
            let reached = reached(self);
            self.settle_receivers(Some(&reached));
        }
        // A detached call's `this` that would be generalised is settled
        // then: as `Undefined`, what the call passes. (Which variables
        // the environment fixes doesn't change: one is bound to a type
        // without variables.)
        if !self.pending_detached.is_empty() {
            self.settle_detached(Some(fixed));
        }
    }

    /// Generalize a type at the current level: over the type and presence
    /// variables (Rémy '94) deeper than it, which nothing live reaches
    /// (`levels.rs`). Also collects relevant predicates from
    /// pending_constraints. `env` is the environment the scheme is bound
    /// in, which debug builds check it against
    /// (`debug_check_generalisation`).
    ///
    /// What the scheme quantifies, and the bindings reaching it, are then
    /// its own (generic): instantiating copies them (`generic.rs`).
    pub fn generalize(&mut self, env: &crate::infer::TypeEnv, ty: &Type) -> TypeScheme {
        let scheme = self.generalize_seeded(env, ty, &[]);
        self.mark_scheme_generic(&scheme);
        scheme
    }

    /// [`Self::generalize`], quantifying the variables `extra` too (where
    /// the environment doesn't fix them), with the constraints on them: a
    /// mutually recursive group's members are generalised over the same
    /// variables (see `infer_function_group`). What it quantifies isn't
    /// marked generic: a group's members share variables, and each is
    /// generalised as the others were not yet; the group marks its
    /// members' schemes once all are (`mark_scheme_generic`).
    pub fn generalize_seeded(
        &mut self,
        env: &crate::infer::TypeEnv,
        ty: &Type,
        extra: &[TVarName],
    ) -> TypeScheme {
        self.constraint_removals += 1;
        // A `Plus` on a known type is decided, not carried in the scheme.
        if let Err(e) = self.resolve_known_plus() {
            self.push_error(e);
        }
        // The scheme's type is `ty` as the substitution has it, a graph:
        // not written out, which for a type mentioning large types in
        // many places is exponentially larger. What it reaches through
        // its bindings (a row tail bound to more fields, …) is found
        // through them (`deep_reach`), and instantiating copies what
        // reaches a quantified variable (`generic.rs`).
        // What may be quantified is what is deeper than this level, once
        // what the environment fixes besides what it reaches is lowered
        // to it.
        let level = self.level();
        #[cfg(not(debug_assertions))]
        let _ = env;
        self.lower_fixed_at_generalisation(ty);
        let fixed = super::levels::GenFixed::new(level);
        self.settle_before_generalising(ty, &fixed);
        // The type, its head resolved (what settling bound included); a
        // generic class its group made (written without arguments) at its
        // parameters, which this then quantifies with the rest (where the
        // type's bindings hold one, instantiating completes it).
        let ty = self.zonk_head(ty);
        let ty = self.complete_class_args(&ty);
        // A parameter or field a call filled or skipped without deciding
        // isn't generalised while it is undecided: a generalised
        // function's callers would decide it apart from the call (one
        // passing a callback that needs the argument the call left out).
        // Kept monomorphic, a later decision is still checked against the
        // call (`settle_optional_params`).
        if !self.pending_optional_params.is_empty() {
            let open = self.settle_optional_params(false);
            for p in &open {
                self.lower_presence_level(p, level);
            }
        }
        let deep = self.deep_reach(&[&ty], level);
        let mut ty_vars: crate::fxhash::HashSet<TVarName> = deep.vars.into_iter().collect();
        ty_vars.extend(extra.iter().cloned());
        let pvars = deep.pvars;

        // Sort by TVarName id so the scheme's quantification order is
        // deterministic. `ty.free_vars()` returns a HashSet, whose
        // iteration order isn't stable even within a process — each
        // HashSet is seeded independently — which would otherwise make
        // the printed scheme `<a, b>...` non-deterministically map
        // letters to type-var slots across runs.
        // A variable that is bound in the substitution is not free, whatever
        // a (shallow) traversal of `ty` reports; `flatten` expands each
        // variable once, so a bound variable can survive in its output.
        let mut gen_vars: Vec<TVarName> = ty_vars
            .into_iter()
            .filter(|v| {
                let var = Type::Var(v.clone());
                v.is_flex() && self.zonk_head(&var) == var && !fixed.var(self, v)
            })
            .collect();
        gen_vars.sort_by_key(|v| v.id());

        // Presence variables follow the same rule as type variables: a
        // pvar reachable from the environment (e.g. an optional field of
        // a row a parameter's type is bound to) must stay monomorphic.
        let mut gen_pvars: Vec<crate::types::PVarName> = pvars
            .into_iter()
            .filter(|p| p.is_flex() && !fixed.pvar(self, p))
            .collect();
        gen_pvars.sort_by_key(|p| p.id());

        if gen_vars.is_empty() && gen_pvars.is_empty() {
            #[cfg(debug_assertions)]
            self.debug_check_generalisation(env, &gen_vars);
            TypeScheme::mono(ty)
        } else {
            // Collect the predicates that involve the generalized
            // variables. Their other variables are quantified too unless
            // the environment fixes them: a predicate's variable that the
            // type doesn't mention (the result of an unused `s.length`, or
            // of an `xs[i]`) must not be shared by every instantiation.
            // Quantifying one can pull in further predicates, so iterate.
            let mut gen_var_set: crate::fxhash::HashSet<_> = gen_vars.iter().cloned().collect();
            let in_type = gen_var_set.clone();
            let mut pred_vars: Vec<Vec<TVarName>> = Vec::new();
            let mut gen_pvar_set: crate::fxhash::HashSet<_> = gen_pvars.iter().cloned().collect();
            let mut scheme_preds = Vec::new();
            // Each constraint's variables through the substitution
            // (`reach`: a flattened copy can be far larger), found once:
            // the substitution doesn't change while constraints are taken.
            let reaches = self.pending_constraint_reaches();
            let mut remaining: Vec<(PendingConstraint, std::sync::Arc<Vec<_>>)> =
                std::mem::take(&mut self.pending_constraints)
                    .into_iter()
                    .zip(reaches.iter().cloned())
                    .collect();
            drop(reaches);
            loop {
                let mut rest = Vec::new();
                let mut took = false;
                for (constraint, reach) in remaining {
                    // Whether it mentions a generalised variable, found
                    // without building its flattened types. (Each variable
                    // by its class's root, as the type's are named by
                    // `deep_reach`: the substitution's chains may end at
                    // another member of the class.)
                    let mentions = |state: &Self, gen: &crate::fxhash::HashSet<TVarName>| {
                        reach.iter().any(|r: &crate::types::subst::Reach| {
                            r.vars.iter().any(|v| gen.contains(&state.root_name(v)))
                        })
                    };
                    if mentions(self, &gen_var_set) {
                        // As the substitution has it, as the type is: what a
                        // row's bound tail (a `Spread`'s rows) reaches is
                        // quantified through it (`reach`) and copied with it.
                        let mut pred = constraint.pred.clone();
                        for t in pred.types.iter_mut() {
                            let head = self.zonk_head(t);
                            *t = self.complete_class_args(&head);
                        }
                        // Where the requirement is written, for a failure of
                        // one of its instances at a call.
                        pred.origin.get_or_insert(constraint.span);
                        let vars: Vec<TVarName> = reach
                            .iter()
                            .flat_map(|r| r.vars.iter().map(|v| self.root_name(v)))
                            .collect();
                        let pvars: Vec<crate::types::PVarName> =
                            reach.iter().flat_map(|r| r.pvars.iter().cloned()).collect();
                        pred_vars.push(vars.clone());
                        for v in vars {
                            if v.is_flex()
                                && self.zonk_head(&Type::Var(v.clone())) == Type::Var(v.clone())
                                && !fixed.var(self, &v)
                                && gen_var_set.insert(v.clone())
                            {
                                gen_vars.push(v);
                            }
                        }
                        for p in pvars {
                            if p.is_flex()
                                && !fixed.pvar(self, &p)
                                && gen_pvar_set.insert(p.clone())
                            {
                                gen_pvars.push(p);
                            }
                        }
                        scheme_preds.push(pred);
                        took = true;
                    } else {
                        rest.push((constraint, reach));
                    }
                }
                remaining = rest;
                if !took {
                    break;
                }
            }
            self.pending_constraints = remaining.into_iter().map(|(c, _)| c).collect();
            // A narrowing whose result nothing mentions (`if (x) f();`)
            // asks nothing of the value tested: a value flowing into a
            // variable no one else decides always fits it.
            while let Some(i) = scheme_preds.iter().position(|pred| {
                let Some((_, Type::Var(left), Some(_))) = pred.as_strip() else {
                    return false;
                };
                let left = self.root_name(left);
                let mentions = pred_vars.iter().filter(|vars| vars.contains(&left)).count();
                mentions == 1 && gen_var_set.contains(&left) && !in_type.contains(&left)
            }) {
                if let Some((_, Type::Var(left), _)) = scheme_preds[i].as_strip() {
                    let left = self.root_name(left);
                    gen_vars.retain(|v| *v != left);
                }
                scheme_preds.remove(i);
                pred_vars.remove(i);
            }
            // A write constraint, or a `Testable`, whose type is already
            // known is decided here, not carried in the scheme to be found
            // out at each use (lean/ROADMAP.md, phase 1). On a variable it
            // stays. (A
            // `Plus` on a known type was decided by `simplify_has_props`.)
            let scheme_preds: Vec<TypePred> = scheme_preds
                .into_iter()
                .filter(|pred| {
                    if !matches!(
                        pred.class,
                        ClassName::IndexWrite
                            | ClassName::Keyed
                            | ClassName::FieldWrite
                            | ClassName::Testable
                            | ClassName::Stringable
                    ) {
                        return true;
                    }
                    let ty = self.zonk_head(&pred.types[0]);
                    // (On a skolem, an annotation's type parameter, it is
                    // decided: kept, the skolem would escape the scheme.)
                    if matches!(ty, Type::Var(TVarName::Flex(_))) {
                        return true;
                    }
                    let span = pred.origin.unwrap_or_default();
                    let decided = match pred.as_field_write() {
                        Some((_, name)) => {
                            let name = name.to_string();
                            self.resolve_field_write(&ty, &name, span)
                        }
                        None if pred.class == ClassName::Testable => {
                            self.resolve_testable(&ty, span)
                        }
                        None if pred.class == ClassName::Stringable => {
                            self.resolve_stringable(&ty, span)
                        }
                        None => self.resolve_index_write(&ty, span),
                    };
                    if let Err(e) = decided {
                        self.push_error(e);
                    }
                    false
                })
                .collect();
            // Of what the scheme took, a constraint whose subject (see
            // `ClassName::subject_positions`) nothing in the scheme reaches — not
            // its type, nor a constraint the type reaches — is vacuous in
            // every instance: there its subject is a fresh variable that
            // can be whatever meets it, and no caller sees it. Left in, it
            // shows as a requirement on a variable nothing mentions (an
            // instance of a generalised `const` relating to a placeholder
            // nothing used, an `Iterable` posed for an argument a call
            // left out). Only the scheme loses it: what stays pending is
            // what it would be with it, so a variable still to be decided
            // elsewhere (an enclosing function's `return`s) is still
            // checked when it is.
            let mut reached: crate::fxhash::HashSet<TVarName> =
                self.deep_reach(&[&ty], level).vars.into_iter().collect();
            reached.extend(extra.iter().cloned());
            // (And what the environment fixes, which it reaches.)
            let mut kept = vec![false; scheme_preds.len()];
            loop {
                let mut changed = false;
                for (i, pred) in scheme_preds.iter().enumerate() {
                    let subject_reached = pred
                        .class
                        .subject_positions(pred.types.len())
                        .iter()
                        .any(|&k| match &pred.types[k] {
                            // A bound one (where `flatten` cut a cycle of
                            // bindings) is known too.
                            Type::Var(v) if v.is_flex() => {
                                reached.contains(v)
                                    || self.main_subst.contains(v)
                                    || fixed.var(self, v)
                            }
                            // A known subject decides the constraint (or
                            // fails it at an instance): it isn't vacuous.
                            _ => true,
                        });
                    if !kept[i] && subject_reached {
                        kept[i] = true;
                        changed = true;
                        let deep = self.deep_reach(&pred.types.iter().collect::<Vec<_>>(), level);
                        reached.extend(deep.vars);
                    }
                }
                if !changed {
                    break;
                }
            }
            let scheme_preds: Vec<TypePred> = scheme_preds
                .into_iter()
                .zip(kept)
                .filter_map(|(pred, kept)| kept.then_some(pred))
                .collect();
            // A variable only a dropped constraint mentioned is nobody's.
            gen_vars.retain(|v| reached.contains(v));
            gen_vars.sort_by_key(|v| v.id());
            gen_pvars.sort_by_key(|p| p.id());

            #[cfg(debug_assertions)]
            self.debug_check_generalisation(env, &gen_vars);

            // (Equal ones by a key that equal ones share, compared only
            // within it: a scheme may take hundreds.)
            let mut tidy: Vec<TypePred> = Vec::new();
            let mut by_key: HashMap<u64, Vec<usize>> = HashMap::default();
            for p in scheme_preds {
                let same = by_key.entry(shallow_key(&p)).or_default();
                if !same.iter().any(|&i| tidy[i] == p) {
                    same.push(tidy.len());
                    tidy.push(p);
                }
            }
            let scheme_preds = tidy;
            TypeScheme::qualified_with_presence(gen_vars, gen_pvars, scheme_preds, ty)
        }
    }

    /// The type variables `env`'s bindings reach (see
    /// [`Self::vars_reached_from`]): what a module leaves for its
    /// importers to decide.
    pub fn reachable_vars(
        &mut self,
        env: &crate::infer::TypeEnv,
    ) -> crate::fxhash::HashSet<TVarName> {
        self.vars_reached_from(&env.free())
    }

    /// The type variables an importer may still decide at the end of a
    /// module imported with `env`: what `env`'s bindings reach, and what
    /// those of each module imported before do (a later importer may
    /// import that one, and decide what its bindings reach, whatever the
    /// module ending now imported of it). `env` is then counted among
    /// those modules'.
    pub fn importer_reachable_vars(
        &mut self,
        env: &crate::infer::TypeEnv,
    ) -> crate::fxhash::HashSet<TVarName> {
        self.note_imported_roots(env);
        let found = self.importer_reach();
        #[cfg(debug_assertions)]
        {
            let roots = self.imported_roots.clone();
            let afresh = self.vars_reached_from(&roots);
            debug_assert!(
                found == afresh,
                "the importers' reach, extended, differs from it found afresh: \
                 {} only extended, {} only afresh",
                found.difference(&afresh).count(),
                afresh.difference(&found).count()
            );
        }
        found
    }

    /// [`Self::vars_reached_from`] the roots of every module imported so
    /// far, extended from what it found at the last module's end
    /// ([`ImporterReach`]): rather than walking every earlier module's
    /// bindings again at each module's end (quadratic in modules), the
    /// walks go on from the substitution's writes since. Found afresh
    /// when a binding was replaced or undone below the last point, or a
    /// named type gone through changed.
    fn importer_reach(&mut self) -> crate::fxhash::HashSet<TVarName> {
        use crate::types::subst::SubstWrite;
        let mut cache = self.importer_reach.take().unwrap_or_default();
        // Still valid: nothing taken back since, no named type changed,
        // and no escaped local then or now. (Those are remembered by
        // `BindingId`, which is only the program's, and a local's scheme
        // may be replaced after it escaped: what they reach is found
        // afresh each time. At a module's end there are none: the
        // importer's own are put back by then.)
        let valid = cache.escaped.is_empty()
            && self.escaped_locals.is_empty()
            && cache.stamp.is_some_and(|stamp| {
                self.main_subst.writes_since(stamp).is_some_and(|writes| {
                    !writes.iter().any(|w| {
                        matches!(w, SubstWrite::Rebound(_) | SubstWrite::PresenceRebound(_))
                    })
                })
            })
            && cache
                .named
                .iter()
                .all(|(id, v)| self.named_versions.get(id).copied().unwrap_or(0) == *v);
        if !valid {
            cache = ImporterReach::default();
        } else if let Some(stamp) = cache.stamp {
            // What was reached free and has been bound since: walked
            // through now.
            let writes: Vec<SubstWrite> = self.main_subst.writes_since(stamp).unwrap_or_default();
            let mut bound: Vec<TVarName> = Vec::new();
            let mut pbound: Vec<crate::types::PVarName> = Vec::new();
            for w in writes {
                match w {
                    SubstWrite::Bound(v) => bound.push(v.clone()),
                    SubstWrite::PresenceBound(p) => pbound.push(p.clone()),
                    _ => {}
                }
            }
            let root_vars = &cache.root_vars;
            self.advance_reach(
                &mut cache.roots,
                &mut cache.roots_walk,
                &bound,
                &pbound,
                root_vars,
            );
            let none = crate::fxhash::HashSet::default();
            self.advance_reach(
                &mut cache.bodies,
                &mut cache.bodies_walk,
                &bound,
                &pbound,
                &none,
            );
            for (reach, walk) in cache.with_params.values_mut() {
                self.advance_reach(reach, walk, &bound, &pbound, &none);
            }
        }
        // New roots: each module's bindings since, and escaped locals.
        let mut new_roots: Vec<TVarName> = Vec::new();
        for id in &self.escaped_locals {
            if cache.escaped.insert(*id) {
                if let Some(scheme) = self.local_types.get(id) {
                    new_roots.extend(scheme.free_vars());
                    self.main_subst.reach_in(
                        &scheme.body.ty,
                        &mut cache.roots,
                        &mut cache.roots_walk,
                    );
                }
            }
        }
        new_roots.extend(
            self.imported_roots
                .vars
                .iter()
                .filter(|v| !cache.root_vars.contains(*v))
                .cloned(),
        );
        for v in new_roots {
            cache.root_vars.insert(v.clone());
            cache.roots.vars.insert(v.clone());
            self.main_subst
                .reach_in(&Type::Var(v), &mut cache.roots, &mut cache.roots_walk);
        }
        // The named types reached, as `vars_reached_from` goes through
        // them.
        let mut named: Vec<TypeId> = self.imported_roots.named.iter().copied().collect();
        named.extend(cache.roots.named.iter().copied());
        loop {
            named.extend(cache.bodies.named.iter().copied());
            for (reach, _) in cache.with_params.values() {
                named.extend(reach.named.iter().copied());
            }
            named.retain(|id| !cache.with_params.contains_key(id) && !cache.named.contains_key(id));
            named.sort_unstable();
            named.dedup();
            if named.is_empty() {
                break;
            }
            for id in std::mem::take(&mut named) {
                let version = self.named_versions.get(&id).copied().unwrap_or(0);
                cache.named.insert(id, version);
                let Some(def) = self.named_types.get(&id) else {
                    continue;
                };
                if def.params.is_empty() {
                    self.main_subst
                        .reach_in(&def.body, &mut cache.bodies, &mut cache.bodies_walk);
                } else {
                    let mut reach = crate::types::subst::Reach::default();
                    let mut walk = crate::types::subst::ReachWalk::default();
                    self.main_subst.reach_in(&def.body, &mut reach, &mut walk);
                    cache.with_params.insert(id, (reach, walk));
                }
            }
        }
        // The classes the roots reach, at their parameters (asked of now:
        // their versions kept).
        for id in cache.roots.named.iter() {
            cache
                .named
                .entry(*id)
                .or_insert_with(|| self.named_versions.get(id).copied().unwrap_or(0));
        }
        let mut found: crate::fxhash::HashSet<TVarName> = crate::fxhash::HashSet::default();
        for id in &cache.roots.named {
            if let Some(params) = self.class_params.get(id) {
                found.extend(params.iter().cloned());
            }
        }
        for (id, (reach, _)) in &cache.with_params {
            let Some(def) = self.named_types.get(id) else {
                continue;
            };
            let params: crate::fxhash::HashSet<TVarName> =
                def.params.iter().map(|p| self.root_name(p)).collect();
            found.extend(
                reach
                    .vars
                    .iter()
                    .filter(|v| !params.contains(&self.root_name(v)))
                    .cloned(),
            );
        }
        found.extend(cache.roots.vars.iter().cloned());
        found.extend(cache.bodies.vars.iter().cloned());
        cache.stamp = Some(self.main_subst.stamp());
        self.importer_reach = Some(cache);
        self.fd_closure(found)
    }

    /// `reach`'s variables bound since (`bound`, `pbound`, in the order
    /// they were): walked through, as a walk from scratch would; one of
    /// `keep` (a root, counted whether bound or not) stays.
    fn advance_reach(
        &self,
        reach: &mut crate::types::subst::Reach,
        walk: &mut crate::types::subst::ReachWalk,
        bound: &[TVarName],
        pbound: &[crate::types::PVarName],
        keep: &crate::fxhash::HashSet<TVarName>,
    ) {
        for v in bound {
            if reach.vars.contains(v) {
                if !keep.contains(v) {
                    reach.vars.remove(v);
                }
                self.main_subst.reach_in(&Type::Var(v.clone()), reach, walk);
            }
        }
        for p in pbound {
            if reach.pvars.remove(p) {
                self.main_subst.reach_presence_var(p, reach);
            }
        }
    }

    /// Count `env`'s bindings among those of the modules imported so far
    /// (see [`Self::importer_reachable_vars`]), without walking what they
    /// reach: for a module that ends with nothing pending, which no
    /// importer's set is then asked of.
    pub fn note_imported_roots(&mut self, env: &crate::infer::TypeEnv) {
        let free = env.free();
        self.imported_roots.vars.extend(free.vars);
        self.imported_roots.pvars.extend(free.pvars);
        self.imported_roots.named.extend(free.named);
    }

    /// The type variables `roots` (an environment's free part) reach:
    /// through the substitution, the bodies of the named types reached
    /// (less their parameters; a generic class's, which its group wrote
    /// without arguments, at its parameters), the locals read outside
    /// their scope (`escaped_locals`), and what the pending constraints'
    /// functional dependencies determine from those (`fd_determined`).
    fn vars_reached_from(
        &mut self,
        roots: &crate::infer::EnvFree,
    ) -> crate::fxhash::HashSet<TVarName> {
        use crate::types::subst::{Reach, ReachWalk};
        // One walk for the roots and the bodies without parameters: they
        // share much of what they reach (a module's types, the DOM's),
        // and only the union is wanted. A body with parameters has a walk
        // of its own: what it reaches is less its parameters, so what it
        // shares with another can't be left to that one's walk.
        let mut reach = Reach::default();
        let mut walk = ReachWalk::default();
        let mut vars: Vec<TVarName> = roots.vars.iter().cloned().collect();
        for id in &self.escaped_locals {
            if let Some(scheme) = self.local_types.get(id) {
                vars.extend(scheme.free_vars());
                self.main_subst
                    .reach_in(&scheme.body.ty, &mut reach, &mut walk);
            }
        }
        for v in &vars {
            reach.vars.insert(v.clone());
            self.main_subst
                .reach_in(&Type::Var(v.clone()), &mut reach, &mut walk);
        }
        let mut named: Vec<TypeId> = roots.named.iter().copied().collect();
        let mut seen: crate::fxhash::HashSet<TypeId> = crate::fxhash::HashSet::default();
        let mut found: crate::fxhash::HashSet<TVarName> = crate::fxhash::HashSet::default();
        // A generic class the roots reach through the substitution may be
        // one its group made, written without arguments
        // (`complete_class_args`): there it is at its parameters. (A
        // binding naming a class has it at its arguments.)
        for id in &reach.named {
            if let Some(params) = self.class_params.get(id) {
                found.extend(params.iter().cloned());
            }
        }
        loop {
            named.extend(reach.named.drain());
            let Some(id) = named.pop() else {
                break;
            };
            if !seen.insert(id) {
                continue;
            }
            let Some(def) = self.named_types.get(&id) else {
                continue;
            };
            if def.params.is_empty() {
                self.main_subst.reach_in(&def.body, &mut reach, &mut walk);
            } else {
                // (A parameter by its class's root: a class's body, a
                // graph, may hold a variable linked to one.)
                let params: crate::fxhash::HashSet<TVarName> =
                    def.params.iter().map(|p| self.root_name(p)).collect();
                let mut body = Reach::default();
                self.main_subst.reach(&def.body, &mut body);
                found.extend(
                    body.vars
                        .into_iter()
                        .filter(|v| !params.contains(&self.root_name(v))),
                );
                named.extend(body.named);
            }
        }
        found.extend(reach.vars);
        self.fd_closure(found)
    }

    /// `found` with what the pending constraints' functional dependencies
    /// determine from it (`fd_determined`), to a fixed point.
    fn fd_closure(
        &mut self,
        mut found: crate::fxhash::HashSet<TVarName>,
    ) -> crate::fxhash::HashSet<TVarName> {
        let reaches = self.pending_constraint_reaches();
        loop {
            let mut changed = false;
            for (c, rs) in self.pending_constraints.iter().zip(reaches.iter()) {
                for r in fd_determined(c.pred.class, rs, |v| found.contains(v)) {
                    for v in &r.vars {
                        changed |= found.insert(v.clone());
                    }
                }
            }
            if !changed {
                return found;
            }
        }
    }

    /// A named type's body, or its class's parameters, changed: what went
    /// through it is found again (`named_versions`).
    pub(in crate::infer) fn named_changed(&mut self, id: TypeId) {
        *self.named_versions.entry(id).or_insert(0) += 1;
    }

    /// What each pending constraint's types reach through the
    /// substitution, in order. Found again only when the substitution or
    /// the constraints have changed since: generalising asks several
    /// times (the functional dependencies, the receivers to settle, the
    /// constraints to take into the scheme).
    pub(crate) fn pending_constraint_reaches(
        &self,
    ) -> std::sync::Arc<Vec<std::sync::Arc<Vec<crate::types::subst::Reach>>>> {
        use crate::types::subst::{Reach, SubstWrite};
        use std::sync::Arc;
        let version = self.main_subst.version();
        let same_preds = |c: &ConstraintReaches| {
            c.ids.len() == self.pending_constraints.len()
                && c.ids
                    .iter()
                    .zip(&self.pending_constraints)
                    .all(|(id, p)| *id == p.id)
        };
        let old = self.constraint_reaches.borrow_mut().take();
        if let Some(c) = &old {
            if c.version == version && same_preds(c) {
                let reaches = c.reaches.clone();
                *self.constraint_reaches.borrow_mut() = old;
                #[cfg(debug_assertions)]
                self.debug_check_constraint_reaches(&reaches);
                return reaches;
            }
        }
        // Bring the reaches kept up to date: a variable one reached free
        // that has been bound since is replaced by what its binding
        // reaches (only the constraints watching it are looked at). A
        // binding replaced, and the reaches that may have gone through it
        // are found afresh; a presence's replaced, or one undone that they
        // went through, and all are.
        let mut index = ReachIndex::default();
        if let Some(c) = old {
            if let Some(writes) = self.main_subst.writes_since(c.stamp) {
                let mut bound: Vec<TVarName> = Vec::new();
                let mut pbound: Vec<crate::types::PVarName> = Vec::new();
                let mut rebound: Vec<TVarName> = Vec::new();
                let mut afresh = false;
                for w in writes {
                    match w {
                        SubstWrite::Compressed => {}
                        SubstWrite::Bound(v) => bound.push(v.clone()),
                        SubstWrite::PresenceBound(p) => pbound.push(p.clone()),
                        // A binding replaced (`rebind_var`): only the reaches
                        // that went through it are found again.
                        SubstWrite::Rebound(v) => rebound.push(v.clone()),
                        SubstWrite::PresenceRebound(_) => {
                            afresh = true;
                            break;
                        }
                    }
                }
                if !afresh {
                    drop(c.reaches);
                    index = c.index;
                    // The constraints whose types may reach a replaced
                    // binding (`Subst::may_reach`: no constraint it says
                    // can't reach one ever could, as its index keeps what
                    // was undone), and those no longer pending, are let go.
                    if !rebound.is_empty() {
                        let types_of: HashMap<u64, &[Type]> = self
                            .pending_constraints
                            .iter()
                            .map(|c| (c.id, c.pred.types.as_slice()))
                            .collect();
                        index.by_id.retain(|id, _| {
                            types_of.get(id).is_some_and(|ts| {
                                !ts.iter().any(|t| {
                                    rebound.iter().any(|x| self.main_subst.may_reach(x, t))
                                })
                            })
                        });
                    }
                    // Each constraint watching one, with the ones it watched.
                    type Bound = (Vec<TVarName>, Vec<crate::types::PVarName>);
                    let mut touched: HashMap<u64, Bound> = HashMap::default();
                    for v in bound {
                        for id in index.watch.remove(&v).unwrap_or_default() {
                            touched.entry(id).or_default().0.push(v.clone());
                        }
                    }
                    for p in pbound {
                        for id in index.pwatch.remove(&p).unwrap_or_default() {
                            touched.entry(id).or_default().1.push(p.clone());
                        }
                    }
                    let mut touched: Vec<(u64, Bound)> = touched.into_iter().collect();
                    touched.sort_unstable_by_key(|(id, _)| *id);
                    // What each variable bound since reaches, found once.
                    let mut of_var: HashMap<TVarName, Reach> = HashMap::default();
                    let mut of_pvar: HashMap<crate::types::PVarName, Reach> = HashMap::default();
                    // What a binding to a row reaches, by the row's fields
                    // (their map's identity: one map for rows with the same
                    // fields) and tail: variables bound to copies of one
                    // type (each method's `this`, bound to the instance's
                    // row) reach the same, found once. (The substitution
                    // doesn't change while these are found; the map is kept
                    // so that its identity isn't another's.)
                    let mut of_row: HashMap<
                        (usize, Option<TVarName>),
                        (crate::types::Props, Reach),
                    > = HashMap::default();
                    let mut of_var_reach = |v: &TVarName| -> Reach {
                        if let Some(a) = of_var.get(v) {
                            return a.clone();
                        }
                        let find = || {
                            let mut a = Reach::default();
                            self.main_subst.reach(&Type::Var(v.clone()), &mut a);
                            a
                        };
                        let row = match self.main_subst.get(v) {
                            Some(Type::Row(row)) => match &row.tail {
                                RowTail::Closed => Some((row, None)),
                                RowTail::Open(t) => Some((row, Some(t.clone()))),
                                RowTail::Recursive(..) => None,
                            },
                            _ => None,
                        };
                        let a = match row {
                            None => find(),
                            Some((row, tail)) => {
                                let key = (row.props.identity(), tail);
                                match of_row.get(&key) {
                                    Some((_, a)) => {
                                        #[cfg(debug_assertions)]
                                        {
                                            let b = find();
                                            assert!(
                                                a.vars == b.vars
                                                    && a.pvars == b.pvars
                                                    && a.named == b.named,
                                                "{v:?}: a binding to the same row reaches the same"
                                            );
                                        }
                                        a.clone()
                                    }
                                    None => {
                                        let a = find();
                                        of_row.insert(key, (row.props.clone(), a.clone()));
                                        a
                                    }
                                }
                            }
                        };
                        of_var.insert(v.clone(), a.clone());
                        a
                    };
                    for (id, (vs, ps)) in touched {
                        let Some(rs) = index.by_id.get_mut(&id) else {
                            continue;
                        };
                        let mut new_vars: Vec<TVarName> = Vec::new();
                        let mut new_pvars: Vec<crate::types::PVarName> = Vec::new();
                        for r in Arc::make_mut(rs) {
                            let hit: Vec<TVarName> =
                                vs.iter().filter(|v| r.vars.contains(*v)).cloned().collect();
                            for v in hit {
                                r.vars.remove(&v);
                                let add = of_var_reach(&v);
                                for w in add.vars {
                                    if r.vars.insert(w.clone()) {
                                        new_vars.push(w);
                                    }
                                }
                                for p in add.pvars {
                                    if r.pvars.insert(p.clone()) {
                                        new_pvars.push(p);
                                    }
                                }
                                r.named.extend(add.named);
                            }
                            let phit: Vec<crate::types::PVarName> = ps
                                .iter()
                                .filter(|p| r.pvars.contains(*p))
                                .cloned()
                                .collect();
                            for p in phit {
                                r.pvars.remove(&p);
                                let add = of_pvar.entry(p.clone()).or_insert_with(|| {
                                    let mut a = Reach::default();
                                    self.main_subst.reach_presence_var(&p, &mut a);
                                    a
                                });
                                for q in add.pvars.iter() {
                                    if r.pvars.insert(q.clone()) {
                                        new_pvars.push(q.clone());
                                    }
                                }
                            }
                        }
                        for w in new_vars {
                            index.watch.entry(w).or_default().push(id);
                        }
                        for q in new_pvars {
                            index.pwatch.entry(q).or_default().push(id);
                        }
                    }
                }
            }
        }
        // Each constraint's: the one kept for it, or found now.
        let mut ids = Vec::with_capacity(self.pending_constraints.len());
        let mut reaches = Vec::with_capacity(self.pending_constraints.len());
        for c in &self.pending_constraints {
            let rs = match index.by_id.get(&c.id) {
                Some(rs) => rs.clone(),
                None => {
                    let rs: Arc<Vec<Reach>> = Arc::new(
                        c.pred
                            .types
                            .iter()
                            .map(|t| {
                                let mut r = Reach::default();
                                self.main_subst.reach(t, &mut r);
                                r
                            })
                            .collect(),
                    );
                    index.watch_all(c.id, &rs);
                    index.by_id.insert(c.id, rs.clone());
                    rs
                }
            };
            ids.push(c.id);
            reaches.push(rs);
        }
        // Those no longer pending let go, once they are as many as those
        // that are (and what watches them with them).
        if index.by_id.len() > 2 * ids.len() + 64 {
            let live: crate::fxhash::HashSet<u64> = ids.iter().copied().collect();
            let mut by_id = std::mem::take(&mut index.by_id);
            by_id.retain(|id, _| live.contains(id));
            index.watch.clear();
            index.pwatch.clear();
            for (id, rs) in &by_id {
                index.watch_all(*id, rs);
            }
            index.by_id = by_id;
        }
        let reaches = Arc::new(reaches);
        *self.constraint_reaches.borrow_mut() = Some(ConstraintReaches {
            stamp: self.main_subst.stamp(),
            version,
            ids,
            reaches: reaches.clone(),
            index,
        });
        #[cfg(debug_assertions)]
        self.debug_check_constraint_reaches(&reaches);
        reaches
    }

    /// Debug-build invariant for [`Self::pending_constraint_reaches`]: what
    /// it kept and brought up to date is what a walk finds now.
    #[cfg(debug_assertions)]
    fn debug_check_constraint_reaches(
        &self,
        reaches: &[std::sync::Arc<Vec<crate::types::subst::Reach>>],
    ) {
        assert_eq!(reaches.len(), self.pending_constraints.len());
        // (The free variables: a binding replaced by a link to an equal
        // type reaches the same ones, though not always through the same
        // named types or bound variables.)
        let free = |vs: &crate::fxhash::HashSet<TVarName>| -> crate::fxhash::HashSet<TVarName> {
            vs.iter()
                .filter(|v| !self.main_subst.contains(v))
                .cloned()
                .collect()
        };
        let pfree = |ps: &crate::fxhash::HashSet<crate::types::PVarName>| -> crate::fxhash::HashSet<crate::types::PVarName> {
            ps.iter().filter(|p| !self.main_subst.contains_presence(p)).cloned().collect()
        };
        for (c, rs) in self.pending_constraints.iter().zip(reaches) {
            for (t, r) in c.pred.types.iter().zip(rs.iter()) {
                let mut fresh = crate::types::subst::Reach::default();
                self.main_subst.reach(t, &mut fresh);
                assert!(
                    free(&fresh.vars) == free(&r.vars) && pfree(&fresh.pvars) == pfree(&r.pvars),
                    "a kept reach of {:?} differs from a walk's: {:?} vs {:?}",
                    c.pred,
                    r,
                    fresh
                );
            }
        }
    }

    /// Debug-build invariant for [`Self::generalize`], derived independently
    /// of levels: no quantified variable is bound, and none is one the
    /// environment reaches (`vars_reached_from`: through the substitution,
    /// the named bodies reached less their parameters, escaped locals, and
    /// what pending constraints' functional dependencies determine from
    /// those), all found as a graph, not written out.
    #[cfg(debug_assertions)]
    fn debug_check_generalisation(&mut self, env: &crate::infer::TypeEnv, gen_vars: &[TVarName]) {
        let reached: crate::fxhash::HashSet<TVarName> = self
            .vars_reached_from(&env.free())
            .iter()
            .map(|v| self.root_name(v))
            .collect();
        for v in gen_vars {
            debug_assert!(
                !self.main_subst.contains(v),
                "generalize quantified {:?}, which is bound",
                v
            );
            debug_assert!(
                !reached.contains(&self.root_name(v)),
                "generalize quantified {:?}, which the environment reaches",
                v
            );
        }
    }

    /// Check if a type variable occurs in a type (occurs check).
    ///
    /// Walks `ty` through the substitution as it goes, each bound
    /// variable's type once: applying the substitution first copied the
    /// type whole, and a type that shares a large part (a DOM element's
    /// row, reached again through each of its event handlers' events) was
    /// expanded into a tree exponentially larger than itself.
    pub fn occurs_in(&self, var: TVarId, ty: &Type) -> bool {
        let mut seen = crate::fxhash::HashSet::default();
        self.occurs_in_impl(var, ty, &mut seen)
    }

    /// The type a variable is bound to, if it is bound and not yet seen.
    fn bound_unseen(&self, id: TVarId, seen: &mut crate::fxhash::HashSet<TVarId>) -> Option<&Type> {
        let bound = self.main_subst.get(&TVarName::Flex(id))?;
        seen.insert(id).then_some(bound)
    }

    fn occurs_in_impl(
        &self,
        var: TVarId,
        ty: &Type,
        seen: &mut crate::fxhash::HashSet<TVarId>,
    ) -> bool {
        match ty {
            Type::Number
            | Type::String
            | Type::Boolean
            | Type::Undefined
            | Type::Null
            | Type::Regex
            | Type::NewTarget
            | Type::ArrowThis
            | Type::TypedArray(_)
            | Type::Error => false,

            Type::Var(TVarName::Flex(id)) => {
                *id == var
                    || self
                        .bound_unseen(*id, seen)
                        .is_some_and(|b| self.occurs_in_impl(var, b, seen))
            }
            Type::Var(TVarName::Skolem(_)) => false,

            Type::Func {
                this_type,
                params,
                ret,
            } => {
                this_type
                    .as_ref()
                    .is_some_and(|t| self.occurs_in_impl(var, t, seen))
                    || params.iter().any(|p| self.occurs_in_impl(var, &p.ty, seen))
                    || self.occurs_in_impl(var, ret, seen)
            }

            Type::Row(row) => {
                row.props
                    .values()
                    .any(|e| self.occurs_in_impl(var, &e.ty, seen))
                    || match &row.tail {
                        RowTail::Open(TVarName::Flex(id)) => {
                            *id == var
                                || self
                                    .bound_unseen(*id, seen)
                                    .is_some_and(|b| self.occurs_in_impl(var, b, seen))
                        }
                        RowTail::Recursive(_, args) => {
                            args.iter().any(|a| self.occurs_in_impl(var, a, seen))
                        }
                        _ => false,
                    }
            }

            Type::Array(elem) => self.occurs_in_impl(var, elem, seen),
            Type::Maybe(_, inner) => self.occurs_in_impl(var, inner, seen),
            Type::Promise(inner) => self.occurs_in_impl(var, inner, seen),
            Type::Map(value) => self.occurs_in_impl(var, value, seen),
            Type::Tuple(elems) => elems.iter().any(|e| self.occurs_in_impl(var, e, seen)),

            Type::Named(_, args) => args.iter().any(|a| self.occurs_in_impl(var, a, seen)),

            Type::Literal(_) => false,
            Type::Union(members) => members.iter().any(|m| self.occurs_in_impl(var, m, seen)),

            // A module's exports are schemes: their free variables, less
            // what each quantifies (`module_free`), through their bindings
            // as any variable's.
            Type::Module(_) => self
                .module_free(ty)
                .0
                .iter()
                .any(|v| self.occurs_in_impl(var, &Type::Var(v.clone()), seen)),
        }
    }

    /// Check if a type variable occurs within a row type (for recursive type detection).
    /// Returns true if the variable occurs at the tail position of a row.
    /// (Walks through the substitution lazily, as [`Self::occurs_in`].)
    /// The fields of the row `ty` when it ends in `var` (its tail is
    /// `var`, through the rows, and recursive types' rows, its tail is
    /// bound to): every field on the way, the first of each label. `None`
    /// if it doesn't end in `var` (it ends in another variable, is closed,
    /// or isn't a row).
    ///
    /// Binding `var` to such a row makes no recursive type: a row's tail
    /// stands for the fields it doesn't list, so `ρ = {F | ρ}` says that
    /// `ρ` has the fields `F`, `ρ := {F | ρ'}`, and with no fields says
    /// nothing. (Made one, `μX. {F | X}` is a row that never ends:
    /// unifying it with another row extends that one's tail forever.)
    pub fn row_ends_in(
        &self,
        var: TVarId,
        ty: &Type,
    ) -> Option<std::collections::BTreeMap<crate::types::PropName, crate::types::FieldEntry>> {
        // Found before the fields are copied: most rows don't end in
        // `var`, and a row's fields (an object's methods) can be large.
        let reaches = self.row_chain_reaches(var, ty);
        debug_assert_eq!(
            reaches,
            self.row_chain_ends_in(var, ty, &mut |_| {}),
            "row_chain_reaches disagrees with the unrolled chain for {ty:?}"
        );
        if !reaches {
            return None;
        }
        let mut fields = std::collections::BTreeMap::new();
        self.row_chain_ends_in(var, ty, &mut |row| {
            for (k, e) in &row.props {
                fields.entry(k.clone()).or_insert_with(|| e.clone());
            }
        });
        Some(fields)
    }

    /// [`Self::row_chain_ends_in`] without its rows: whether `ty` is a
    /// chain of rows ending in `var`. A recursive type's body is read in
    /// place, its parameters looked up where the chain meets one, rather
    /// than copied at its arguments (`unroll_named_literal`) to follow one
    /// tail: this runs at every binding of a variable (`var_bind`), and
    /// the copies were a twentieth of checking a large program. It reads
    /// what that copy would hold: a parameter is its argument where it is
    /// a type, and in a row's tail where its argument is a variable (as
    /// `RowType::apply_subst` leaves any other); a named type's arguments
    /// are copied (small), with the parameters replaced.
    fn row_chain_reaches(&self, var: TVarId, ty: &Type) -> bool {
        let mut seen_vars = crate::fxhash::HashSet::default();
        let mut seen_named = crate::fxhash::HashSet::default();
        let mut cur: Type = ty.clone();
        // The named type whose body `cur` is in, and its arguments.
        let mut scope: Option<(TypeId, Vec<Type>)> = None;
        let argument = |scope: &Option<(TypeId, Vec<Type>)>, v: &TVarName| -> Option<Type> {
            let (id, args) = scope.as_ref()?;
            let def = self.named_types.get(id)?;
            let i = def.params.iter().position(|p| p == v)?;
            args.get(i).cloned()
        };
        loop {
            let next_var = match &cur {
                Type::Row(row) => match &row.tail {
                    RowTail::Open(v) => match argument(&scope, v) {
                        Some(Type::Var(arg)) => arg,
                        _ => v.clone(),
                    },
                    _ => return false,
                },
                Type::Var(v) => match argument(&scope, v) {
                    Some(arg) => {
                        cur = arg;
                        scope = None;
                        continue;
                    }
                    None => v.clone(),
                },
                Type::Named(id, args) if !self.is_nominal_type(*id) => {
                    if !seen_named.insert(*id) {
                        return false;
                    }
                    let Some(def) = self.named_types.get(id) else {
                        return false;
                    };
                    let args: Vec<Type> = match &scope {
                        Some((outer, outer_args)) => {
                            let outer_def = self.named_types.get(outer);
                            let mut subst = Subst::simultaneous();
                            if let Some(outer_def) = outer_def {
                                for (param, arg) in outer_def.params.iter().zip(outer_args) {
                                    subst.insert(param.clone(), arg.clone());
                                }
                            }
                            args.iter().map(|a| subst.apply(a)).collect()
                        }
                        None => args.clone(),
                    };
                    let body = def.body.clone();
                    scope = Some((*id, args));
                    cur = body;
                    continue;
                }
                _ => return false,
            };
            match next_var {
                TVarName::Flex(id) if id == var => return true,
                TVarName::Flex(id) => match self.bound_unseen(id, &mut seen_vars) {
                    Some(t) => {
                        cur = t.clone();
                        scope = None;
                    }
                    None => return false,
                },
                _ => return false,
            }
        }
    }

    /// Whether `ty` is a chain of rows (through their tails) ending in
    /// `var`; `each` is given each row of the chain, outermost first.
    fn row_chain_ends_in(
        &self,
        var: TVarId,
        ty: &Type,
        each: &mut dyn FnMut(&crate::types::RowType),
    ) -> bool {
        let mut seen_vars = crate::fxhash::HashSet::default();
        let mut seen_named = crate::fxhash::HashSet::default();
        let mut unrolled: Type;
        let mut cur = ty;
        loop {
            match cur {
                Type::Row(row) => {
                    each(row);
                    match &row.tail {
                        RowTail::Open(TVarName::Flex(id)) if *id == var => return true,
                        RowTail::Open(TVarName::Flex(id)) => {
                            match self.bound_unseen(*id, &mut seen_vars) {
                                Some(t) => cur = t,
                                None => return false,
                            }
                        }
                        _ => return false,
                    }
                }
                Type::Var(TVarName::Flex(id)) if *id == var => return true,
                Type::Var(TVarName::Flex(id)) => match self.bound_unseen(*id, &mut seen_vars) {
                    Some(t) => cur = t,
                    None => return false,
                },
                Type::Named(id, args) if !self.is_nominal_type(*id) => {
                    if !seen_named.insert(*id) {
                        return false;
                    }
                    match self.unroll_named_literal(*id, args) {
                        Some(t) => unrolled = t,
                        None => return false,
                    }
                    cur = &unrolled;
                }
                _ => return false,
            }
        }
    }

    pub fn is_inside_row_type(&self, var: TVarId, ty: &Type) -> bool {
        // A variable's type is looked at once outside a row and once
        // inside one (where finding `var` means more).
        let mut seen = [
            crate::fxhash::HashSet::default(),
            crate::fxhash::HashSet::default(),
        ];
        self.is_inside_row_type_impl(var, ty, false, &mut seen)
    }

    fn is_inside_row_type_impl(
        &self,
        var: TVarId,
        ty: &Type,
        in_row: bool,
        seen: &mut [crate::fxhash::HashSet<TVarId>; 2],
    ) -> bool {
        match ty {
            Type::Row(row) => {
                // Check if var is the row tail (a bound tail continues
                // the row)
                let tail = match &row.tail {
                    RowTail::Open(TVarName::Flex(id)) if *id == var => return true,
                    RowTail::Open(TVarName::Flex(id)) => self
                        .bound_unseen(*id, &mut seen[1])
                        .is_some_and(|b| self.is_inside_row_type_impl(var, b, true, seen)),
                    _ => false,
                };

                // Check inside properties - we're now inside a row
                tail || row
                    .props
                    .values()
                    .any(|e| self.is_inside_row_type_impl(var, &e.ty, true, seen))
            }

            Type::Func {
                this_type,
                params,
                ret,
            } => {
                // Function's 'this' parameter can create recursive types when inside rows
                // (this is the key for equi-recursive types with object methods)
                this_type
                    .as_ref()
                    .is_some_and(|t| self.is_inside_row_type_impl(var, t, in_row, seen))
                    || params
                        .iter()
                        .any(|p| self.is_inside_row_type_impl(var, &p.ty, in_row, seen))
                    || self.is_inside_row_type_impl(var, ret, in_row, seen)
            }

            Type::Var(TVarName::Flex(id)) if *id == var => {
                // Found the variable we're looking for
                // This is valid for recursion if we're inside a row
                in_row
            }
            Type::Var(TVarName::Flex(id)) => self
                .bound_unseen(*id, &mut seen[usize::from(in_row)])
                .is_some_and(|b| self.is_inside_row_type_impl(var, b, in_row, seen)),

            Type::Array(elem) | Type::Maybe(_, elem) => {
                self.is_inside_row_type_impl(var, elem, in_row, seen)
            }
            Type::Promise(inner) => self.is_inside_row_type_impl(var, inner, in_row, seen),
            Type::Map(value) => self.is_inside_row_type_impl(var, value, in_row, seen),
            // A recursive type's arguments, as a type written out there
            // would be: `t ~ μ<{c: () => t}>` (an instance whose field
            // holds the factory that made it) is solved by a recursive
            // type, not refused by the occurs check.
            Type::Named(_, args) => args
                .iter()
                .any(|a| self.is_inside_row_type_impl(var, a, in_row, seen)),
            Type::Tuple(elems) => elems
                .iter()
                .any(|e| self.is_inside_row_type_impl(var, e, in_row, seen)),

            _ => false,
        }
    }
}

/// What a pending constraint's functional dependencies determine, given
/// which variables are fixed (`fixed`): the reaches of its types that are
/// fixed once those it depends on are. A generalisation keeps them fixed
/// with what determines them.
/// A hash of what `TypePred`'s equality compares, shallowly: its class
/// and each type's variant, with a variable's name or a named type's id.
/// Equal predicates have equal keys.
fn shallow_key(p: &TypePred) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = rustc_hash::FxHasher::default();
    std::mem::discriminant(&p.class).hash(&mut h);
    p.types.len().hash(&mut h);
    for t in &p.types {
        std::mem::discriminant(t).hash(&mut h);
        match t {
            Type::Var(v) => v.hash(&mut h),
            Type::Named(id, args) => {
                id.hash(&mut h);
                args.len().hash(&mut h);
            }
            _ => {}
        }
    }
    h.finish()
}

pub(in crate::infer) fn fd_determined(
    class: ClassName,
    types: &[crate::types::subst::Reach],
    is_fixed: impl Fn(&TVarName) -> bool,
) -> Vec<&crate::types::subst::Reach> {
    let fixed = |r: &crate::types::subst::Reach| r.vars.iter().all(&is_fixed);
    match (class, types) {
        // container → index, element
        (ClassName::Indexable, [container, index, element]) => {
            if fixed(container) {
                vec![index, element]
            } else {
                vec![]
            }
        }
        // receiver → result (and a method call's `this`)
        (ClassName::HasProp, [receiver, _, determined @ ..]) => {
            if fixed(receiver) {
                determined.iter().collect()
            } else {
                vec![]
            }
        }
        // the type → what it holds besides nothing; what awaiting it gives
        (ClassName::Strip | ClassName::Await, [ty, sigma, ..]) => {
            if fixed(ty) {
                vec![sigma]
            } else {
                vec![]
            }
        }
        (ClassName::Chain, [read, result]) => {
            if fixed(read) {
                vec![result]
            } else {
                vec![]
            }
        }
        // what is read, and what reading it gives → the chain's result
        (ClassName::Chain, [carrier, read, result]) => {
            if fixed(carrier) && fixed(read) {
                vec![result]
            } else {
                vec![]
            }
        }
        // the operand and the fields before it → the result
        (ClassName::Spread, [operand, so_far, result]) => {
            if fixed(operand) && fixed(so_far) {
                vec![result]
            } else {
                vec![]
            }
        }
        // the container → its elements
        (ClassName::Iterable, [container, element]) => {
            if fixed(container) {
                vec![element]
            } else {
                vec![]
            }
        }
        (ClassName::Plus, _) => vec![],
        // Unknown shape: conservatively, any fixed variable fixes the
        // whole predicate.
        (_, types) => {
            if types.iter().any(|r| r.vars.iter().any(&is_fixed)) {
                types.iter().collect()
            } else {
                vec![]
            }
        }
    }
}

fn plural(n: usize) -> &'static str {
    if n == 1 {
        ""
    } else {
        "s"
    }
}

/// Whether `err` is a mismatch inside the types compared, at a member
/// of theirs (`UnificationError::member` and the like).
fn names_member(err: &IntyError) -> bool {
    use crate::error::TypeError;
    match err.as_type() {
        Some(
            TypeError::UnificationError { member, .. }
            | TypeError::ThisMismatch { member, .. }
            | TypeError::FieldPresenceMismatch { member, .. },
        ) => member.is_some(),
        _ => false,
    }
}

/// The `this` of a function type, bare or a callable row's call.
fn callable_this(ty: &Type) -> Option<Type> {
    match ty {
        Type::Func {
            this_type: Some(t), ..
        } => Some((**t).clone()),
        Type::Row(row) => row
            .props
            .get(&crate::types::PropName(
                crate::types::CALLABLE_KEY.to_string(),
            ))
            .and_then(|e| callable_this(&e.ty)),
        _ => None,
    }
}

/// How many parameters a function type (or a callable record's call
/// signature) lists.
fn callable_arity(ty: &Type) -> Option<usize> {
    match ty {
        Type::Func { params, .. } => Some(params.len()),
        Type::Row(row) => row
            .props
            .get(&crate::types::PropName(
                crate::types::CALLABLE_KEY.to_string(),
            ))
            .and_then(|e| callable_arity(&e.ty)),
        _ => None,
    }
}

/// A function type (or a callable record) with only its first `n`
/// parameters.
fn with_callable_arity(ty: &Type, n: usize) -> Type {
    match ty {
        Type::Func {
            this_type,
            params,
            ret,
        } => Type::Func {
            this_type: this_type.clone(),
            params: params[..n.min(params.len())].to_vec(),
            ret: ret.clone(),
        },
        Type::Row(row) => {
            let mut row = row.clone();
            let key = crate::types::PropName(crate::types::CALLABLE_KEY.to_string());
            row.props.edit(|props| {
                if let Some(e) = props.get_mut(&key) {
                    e.ty = with_callable_arity(&e.ty, n);
                }
            });
            Type::Row(row)
        }
        _ => ty.clone(),
    }
}

/// A function type (or a callable record) with its result replaced.
pub(crate) fn with_callable_result(ty: &Type, result: Type) -> Type {
    match ty {
        Type::Func {
            this_type, params, ..
        } => Type::Func {
            this_type: this_type.clone(),
            params: params.clone(),
            ret: Box::new(result),
        },
        Type::Row(row) => {
            let mut row = row.clone();
            let key = crate::types::PropName(crate::types::CALLABLE_KEY.to_string());
            row.props.edit(|props| {
                if let Some(e) = props.get_mut(&key) {
                    e.ty = with_callable_result(&e.ty, result);
                }
            });
            Type::Row(row)
        }
        _ => ty.clone(),
    }
}

/// A function type with its `this` replaced.
fn with_callable_this(ty: &Type, this: Type) -> Type {
    match ty {
        Type::Func { params, ret, .. } => Type::Func {
            this_type: Some(Box::new(this)),
            params: params.clone(),
            ret: ret.clone(),
        },
        Type::Row(row) => {
            let mut row = row.clone();
            let key = crate::types::PropName(crate::types::CALLABLE_KEY.to_string());
            row.props.edit(|props| {
                if let Some(e) = props.get_mut(&key) {
                    e.ty = with_callable_this(&e.ty, this);
                }
            });
            Type::Row(row)
        }
        _ => ty.clone(),
    }
}

/// At most this many origins are shown for one side of a mismatch.
pub(crate) const MAX_ORIGINS: usize = 6;

/// Sort `origins` by where they are, without repeats, at most
/// [`MAX_ORIGINS`].
pub(crate) fn tidy_origins(origins: &mut Vec<TypeOrigin>) {
    origins.sort_by_key(|o| (o.span().start, o.span().end));
    origins.dedup_by_key(|o| o.span());
    origins.truncate(MAX_ORIGINS);
}

/// A field of an object literal (see `InferState::literal_fields`).
#[derive(Debug, Clone)]
pub(crate) struct LiteralField {
    /// Its member path (`a.b` for `b` in a literal `a` holds).
    pub path: String,
    /// The whole field (`name: value`, or a method).
    pub span: Span,
    /// For a function: whether it reads `this` (a method or a
    /// `function` whose body mentions `this`; an arrow function doesn't).
    pub reads_this: Option<bool>,
}

/// The fields of an object literal, and of the literals its fields hold,
/// in source order.
fn collect_literal_fields(
    properties: &[crate::ast::PropDef],
    prefix: &str,
    out: &mut Vec<LiteralField>,
) {
    use crate::ast::{Expr, PropDef, PropKey};
    let name = |key: &PropKey| match key {
        PropKey::Ident(s) | PropKey::String(s) => s.clone(),
        PropKey::Number(n) => n.to_string(),
    };
    let path = |key: &PropKey| {
        if prefix.is_empty() {
            name(key)
        } else {
            format!("{prefix}.{}", name(key))
        }
    };
    for prop in properties {
        match prop {
            PropDef::Property {
                key, value, span, ..
            } => {
                let path = path(key);
                let reads_this = match value {
                    Expr::Function { arrow: true, .. } => Some(false),
                    Expr::Function { body, .. } => {
                        Some(crate::ast::free_idents::mentions_this_in_stmt(body))
                    }
                    _ => None,
                };
                out.push(LiteralField {
                    path: path.clone(),
                    span: *span,
                    reads_this,
                });
                if let Expr::Object { properties, .. } = value {
                    collect_literal_fields(properties, &path, out);
                }
            }
            PropDef::Method {
                key, body, span, ..
            } => out.push(LiteralField {
                path: path(key),
                span: *span,
                reads_this: Some(crate::ast::free_idents::mentions_this_in_stmt(body)),
            }),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A pending constraint's cached reach is found again when a binding
    /// it went through is replaced (`rebind_var`).
    #[test]
    fn a_rebinding_updates_a_pending_constraints_reach() {
        let mut state = InferState::new();
        let x = state.fresh_flex();
        let y = state.fresh_flex();
        let z = state.fresh_flex();
        let row = |v: &TVarName| {
            Type::Row(crate::types::RowType::closed(
                [(
                    crate::types::PropName("f".to_string()),
                    Type::Var(v.clone()),
                )]
                .into_iter()
                .collect(),
            ))
        };
        state
            .extend_subst(Span::default(), x.clone(), row(&y))
            .expect("binds");
        state.add_constraint(TypePred::testable(Type::Var(x.clone())), Span::default());
        let reached = |state: &InferState| -> crate::fxhash::HashSet<TVarName> {
            state
                .pending_constraint_reaches()
                .iter()
                .flat_map(|rs| rs.iter())
                .flat_map(|r| r.vars.iter().cloned())
                .collect()
        };
        assert!(reached(&state).contains(&y));

        state.rebind_var(x.clone(), row(&z));
        let after = reached(&state);
        assert!(after.contains(&z), "reaches `z`: {after:?}");
        assert!(!after.contains(&y), "no longer reaches `y`: {after:?}");
    }

    #[test]
    fn test_fresh_vars() {
        let mut state = InferState::new();

        let v1 = state.fresh_flex();
        let v2 = state.fresh_flex();
        let v3 = state.fresh_skolem();

        assert!(v1.is_flex());
        assert!(v2.is_flex());
        assert!(v3.is_skolem());
        assert_ne!(v1.id(), v2.id());
    }

    #[test]
    fn test_instantiate_mono() {
        let mut state = InferState::new();
        let scheme = TypeScheme::mono(Type::Number);
        let ty = state.instantiate(&scheme);
        assert_eq!(ty, Type::Number);
    }

    #[test]
    fn test_instantiate_poly() {
        let mut state = InferState::new();
        let scheme = TypeScheme::poly(
            vec![TVarName::Flex(100)],
            Type::simple_func(vec![Type::flex(100)], Type::flex(100)),
        );

        let ty = state.instantiate(&scheme);

        // Should be a function with fresh variables
        assert!(ty.is_func());
    }

    #[test]
    fn test_occurs_check() {
        let state = InferState::new();

        // var 0 occurs in (a0 -> a0)
        let func = Type::simple_func(vec![Type::flex(0)], Type::flex(0));
        assert!(state.occurs_in(0, &func));

        // var 1 does not occur in (a0 -> a0)
        assert!(!state.occurs_in(1, &func));

        // var 0 does not occur in Number
        assert!(!state.occurs_in(0, &Type::Number));
    }

    #[test]
    fn test_join_equal_types() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let r = state.join(span, &Type::Number, &Type::Number).unwrap();
        assert_eq!(r, Type::Number);
    }

    #[test]
    fn test_join_unifiable_types() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let v = Type::flex(0);
        // a flex var joined with Number unifies to Number
        let r = state.join(span, &v, &Type::Number).unwrap();
        assert_eq!(r, Type::Number);
    }

    #[test]
    fn test_join_disjoint_primitives_is_an_error() {
        // Branches don't form an implicit union.
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let err = state.join(span, &Type::Number, &Type::String).unwrap_err();
        assert!(
            err.to_string().contains("Branches have different types"),
            "{}",
            err
        );
    }

    #[test]
    fn test_join_with_null_is_an_error() {
        // No guessed sum (as in the model): `Number | Null` is said.
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        assert!(state.join(span, &Type::Number, &Type::Null).is_err());
        let sum = Type::union([Type::Number, Type::Null]);
        assert_eq!(state.join(span, &sum, &Type::Null).unwrap(), sum);
        assert_eq!(state.join(span, &Type::Number, &sum).unwrap(), sum);
    }

    #[test]
    fn test_union_of_disjoint_primitives_yields_union() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let r = state.union_of(span, &Type::Number, &Type::String);
        match r {
            Type::Union(members) => {
                assert_eq!(members.len(), 2);
                assert!(members.contains(&Type::Number));
                assert!(members.contains(&Type::String));
            }
            other => panic!("expected union, got {:?}", other),
        }
    }

    #[test]
    fn test_join_literal_with_base_collapses() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let r = state
            .join(span, &Type::lit_string("a"), &Type::String)
            .unwrap();
        assert_eq!(r, Type::String);
    }

    #[test]
    fn test_join_literals_widen_to_their_base() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        let r = state
            .join(span, &Type::lit_string("a"), &Type::lit_string("b"))
            .unwrap();
        assert_eq!(r, Type::String);
        // `union_of` keeps them distinct (a union of literal arms).
        match state.union_of(span, &Type::lit_string("a"), &Type::lit_string("b")) {
            Type::Union(m) => assert_eq!(m.len(), 2),
            other => panic!("expected union, got {:?}", other),
        }
    }

    #[test]
    fn test_join_does_not_leak_subst_on_failure() {
        let mut state = InferState::new();
        let span = Span::new(0, 0);
        // join Number ~ String: unification fails, substitution must be unchanged.
        let _ = state.join(span, &Type::Number, &Type::String);
        assert!(state.main_subst.is_empty());
    }

    #[test]
    fn test_skolemize() {
        let mut state = InferState::new();
        let scheme = TypeScheme::poly(vec![TVarName::Flex(0)], Type::flex(0));

        let (skolems, ty) = state.skolemize(&scheme);

        assert_eq!(skolems.len(), 1);
        assert!(skolems[0].is_skolem());
        assert!(ty.is_var());
    }
}

/// A method call whose callee's `this` wasn't known at the call (see
/// `InferState::settle_receivers`): its `this`, the receiver, and where.
/// One still unknown when settled is a function that uses no `this`. (A
/// call on a value an importer decides waits as a `HasProp`, resolved
/// against the importer's value.)
#[derive(Debug, Clone)]
pub(crate) struct PendingReceiver {
    pub(crate) this: Type,
    pub(crate) receiver: Type,
    pub(crate) span: Span,
}
