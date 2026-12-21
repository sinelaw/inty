//! Lowering of the frontend-neutral [`TypeAst`] IR into a concrete
//! [`Type`].
//!
//! This is the single semantic home for turning a parsed type expression
//! into an inty type: it mints fresh variables for [`TypeAst::Opaque`] and
//! defers union normalisation to [`Type::union`]. Every frontend's
//! annotation handling routes through here, so the rules live in one
//! place rather than being duplicated per surface syntax.

use crate::fxhash::HashMap;

use crate::error::{IntyError, TypeError};
use crate::span::Span;
use crate::types::{FuncParam, Type, TypeAst, CALLABLE_KEY};

use super::state::InferState;
use super::TypeEnv;

impl InferState {
    /// Lower a [`TypeAst`] into a [`Type`], allocating fresh type
    /// variables for opaque nodes from this state's counter.
    ///
    /// Each call uses a fresh, isolated variable scope, so any
    /// [`TypeAst::Var`] names mint independent variables. To share named
    /// variables across several expressions (e.g. all fields of a generic
    /// class), use [`InferState::lower_type_ast_scoped`] with a scope you
    /// thread across the calls.
    pub fn lower_type_ast(&mut self, ast: &TypeAst) -> Type {
        let mut scope = HashMap::default();
        self.lower_type_ast_scoped(ast, &mut scope)
    }

    /// Lower a [`TypeAst`] with both a type-variable `scope` and an `env`
    /// in scope. Used by the `.pyi` reader, which needs the variable scope
    /// for a stub's generics *and* an env so the stub's own class
    /// references resolve to their brands.
    pub fn lower_type_ast_scoped_in_env(
        &mut self,
        ast: &TypeAst,
        scope: &mut HashMap<String, Type>,
        env: &TypeEnv,
    ) -> Type {
        let saved = self.annotation_env.replace(env.clone());
        let ty = self.lower_type_ast_scoped(ast, scope);
        self.annotation_env = saved;
        ty
    }

    /// Lower a [`TypeAst`] with `env` in scope, so a class-name reference
    /// resolves to that class's type *by scope and qualification*: a bare
    /// name binds against `env` directly; a qualified `mod.Class` resolves
    /// through the `mod` module namespace. Used for `.py` parameter /
    /// return / variable annotations, where the import environment is
    /// available. Outside such contexts (alias bodies, `.pyi` reading)
    /// `lower_type_ast` is used and class refs fall back to opaque.
    pub fn lower_type_ast_in_env(&mut self, ast: &TypeAst, env: &TypeEnv) -> Type {
        let saved = self.annotation_env.replace(env.clone());
        let mut scope = HashMap::default();
        let ty = self.lower_type_ast_scoped(ast, &mut scope);
        self.annotation_env = saved;
        ty
    }

    /// Like [`InferState::lower_type_ast_in_env`], but additionally
    /// records `span` as the source location of the annotation being
    /// lowered. Unresolved `TypeAst::Ref` nodes then surface as
    /// [`TypeError::UnknownTypeRef`] anchored at that span, instead of
    /// silently degrading to a fresh variable. Used for user-authored
    /// `.py` annotations (parameters, return types, variable annotations)
    /// where a typo like `-> blabla` should be flagged; `.pyi` stubs
    /// keep using the span-less entry points so typeshed gaps stay
    /// quiet.
    pub fn lower_type_ast_in_env_with_span(
        &mut self,
        ast: &TypeAst,
        env: &TypeEnv,
        span: Span,
    ) -> Type {
        let saved_span = self.current_annotation_span.replace(span);
        let ty = self.lower_type_ast_in_env(ast, env);
        self.current_annotation_span = saved_span;
        ty
    }

    /// Resolve a (possibly qualified) class-name reference against the
    /// annotation env to the class's instance type. Returns `None` when
    /// there's no env in scope, the name isn't bound, the path doesn't go
    /// through module namespaces, or the binding isn't a class. `args` are
    /// the lowered type arguments from the annotation (`Box[int]`), used as
    /// the brand's parameters when present.
    fn resolve_ref_in_env(&mut self, path: &str, args: &[Type]) -> Option<Type> {
        let env = self.annotation_env.clone()?;
        let segments: Vec<&str> = path.split('.').collect();
        // Resolve the named thing: the head segment binds in `env`, and
        // each further segment is a member of the preceding namespace (an
        // `import mod` binds a row of exports; `import * as ns` a module).
        let mut cur = self.instantiate(&env.lookup(segments[0]).cloned()?);
        for seg in &segments[1..] {
            cur = self.namespace_member(&cur, seg)?;
        }
        class_instance_of(self, &cur, args)
    }

    /// Look up `name` as a member of a namespace value — a structural row
    /// (`import mod` → `{export: T, …}`) or a module namespace.
    fn namespace_member(&mut self, container: &Type, name: &str) -> Option<Type> {
        use crate::types::PropName;
        match container {
            Type::Row(row) => Some(row.props.get(&PropName(name.to_string()))?.ty.clone()),
            Type::Module(m) => Some(self.instantiate(&m.exports.get(name)?.clone())),
            Type::Var(_) => match self.zonk_head(container) {
                Type::Var(_) => None,
                resolved => self.namespace_member(&resolved, name),
            },
            _ => None,
        }
    }

    /// Lower a [`TypeAst`], resolving [`TypeAst::Var`] names through
    /// `scope`: the first occurrence of a name mints a fresh variable and
    /// records it, later occurrences reuse it. Threading one `scope` across
    /// multiple calls ties their shared type-variable names together.
    pub fn lower_type_ast_scoped(
        &mut self,
        ast: &TypeAst,
        scope: &mut HashMap<String, Type>,
    ) -> Type {
        match ast {
            TypeAst::Number => Type::Number,
            TypeAst::String => Type::String,
            TypeAst::Boolean => Type::Boolean,
            TypeAst::Null => Type::Null,
            TypeAst::Opaque => self.fresh_type_var(),
            TypeAst::Var(name) => {
                if let Some(ty) = scope.get(name) {
                    ty.clone()
                } else {
                    let v = self.fresh_type_var();
                    scope.insert(name.clone(), v.clone());
                    v
                }
            }
            TypeAst::Ref(name, args) => {
                let lowered_args: Vec<Type> = args
                    .iter()
                    .map(|a| self.lower_type_ast_scoped(a, scope))
                    .collect();
                match self.type_aliases.get(name).cloned() {
                    // Nominal alias: keep brand identity.
                    Some(def) if def.nominal_id.is_some() => {
                        Type::Named(def.nominal_id.unwrap(), lowered_args)
                    }
                    // Recursive structural alias: a reference to its
                    // equi-recursive definition (as the JavaScript type
                    // parser makes one).
                    Some(def) if def.rec_id.is_some() => {
                        Type::Named(def.rec_id.unwrap(), lowered_args)
                    }
                    // Structural alias: inline its body with the type
                    // arguments substituted for the alias parameters.
                    Some(def) => {
                        let subst: crate::fxhash::HashMap<u32, Type> =
                            def.params.iter().cloned().zip(lowered_args).collect();
                        super::type_parser::substitute_alias_body(&def.body, &subst, &mut || {
                            self.fresh_pvar()
                        })
                    }
                    // Not an alias: resolve the name *in scope* against the
                    // annotation env — a bare class name binds locally / by
                    // import, a qualified `mod.Class` goes through the
                    // module namespace. This brings in the class's real
                    // type only when the name is actually in scope.
                    None => match self.resolve_ref_in_env(name, &lowered_args) {
                        Some(ty) => ty,
                        // Genuinely unknown / out-of-scope name. If we're
                        // lowering a user-authored annotation (the entry
                        // point set `current_annotation_span`) this is a
                        // typo — surface it as a `UnknownTypeRef` so the
                        // user catches `-> blabla` and friends. Without a
                        // span we're inside a stub (typeshed / `.pyi`):
                        // keep the existing graceful-degradation contract
                        // and return a fresh variable so the import still
                        // type-checks against the half-modelled stub.
                        None => {
                            if let Some(span) = self.current_annotation_span {
                                self.push_error(IntyError::from(TypeError::UnknownTypeRef {
                                    name: name.clone(),
                                    span,
                                }));
                            }
                            self.fresh_type_var()
                        }
                    },
                }
            }
            TypeAst::Array(elem) => Type::array(self.lower_type_ast_scoped(elem, scope)),
            TypeAst::Tuple(elems) => Type::Tuple(
                elems
                    .iter()
                    .map(|e| self.lower_type_ast_scoped(e, scope))
                    .collect(),
            ),
            TypeAst::Map(value) => Type::map(self.lower_type_ast_scoped(value, scope)),
            TypeAst::Union(members) => {
                let lowered: Vec<Type> = members
                    .iter()
                    .map(|m| self.lower_type_ast_scoped(m, scope))
                    .collect();
                Type::union(lowered)
            }
            TypeAst::Lit(value) => Type::Literal(value.clone()),
            TypeAst::Func(params, ret) => {
                let func_params = params
                    .iter()
                    .map(|p| FuncParam::required(self.lower_type_ast_scoped(p, scope)))
                    .collect();
                let ret = self.lower_type_ast_scoped(ret, scope);
                Type::wrap_callable(Type::raw_func_with_params(None, func_params, ret))
            }
            TypeAst::Record(fields) => {
                let props = fields
                    .iter()
                    .map(|(name, t)| {
                        (
                            crate::types::PropName(name.clone()),
                            self.lower_type_ast_scoped(t, scope),
                        )
                    })
                    .collect();
                Type::Row(crate::types::RowType::closed(props))
            }
            TypeAst::Annotation { text, start } => self.lower_annotation_text(text, *start),
        }
    }

    /// A type in JavaScript's annotation syntax ([`TypeAst::Annotation`]),
    /// as a checked annotation gives it: a function type in it is called
    /// detached (`annotation_this`). One that doesn't parse is reported,
    /// and is then unknown.
    fn lower_annotation_text(&mut self, text: &str, start: Option<usize>) -> Type {
        let span = self.current_annotation_span.unwrap_or(Span::new(0, 0));
        let parsed = crate::infer::type_parser::parse_type_annotation_with_pvars(
            text,
            span,
            start,
            self.next_var_id(),
            self.next_pvar_id(),
            &self.type_aliases,
        );
        match self.annotation_or_report(parsed) {
            Some((ty, var_map, next_pvar)) => {
                if let Some(&max) = var_map.values().max() {
                    self.bump_var_id_to(max + 1);
                }
                self.bump_pvar_id_to(next_pvar);
                annotation_this(&ty, &Type::ArrowThis)
            }
            None => self.fresh_type_var(),
        }
    }
}

/// Extract a class's *instance* type from its constructor type. A class
/// binding is a callable row `{<CALL>: (params) => Instance}` (or a bare
/// function); the instance is the call's return — `Named(id, …)` for a
/// branded class, or the instance row for an unbranded one. `args`, when
/// non-empty, replace a branded instance's parameters (an annotation like
/// `Box[int]`). Returns `None` when `ctor` isn't a constructor shape, so
/// non-class bindings don't get mistaken for types.
fn class_instance_of(
    state: &mut super::state::InferState,
    ctor: &Type,
    args: &[Type],
) -> Option<Type> {
    use crate::types::PropName;
    // (Each part with its head resolved: an instance of the class's
    // scheme is a copy of its type as the substitution has it.)
    let ctor = state.zonk_head(ctor);
    let func = match &ctor {
        Type::Row(row) => state.zonk_head(&row.props.get(&PropName(CALLABLE_KEY.to_string()))?.ty),
        Type::Func { .. } => ctor.clone(),
        _ => return None,
    };
    let Type::Func { ret, .. } = func else {
        return None;
    };
    match state.zonk_head(&ret) {
        Type::Named(id, brand_args) => Some(Type::Named(
            id,
            if args.is_empty() {
                brand_args
            } else {
                args.to_vec()
            },
        )),
        // Unbranded class: the instance row itself is the type.
        row @ Type::Row(_) => Some(row),
        _ => None,
    }
}

/// Give each function type in a checked annotation the `this` it is
/// called with, where the annotation doesn't say (`this_type: None`,
/// which `unify` matches with any `this`, so a function that reads `this`
/// would pass for one that doesn't): none (`ArrowThis`), so it can be
/// called on an object, called detached or passed on, and only a function
/// that doesn't use `this` (an arrow, or one that doesn't mention it) has
/// the type. A method says its `this`, as TypeScript's first parameter
/// `this: T`, which is kept. `this` is what the annotated type itself is
/// called with, if it is a function. Declarations without a body to check
/// (`.d.js`) keep theirs.
pub(crate) fn annotation_this(ty: &Type, this: &Type) -> Type {
    let none = Type::ArrowThis;
    match ty {
        Type::Func {
            this_type,
            params,
            ret,
        } => {
            let this_type = match this_type.as_deref() {
                None => this.clone(),
                Some(t) => annotation_this(t, &none),
            };
            let params = params
                .iter()
                .map(|p| {
                    let mut p = p.clone();
                    p.ty = annotation_this(&p.ty, &none);
                    p
                })
                .collect();
            Type::Func {
                this_type: Some(Box::new(this_type)),
                params,
                ret: Box::new(annotation_this(ret, &none)),
            }
        }
        Type::Row(row) => {
            // A member uses no `this` unless it says; the row's call
            // signature is called with what the type itself is.
            let mut out = row.clone();
            out.props.edit(|props| {
                for (name, entry) in props.iter_mut() {
                    let member_this = if name.0 == CALLABLE_KEY {
                        this.clone()
                    } else {
                        none.clone()
                    };
                    entry.ty = annotation_this(&entry.ty, &member_this);
                }
            });
            Type::Row(out)
        }
        Type::Array(t) => Type::Array(Box::new(annotation_this(t, &none))),
        Type::Maybe(z, t) => Type::Maybe(*z, Box::new(annotation_this(t, this))),
        Type::Map(t) => Type::Map(Box::new(annotation_this(t, &none))),
        Type::Promise(t) => Type::Promise(Box::new(annotation_this(t, &none))),
        Type::Tuple(ts) => Type::Tuple(ts.iter().map(|t| annotation_this(t, &none)).collect()),
        Type::Union(ts) => Type::union(
            ts.iter()
                .map(|t| annotation_this(t, this))
                .collect::<Vec<_>>(),
        ),
        Type::Named(id, args) => Type::Named(
            *id,
            args.iter().map(|t| annotation_this(t, &none)).collect(),
        ),
        _ => ty.clone(),
    }
}

impl InferState {
    /// A declared or built-in function, which has no body to check, keeps
    /// its own `this` (`unify` matches a missing one with any); but what
    /// it is given, it uses as `annotation_this` reads a checked
    /// annotation: a function (a callback) is called detached and a
    /// member of an object on the object, unless the declaration says
    /// otherwise. Otherwise `[1, 2].map(o.m)` would pass a method that
    /// reads `this`.
    pub(crate) fn declared_callbacks_detached(&self, ty: &Type) -> Type {
        declared_this(ty, true, &Type::ArrowThis)
    }
}

/// `given` (a declaration's own value, or what it gives back) or not
/// (what it is given, which it calls with `this` if a function).
fn declared_this(ty: &Type, given: bool, this: &Type) -> Type {
    // What a declared function is given uses no `this` (`ArrowThis`).
    let u = Type::ArrowThis;
    match ty {
        Type::Func {
            this_type,
            params,
            ret,
        } => {
            let params = params
                .iter()
                .map(|p| {
                    let mut p = p.clone();
                    p.ty = declared_this(&p.ty, !given, &u);
                    p
                })
                .collect::<Vec<_>>();
            let this_type = if given {
                this_type.clone()
            } else {
                Some(this_type.clone().unwrap_or_else(|| Box::new(this.clone())))
            };
            Type::Func {
                this_type,
                params,
                ret: Box::new(declared_this(ret, given, &u)),
            }
        }
        Type::Row(row) if given => {
            let mut out = row.clone();
            out.props.edit(|props| {
                for entry in props.values_mut() {
                    entry.ty = declared_this(&entry.ty, true, &u);
                }
            });
            Type::Row(out)
        }
        // A function it is given may be a callable row, whose call is
        // called detached. Its other members, like those of any object
        // it is given, keep their `this`: tying them to the object, as
        // `annotation_this` does, makes a recursive type of each (the
        // standard library's events and files), and a built-in seldom
        // calls a method of what it is given.
        Type::Row(row) => {
            let mut out = row.clone();
            out.props.edit(|props| {
                if let Some(entry) =
                    props.get_mut(&crate::types::PropName(CALLABLE_KEY.to_string()))
                {
                    entry.ty = declared_this(&entry.ty, false, this);
                }
            });
            Type::Row(out)
        }
        Type::Array(t) => Type::Array(Box::new(declared_this(t, given, &u))),
        Type::Maybe(z, t) => Type::Maybe(*z, Box::new(declared_this(t, given, this))),
        Type::Map(t) => Type::Map(Box::new(declared_this(t, given, &u))),
        Type::Promise(t) => Type::Promise(Box::new(declared_this(t, given, &u))),
        Type::Tuple(ts) => Type::Tuple(ts.iter().map(|t| declared_this(t, given, &u)).collect()),
        Type::Union(ts) => Type::union(
            ts.iter()
                .map(|t| declared_this(t, given, this))
                .collect::<Vec<_>>(),
        ),
        _ => ty.clone(),
    }
}
