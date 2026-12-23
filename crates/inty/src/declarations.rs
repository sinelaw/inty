//! Emit `.d.js` declarations from a checked module.
//!
//! Walks a module's effective export table (produced by `crate::modules`)
//! and renders each export as a stdlib-style line:
//!
//! ```text
//! /** const NAME: T */
//! const NAME;
//! ```
//!
//! This is the public-surface artefact downstream tools consume — for
//! example, `fresh` uses it to publish each plugin's exported types so
//! other plugins can `import` against them. Internal (non-exported)
//! bindings are not emitted.
//!
//! # Public API
//!
//! ```ignore
//! pub fn emit_declarations(module: &CheckedModule) -> String;
//! ```
//!
//! `CheckedModule` bundles the inferred environment and the export
//! table for one source file, in the same shape `modules::load_module`
//! returns internally.

use crate::infer::TypeEnv;
use crate::modules::{ExportBinding, ExportEntry, ExportTable};
use crate::types::{PrettyContext, QualType, TVarName, Type, TypeScheme};

/// A fully type-checked module, ready for declaration emission.
///
/// Carries the inferred environment alongside the effective export
/// table (with `export … from` re-exports already resolved to inline
/// schemes). Shape matches what `crate::modules::load_module` produces
/// internally.
#[derive(Debug, Clone)]
pub struct CheckedModule {
    pub env: TypeEnv,
    pub exports: ExportTable,
}

impl CheckedModule {
    pub fn new(env: TypeEnv, exports: ExportTable) -> Self {
        CheckedModule { env, exports }
    }
}

/// Output flavor for [`emit_declarations`]. The default `Inty`
/// flavor matches `stdlib/*.d.js`; the `Ts` flavor produces TS
/// `declare const NAME: T;` lines suitable for a `.d.ts` consumer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum DeclarationFlavor {
    #[default]
    Inty,
    Ts,
}

/// Emit `.d.js` declarations for a checked module's exports.
///
/// Each export becomes a `/** const NAME: T */ const NAME;` pair.
/// Internal bindings are omitted. Output ends with a trailing newline.
///
/// Predicates on a scheme (e.g. `Plus a`) are dropped from the emitted
/// type — the existing stdlib annotation form has no surface for `where`
/// clauses and consumers rely on the body only. Polymorphic exports are
/// emitted with type variables in scope; the type parser auto-quantifies
/// at the binding level on re-import, matching how `stdlib/core.d.js`
/// declarations work.
pub fn emit_declarations(module: &CheckedModule) -> String {
    emit_declarations_with_flavor(module, DeclarationFlavor::Inty)
}

/// Emit declarations in the requested flavor. With
/// `DeclarationFlavor::Ts`, output uses TypeScript syntax — one
/// `declare const NAME: T;` line per export, suitable for a `.d.ts`
/// file other TS tooling can consume.
pub fn emit_declarations_with_flavor(module: &CheckedModule, flavor: DeclarationFlavor) -> String {
    let mut out = String::new();
    for entry in &module.exports {
        if let Some(scheme) = resolve_scheme(entry, &module.env) {
            match flavor {
                DeclarationFlavor::Inty => emit_one(&mut out, &entry.exported, &scheme),
                DeclarationFlavor::Ts => emit_one_ts(&mut out, &entry.exported, &scheme),
            }
        }
    }
    match flavor {
        // Long declarations laid out one parameter, field or union member
        // per line, as `inty fmt` lays out written ones (which keeps any
        // it can't read back as the same type on one line).
        DeclarationFlavor::Inty => crate::frontends::javascript::format::format_annotations(
            &out,
            crate::frontends::javascript::format::DEFAULT_WIDTH,
        )
        .unwrap_or(out),
        DeclarationFlavor::Ts => out,
    }
}

fn resolve_scheme(entry: &ExportEntry, env: &TypeEnv) -> Option<TypeScheme> {
    match &entry.binding {
        ExportBinding::Local(name) => env.lookup(name).cloned(),
        ExportBinding::Inline(s) => Some(s.clone()),
    }
}

/// `scheme` with what a test leaves of a value (`Strip a b` and its kin)
/// the value's own type, and what `a?.p` gives that of `a.p`: a value the
/// tests rule nothing out of, one of those the constraints admit.
fn with_tests_undone(scheme: &TypeScheme) -> TypeScheme {
    use crate::types::{ClassName, Subst, TypePred};
    let mut scheme = scheme.clone();
    let mut done = 0;
    while let Some(pred) = scheme.body.preds.get(done) {
        let same = match (pred.class, pred.types.as_slice()) {
            (ClassName::Strip, [value, left, ..]) => Some((left, value)),
            (ClassName::Chain, [.., read, result]) => Some((result, read)),
            _ => None,
        };
        let bound = match same {
            Some((a, b)) if a == b => None,
            Some((Type::Var(v), t) | (t, Type::Var(v)))
                if scheme.vars.contains(v) && !t.free_vars().contains(v) =>
            {
                Some((v.clone(), t.clone()))
            }
            _ => None,
        };
        done += 1;
        let Some((v, t)) = bound else { continue };
        let mut subst = Subst::empty();
        subst.insert(v.clone(), t);
        let preds: Vec<TypePred> = (scheme.body.preds.iter())
            .map(|p| TypePred {
                types: p.types.iter().map(|t| subst.apply(t)).collect(),
                ..p.clone()
            })
            .collect();
        scheme.vars.retain(|w| *w != v);
        scheme.body = QualType::with_preds(preds, subst.apply(&scheme.body.ty));
    }
    scheme
}

/// `scheme` with each `HasProp`-constrained quantified variable replaced
/// by an open object type with those fields — `a has {x: b} => (a) => b`
/// becomes `({x: b | c}) => b`. Declarations can't carry predicates (see
/// `emit_one`), and a property constraint is a requirement a consumer
/// must be held to; an object with the fields is the (sound, narrower)
/// type inty inferred for such a parameter before `HasProp`. A string or
/// array argument that the constraint would have admitted is rejected by
/// the declaration.
fn with_has_props_as_rows(scheme: &TypeScheme) -> TypeScheme {
    use crate::types::{FieldEntry, PropName, RowType, Subst};
    use std::collections::BTreeMap;
    let scheme = &with_tests_undone(scheme);
    let mut fields: Vec<(TVarName, BTreeMap<PropName, FieldEntry>)> = Vec::new();
    for pred in &scheme.body.preds {
        let Some((Type::Var(v), name, result)) = pred.as_has_prop() else {
            continue;
        };
        if !scheme.vars.contains(v) {
            continue;
        }
        let entry = match fields.iter_mut().find(|(w, _)| w == v) {
            Some((_, f)) => f,
            None => {
                fields.push((v.clone(), BTreeMap::new()));
                &mut fields.last_mut().expect("just pushed").1
            }
        };
        // Two reads of one property (`s.slice(i)`, `s.slice(i, j)`) can
        // only be one field: keep the first.
        entry
            .entry(PropName(name.to_string()))
            .or_insert_with(|| FieldEntry::pre(result.clone()));
    }
    if fields.is_empty() {
        return scheme.clone();
    }
    let first = scheme
        .vars
        .iter()
        .map(|v| v.id())
        .chain(scheme.body.ty.free_vars().iter().map(|v| v.id()))
        .max()
        .unwrap_or(0)
        + 1;
    let mut vars = scheme.vars.clone();
    let mut subst = Subst::empty();
    for (next, (v, props)) in (first..).zip(fields) {
        let tail = TVarName::Flex(next);
        vars.push(tail.clone());
        subst.insert(v, Type::Row(RowType::open_entries(props, tail)));
    }
    // A field's type can mention another receiver (`a has {p: b}`,
    // `b has {q: c}`): substitute until none is left, a few levels deep
    // (a receiver in its own fields is recursive and stays a variable).
    let mut ty = scheme.body.ty.clone();
    for _ in 0..8 {
        let next_ty = subst.apply(&ty);
        if next_ty == ty {
            break;
        }
        ty = next_ty;
    }
    TypeScheme {
        vars,
        pvars: scheme.pvars.clone(),
        body: QualType::simple(ty),
    }
}

/// `ty` with every callable row whose only extra is an open tail printed
/// as a plain function: `{(Number) => a | ρ}` → `(Number) => a`. The
/// annotation grammar has no row-tail syntax (it would read `a | ρ` as a
/// union return), and such a tail — the call site's "anything else the
/// function value carries" — says nothing a consumer must satisfy.
fn close_call_tails(ty: &Type) -> Type {
    use crate::types::{FuncParam, RowTail, RowType, CALLABLE_KEY};
    let f = close_call_tails;
    match ty {
        Type::Row(row) => {
            let props = row
                .props
                .iter()
                .map(|(k, e)| {
                    let mut e = e.clone();
                    e.ty = f(&e.ty);
                    (k.clone(), e)
                })
                .collect::<std::collections::BTreeMap<_, _>>();
            let only_call = props.len() == 1 && props.keys().all(|k| k.0 == CALLABLE_KEY);
            let tail = match (&row.tail, only_call) {
                (RowTail::Open(_), true) => RowTail::Closed,
                (t, _) => t.clone(),
            };
            Type::Row(RowType {
                props: props.into(),
                tail,
            })
        }
        Type::Func {
            this_type,
            params,
            ret,
        } => Type::Func {
            this_type: this_type.as_ref().map(|t| Box::new(f(t))),
            params: params
                .iter()
                .map(|p| FuncParam {
                    ty: f(&p.ty),
                    ..p.clone()
                })
                .collect(),
            ret: Box::new(f(ret)),
        },
        Type::Array(e) => Type::Array(Box::new(f(e))),
        Type::Maybe(z, e) => Type::Maybe(*z, Box::new(f(e))),
        Type::Promise(e) => Type::Promise(Box::new(f(e))),
        Type::Map(e) => Type::Map(Box::new(f(e))),
        Type::Tuple(ts) => Type::Tuple(ts.iter().map(f).collect()),
        Type::Union(ts) => Type::union(ts.iter().map(f).collect::<Vec<_>>()),
        other => other.clone(),
    }
}

/// [`close_call_tails`] over a whole scheme, dropping quantified
/// variables nothing mentions any more.
fn declarable(scheme: &TypeScheme) -> TypeScheme {
    use crate::types::TypePred;
    let ty = close_call_tails(&scheme.body.ty);
    let preds: Vec<TypePred> = scheme
        .body
        .preds
        .iter()
        .map(|p| TypePred {
            class: p.class,
            types: p.types.iter().map(close_call_tails).collect(),
            origin: p.origin,
            literal_args: p.literal_args.clone(),
            literal: p.literal.clone(),
            stored: p.stored,
        })
        .collect();
    let mut used = ty.free_vars();
    for p in &preds {
        used.extend(p.free_vars());
    }
    TypeScheme {
        vars: scheme
            .vars
            .iter()
            .filter(|v| used.contains(v))
            .cloned()
            .collect(),
        pvars: scheme.pvars.clone(),
        body: QualType::with_preds(preds, ty),
    }
}

fn emit_one(out: &mut String, name: &str, scheme: &TypeScheme) {
    let scheme = &declarable(scheme);
    let mut ctx = PrettyContext::new();
    // The whole scheme, `where` constraints included
    // (`<a> where Plus a => (a, a) => a`): the annotation parser reads
    // them back, so a consumer is held to them. (Dropping them let a
    // consumer call `add(true, false)`.)
    let body = ctx.format_scheme(scheme);
    out.push_str("/** const ");
    out.push_str(name);
    out.push_str(": ");
    out.push_str(&body);
    out.push_str(" */\n");
    out.push_str("const ");
    out.push_str(name);
    out.push_str(";\n");
}

fn emit_one_ts(out: &mut String, name: &str, scheme: &TypeScheme) {
    let scheme = &with_has_props_as_rows(scheme);
    let mut ctx = PrettyContext::new();
    let body = ctx.format_type_ts(&scheme.body.ty);
    out.push_str("declare const ");
    out.push_str(name);
    out.push_str(": ");
    out.push_str(&body);
    out.push_str(";\n");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::modules::ExportEntry;
    use crate::types::Type;

    fn make_env_with(name: &str, ty: Type) -> TypeEnv {
        TypeEnv::empty().extend(name.to_string(), TypeScheme::mono(ty))
    }

    #[test]
    fn plus_constraints_are_printed() {
        use crate::types::{TVarName, TypePred};
        let a = TVarName::Flex(0);
        let scheme = TypeScheme::qualified(
            vec![a.clone()],
            vec![TypePred::plus(Type::Var(a.clone()))],
            Type::simple_func(
                vec![Type::Var(a.clone()), Type::Var(a.clone())],
                Type::Var(a),
            ),
        );
        let env = TypeEnv::empty().extend("add".to_string(), scheme);
        let exports = vec![ExportEntry {
            exported: "add".to_string(),
            binding: ExportBinding::Local("add".to_string()),
        }];
        let out = emit_declarations(&CheckedModule::new(env, exports));
        assert_eq!(
            out,
            "/** const add: <a> where Plus a => (a, a) => a */\nconst add;\n"
        );
    }

    #[test]
    fn declarations_keep_their_constraints() {
        // `function len(s) { return s.length; }`:
        // `<a, b> where a has {length: b} => (a) => b`, printed as such —
        // the annotation parser reads `where` clauses back, so a consumer
        // is held to them (dropping them let a consumer pass anything).
        use crate::types::{TVarName, TypePred};
        let (a, b) = (TVarName::Flex(0), TVarName::Flex(1));
        let scheme = TypeScheme::qualified(
            vec![a.clone(), b.clone()],
            vec![TypePred::has_prop(
                Type::Var(a.clone()),
                "length",
                Type::Var(b.clone()),
            )],
            Type::simple_func(vec![Type::Var(a)], Type::Var(b)),
        );
        let env = TypeEnv::empty().extend("len".to_string(), scheme);
        let exports = vec![ExportEntry {
            exported: "len".to_string(),
            binding: ExportBinding::Local("len".to_string()),
        }];
        let out = emit_declarations(&CheckedModule::new(env, exports));
        assert_eq!(
            out,
            "/** const len: <a, b> where a has {length: b} => (a) => b */\nconst len;\n"
        );
    }

    #[test]
    fn emit_const_number() {
        let env = make_env_with("answer", Type::Number);
        let exports = vec![ExportEntry {
            exported: "answer".to_string(),
            binding: ExportBinding::Local("answer".to_string()),
        }];
        let module = CheckedModule::new(env, exports);
        let out = emit_declarations(&module);
        assert_eq!(out, "/** const answer: Number */\nconst answer;\n");
    }

    #[test]
    fn emit_function() {
        let env = make_env_with("id", Type::simple_func(vec![Type::String], Type::String));
        let exports = vec![ExportEntry {
            exported: "id".to_string(),
            binding: ExportBinding::Local("id".to_string()),
        }];
        let module = CheckedModule::new(env, exports);
        let out = emit_declarations(&module);
        assert_eq!(out, "/** const id: (String) => String */\nconst id;\n");
    }

    #[test]
    fn a_long_declaration_is_laid_out_one_parameter_per_line() {
        use crate::stdlib::load_lib;
        let ty = Type::simple_func(
            vec![
                Type::String,
                Type::Number,
                Type::Boolean,
                Type::simple_func(vec![Type::String], Type::Undefined),
                Type::simple_func(vec![Type::Number, Type::String], Type::Undefined),
                Type::simple_func(vec![], Type::Undefined),
            ],
            Type::Number,
        );
        let env = make_env_with("promptSpec", ty);
        let exports = vec![ExportEntry {
            exported: "promptSpec".to_string(),
            binding: ExportBinding::Local("promptSpec".to_string()),
        }];
        let module = CheckedModule::new(env, exports);
        let out = emit_declarations(&module);
        assert_eq!(
            out,
            "/** const promptSpec: (\n \
             *   String,\n \
             *   Number,\n \
             *   Boolean,\n \
             *   (String) => Undefined,\n \
             *   (Number, String) => Undefined,\n \
             *   () => Undefined,\n \
             * ) => Number */\n\
             const promptSpec;\n"
        );
        // The `.d.ts` flavor is left on one line.
        let ts = emit_declarations_with_flavor(&module, DeclarationFlavor::Ts);
        assert_eq!(ts.lines().count(), 1);
        // And the laid-out declaration reads back as the same type.
        let base = crate::builtins::initial_env();
        let mut state = crate::infer::InferState::new();
        let loaded = load_lib(&mut state, base, &out).unwrap();
        let scheme = loaded.lookup("promptSpec").unwrap();
        assert_eq!(
            PrettyContext::new().format_scheme(scheme),
            "(String, Number, Boolean, (String) => Undefined, (Number, String) => Undefined, () => Undefined) => Number"
        );
    }

    #[test]
    fn skips_internal_bindings() {
        let env = TypeEnv::empty()
            .extend("exported".to_string(), TypeScheme::mono(Type::Boolean))
            .extend("internal".to_string(), TypeScheme::mono(Type::Number));
        let exports = vec![ExportEntry {
            exported: "exported".to_string(),
            binding: ExportBinding::Local("exported".to_string()),
        }];
        let module = CheckedModule::new(env, exports);
        let out = emit_declarations(&module);
        assert!(out.contains("exported"));
        assert!(!out.contains("internal"));
    }

    #[test]
    fn ts_flavor_emits_declare_const_lines() {
        // TS-flavor output uses `declare const NAME: T;` with
        // lowercase TS primitives and `;`-separated object types.
        let env = TypeEnv::empty()
            .extend("answer".to_string(), TypeScheme::mono(Type::Number))
            .extend(
                "cfg".to_string(),
                TypeScheme::mono(Type::object([
                    ("name", Type::String),
                    ("count", Type::Number),
                ])),
            );
        let exports = vec![
            ExportEntry {
                exported: "answer".to_string(),
                binding: ExportBinding::Local("answer".to_string()),
            },
            ExportEntry {
                exported: "cfg".to_string(),
                binding: ExportBinding::Local("cfg".to_string()),
            },
        ];
        let module = CheckedModule::new(env, exports);
        let out = emit_declarations_with_flavor(&module, DeclarationFlavor::Ts);
        assert!(out.contains("declare const answer: number;"));
        assert!(out.contains("declare const cfg:"));
        // TS-flavor row should use semicolons between fields.
        assert!(out.contains("name: string"));
        assert!(out.contains("count: number"));
    }

    #[test]
    fn round_trip_through_load_lib() {
        use crate::infer::InferState;
        use crate::modules::check_module;
        use crate::stdlib::load_lib;
        use std::io::Write;

        // Hand-rolled temp dir to avoid adding a `tempfile` dev-dep —
        // matches the pattern in `modules::tests`.
        let base = std::env::temp_dir();
        let pid = std::process::id();
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = base.join(format!("inty-decls-{}-{}", pid, nonce));
        std::fs::create_dir_all(&dir).unwrap();

        let entry = dir.join("entry.js");
        let mut f = std::fs::File::create(&entry).unwrap();
        f.write_all(
            b"export var answer = 42;\n\
              export function id(x) { return x; }\n\
              export function add(a, b) { return a + b; }\n\
              var hidden = 99;\n",
        )
        .unwrap();
        drop(f);

        let mut state = InferState::new();
        let env = crate::builtins::initial_env();
        let (module_env, exports) = check_module(&mut state, env.clone(), &entry).unwrap();
        let module = CheckedModule::new(module_env, exports);
        let emitted = emit_declarations(&module);

        let _ = std::fs::remove_dir_all(&dir);

        assert!(emitted.contains("answer"));
        assert!(emitted.contains("id"));
        assert!(emitted.contains("add"));
        assert!(!emitted.contains("hidden"));

        let mut state2 = InferState::new();
        let env2 = load_lib(&mut state2, env, &emitted).unwrap();

        assert!(env2.lookup("answer").is_some());
        assert!(env2.lookup("id").is_some());
        assert!(env2.lookup("add").is_some());
        assert!(env2.lookup("hidden").is_none());
    }

    #[test]
    fn inline_reexport_uses_stored_scheme() {
        let env = TypeEnv::empty();
        let exports = vec![ExportEntry {
            exported: "fromOther".to_string(),
            binding: ExportBinding::Inline(TypeScheme::mono(Type::String)),
        }];
        let module = CheckedModule::new(env, exports);
        let out = emit_declarations(&module);
        assert_eq!(out, "/** const fromOther: String */\nconst fromOther;\n");
    }
}
