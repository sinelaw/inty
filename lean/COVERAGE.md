# Coverage: the model's typing rules and inty's

Ground rule 3 of the [roadmap](ROADMAP.md): every rule of the typing
judgement (`HasTypeS`, `Inty/Typing.lean`) names the inty functions it
models, and every function of inty's inference is either named here or
listed as not modelled, with why. `crates/inty/tests/lean_coverage.rs`
checks the tables against both sources: a rule missing here, a function
named here that inty hasn't, or an inference function of inty's
(`infer_…` and `check_…` in `src/infer/features`, `src/infer/mod.rs` and
`src/infer/state.rs`) in neither table fails it.

## The rules

| Lean rule | inty |
|---|---|
| `HasTypeS.lit` | `infer_literal` |
| `HasTypeS.var` | `infer_expr`, `instantiate` |
| `HasTypeS.func` | `infer_function`, `infer_function_with_this`, `infer_body_return_type` |
| `HasTypeS.funcCheck` | `check_function_literal`, `infer_function_expecting`, `infer_body_return_type_expecting` |
| `HasTypeS.app` | `infer_call`, `infer_call_of`, `check_argument` |
| `HasTypeS.appOpt` | `infer_call` (a call of a function whose last parameters have defaults, which may leave them out: a parameter left out is undefined, and the function's body applies its default) |
| `HasTypeS.let_` | `infer_stmt_var`, `infer_stmt_function_decl`, `generalize` (a module's import is the exporting module's binding) |
| `HasTypeS.letrec` | `infer_function_group`, `infer_group_bodies`, `infer_group_with_deps`, `infer_ready_groups`, `generalize` (a group of mutually recursive function declarations, monomorphic inside, generalised as one after) |
| `HasTypeS.letPoly` | `check_polymorphic_annotation`, `check_function_annotation` (a `function` declaration's), `skolemize` |
| `HasTypeS.assign` | `infer_assign`, `infer_store_target`, `infer_unary` (x += e is x = x + e, and x++ whose value is dropped is x = x - -1, as the front end writes them) |
| `HasTypeS.assignCheck` | `infer_assign`, `subsume` (the value subsumed into the variable's type; a rule of the system Sys.inty, not of HasType) |
| `HasTypeS.cond` | `infer_conditional`, `infer_stmt_if`, `infer_binary` (a && b and a \|\| b are const t = a; t ? b : t, as the front end writes them) |
| `HasTypeS.unop` | `infer_unary` |
| `HasTypeS.binop` | `infer_binary`, `infer_tested`, `infer_add`, `infer_template_literal` (a template literal is its parts joined in turn, the model's strcat of a string and a value; the value must convert, `require_stringable`, which in the model is a primitive's type, where inty's also takes arrays and objects declaring a toString method) |
| `HasTypeS.ret` | `infer_stmt` |
| `HasTypeS.throw_` | `infer_stmt` |
| `HasTypeS.seq` | `infer_stmt_list`, `infer_stmt_list_inner`, `infer_sequence` |
| `HasTypeS.while_` | `infer_stmt_while`, `infer_stmt_for` (for (init; test; update) body is { init; while (test) { body; update } }, as the front end writes it, where no continue skips the update and no closure sees a loop variable) |
| `HasTypeS.forOf` | `infer_stmt_for_of`, `require_iterable` (an array's elements; inty also iterates strings, maps and sets, which the model doesn't) |
| `HasTypeS.letOpt` | `infer_stmt_var` (a `let x;`: it holds undefined until assigned, so a read the use-before-initialisation pass finds may come first, `analyse`, is the binding's type or undefined; any other is the binding's type, which the lowering writes as a test that can't fail) |
| `HasTypeS.funcAsync` | `infer_function`, `infer_call`, `async_return`, `resolve_await` (the parser writes an async function's body as Promise.resolve of an arrow called at once, its return e marked: the promise's value is what awaiting e gives, the Await constraint; the model's own rule, whose body runs until it awaits) |
| `HasTypeS.await_` | `infer_unary`, `resolve_await` (await e takes a promise, Promise<T>, to its T; inty's Await constraint also takes a thenable to what it resolves to and any other value to itself, which the model has no rule for; the model's binds const x = await e in the rest, as the lowering writes each await its statement evaluates first) |
| `HasTypeS.assignOpt` | `infer_assign` (an assignment to a `let x;`: a value of its type stored where an optional of it is held) |
| `HasTypeS.break_` | `infer_stmt` |
| `HasTypeS.continue_` | `infer_stmt` |
| `HasTypeS.tryCatch` | `infer_stmt_try` |
| `HasTypeS.tryFinally` | `infer_stmt_try` |
| `HasTypeS.obj` | `infer_object`, `infer_object_members`, `infer_object_member` (a label the literal hasn't is absent at any type, as inty ignores an absent field's type, so an empty literal has every optional field's type) |
| `HasTypeS.objCheck` | `try_check_object`, `infer_object_expecting`, `check_record_literal` (an object literal beside a value of a record type, in `a ?? {…}`, `a \|\| {…}` or a branch of `c ? a : {…}`, checked against that type: the other side then has the literal's type, and the two join as themselves) |
| `HasTypeS.cls` | `infer_function` (a class lowers to a factory function) |
| `HasTypeS.ctor` | `infer_function` |
| `HasTypeS.new_` | `infer_new` |
| `HasTypeS.get` | `infer_member`, `infer_member_on_type` |
| `HasTypeS.getOpt` | `read_field_entry` (a read of a field whose presence is a variable, an optional field: its type or undefined, at any presence) |
| `HasTypeS.set` | `infer_assign`, `infer_store_target` |
| `HasTypeS.spread` | `infer_object`, `merge_spread` |
| `HasTypeS.arr` | `infer_array` |
| `HasTypeS.arrCheck` | `check_expr` |
| `HasTypeS.index` | `infer_computed_member` |
| `HasTypeS.setIndex` | `infer_assign`, `infer_store_target` |
| `HasTypeS.mcall` | `infer_call` |
| `HasTypeS.unwrap` | `infer_nullish_coalesce`, `infer_branching_test`, `infer_branching_test_facts`, `apply_narrowing`, `resolve_strip` (a test of a sum's truthiness, x ? e₃ : e₂, is unwrap x e₂ (x' ? e₃ : e₂)) |
| `HasTypeS.litStr` | `check_expr` |
| `HasTypeS.litBool` | `check_expr` |
| `HasTypeS.caseTag` | `infer_branching_test`, `infer_branching_test_facts`, `apply_narrowing`, `test_facts`, `infer_stmt_switch` (a switch statement on a variant's tag is a chain of tests of one value's tag) |
| `HasTypeS.conv` | `unify`, `unroll_named` |
| `HasTypeS.inj` | `check_expr`, `check_expr_inner`, `check_by_synthesis`, `subsume` |
| `HasTypeS.drop` | `infer_discarded` |

Beside the rules: `Expr.assignsMutable` is `check_assignment_target`;
`infer`/`inferProgram` are `infer_expr`, `infer_expr_inner`, `infer_stmt`,
`infer_program`, `infer_program_with_env` and `infer_program_unrendered`
(the former returns the first error the latter collected, rendered).

## inty's functions the model doesn't have

| inty | Why |
|---|---|
| `infer_array_from` | `Array.from` with a map function (the standard library and iteration: remaining) |
| `check_promise_expr` | an `async` body's returns checked against the `T` of an expected `Promise<T>`, and `new Promise(…)` made a `Promise<T>` (promises and `async`: not in the model) |
| `infer_new_expecting` | `new Promise(…)` where a `Promise<T>` is expected (the same) |
| `infer_typed_array_new` | `new` of a typed array, whose parameters its first argument's type picks (typed arrays and the standard library: not in the model) |
| `check_identity_call` | a call of a function giving back its argument, `<a>(a) => a`, checked against what is expected through its argument (calls are synthesised in the model) |
| `infer_generator_marker` | a generator (`function*`, `yield`, `yield*`), lowered to calls the model doesn't have (generators: not in the model) |
| `infer_statics_marker` | a class's static members, lowered to a call the model doesn't have (they are added to the class's callable row; classes' statics: not in the model) |
| `infer_object_assign` | `Object.assign(o, …)`, checked as writes of the sources' fields into `o` (the standard library: remaining) |
| `infer_wasm_instantiate` | `WebAssembly.instantiate`, whose result its first argument's type picks (the standard library: remaining) |
| `check_alias_refs` | an unknown name in a Python / Starlark type alias's body, reported (aliases: not in the model) |
| `infer_keyword_call` | Python's keyword arguments |
| `infer_optional_chain` | `?.` (phase 5) |
| `infer_rest_array` | destructuring (remaining syntax) |
| `infer_rest_row` | the same |
| `infer_stmt_do_while` | `do … while` (remaining syntax) |
| `infer_stmt_for_in` | `for … in` (remaining syntax) |
| `infer_tuple` | tuples (remaining syntax) |
