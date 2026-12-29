// inty: accept
// The body's annotations may name the declared type's type parameters.
/** const f: <a>(x: a) => a */
const f = (x /*: a */) => x; console.log(f(1), f("s"));
