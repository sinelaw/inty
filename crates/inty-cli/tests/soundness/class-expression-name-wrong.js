// inty: reject
// The name of a class expression is in scope in the class only.
const o = { A: class B { m() { return 1; } } };
new B().m();
