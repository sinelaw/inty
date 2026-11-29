// inty: reject
// A static generator method lives on the class, not on its instances:
// `new C().g` is undefined.
class C { static *g() { yield 1; } }
const xs = [...new C().g()];
