// inty: reject
// A rest pattern copies own properties only, as a spread does.
class C { constructor() { this.a = 1; this.b = 2; } m() { return 1; } }
const { a, ...r } = new C();
r.m();
