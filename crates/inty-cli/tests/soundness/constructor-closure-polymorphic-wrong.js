// inty: reject
// The function reads the field, which has one type, not the function first stored.
class C {
  constructor() { this.f = x => x; this.g = [() => { const h = this.f; return h("a").length.toFixed(); }]; }
}
const c = new C();
c.f = n => n + 1 - 1;
c.f = n => (n - 1 > 0 ? null : null);
c.g[0]();
