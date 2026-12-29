// inty: reject
// A test of a field outside a function says nothing when it runs.
class C {
  constructor(v) {
    /** this.f: {x: Number} | Null */
    this.f = v;
    this.g = [this.f !== null ? () => this.f.x : () => 0];
  }
  clear() { this.f = null; }
}
const c = new C({ x: 1 });
c.clear();
c.g[0]();
